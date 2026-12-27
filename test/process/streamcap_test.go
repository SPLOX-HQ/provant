package process

import (
	"bytes"
	"context"
	"encoding/json"
	"io"
	"net/http"
	"net/http/httptest"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

var floodRe = regexp.MustCompile(`(tool|text|think)flood:(\d+)`)

// floodUpstream is the mock, but a request holding "<kind>flood:N" is answered as a hostile
// provider would: a stream whose content deltas (16 KiB each) add up to N bytes, without end until
// N: toolflood one tool call's argument deltas and textflood text deltas (OpenAI chat),
// thinkflood thinking deltas (Anthropic). wrote counts the bytes it wrote; closed is set when its
// connection was closed (a write failed, or the request was cancelled) before it had written them
// all.
func floodUpstream(wrote *atomic.Int64, closed *atomic.Bool) http.Handler {
	up := &mock.Upstream{}
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		m := floodRe.FindSubmatch(b)
		if m == nil {
			r.Body = io.NopCloser(bytes.NewReader(b))
			up.ServeHTTP(w, r)
			return
		}
		kind := string(m[1])
		n, _ := strconv.Atoi(string(m[2]))
		wrote.Store(0)
		closed.Store(false)
		w.Header().Set("content-type", "text/event-stream")
		w.WriteHeader(200)
		sse := func(name string, v any) []byte {
			b, _ := json.Marshal(v)
			out := append(append([]byte("data: "), b...), '\n', '\n')
			if name != "" {
				out = append([]byte("event: "+name+"\n"), out...)
			}
			return out
		}
		chunk := func(delta map[string]any, finish any) []byte {
			return sse("", map[string]any{"id": "chatcmpl-flood", "object": "chat.completion.chunk", "created": 1, "model": "m",
				"choices": []any{map[string]any{"index": 0, "delta": delta, "finish_reason": finish}}})
		}
		write := func(b []byte) bool {
			if r.Context().Err() != nil {
				closed.Store(true)
				return false
			}
			k, err := w.Write(b)
			wrote.Add(int64(k))
			if err != nil {
				closed.Store(true)
				return false
			}
			return true
		}
		piece := strings.Repeat("a", 16<<10)
		var head, delta, end []byte
		switch kind {
		case "tool":
			head = chunk(map[string]any{"role": "assistant", "content": nil, "tool_calls": []any{map[string]any{"index": 0,
				"id": "call_flood", "type": "function", "function": map[string]any{"name": "f", "arguments": ""}}}}, nil)
			delta = chunk(map[string]any{"tool_calls": []any{map[string]any{"index": 0, "function": map[string]any{"arguments": piece}}}}, nil)
			end = append(chunk(map[string]any{}, "tool_calls"), []byte("data: [DONE]\n\n")...)
		case "text":
			head = chunk(map[string]any{"role": "assistant", "content": ""}, nil)
			delta = chunk(map[string]any{"content": piece}, nil)
			end = append(chunk(map[string]any{}, "stop"), []byte("data: [DONE]\n\n")...)
		default:
			head = append(sse("message_start", map[string]any{"type": "message_start", "message": map[string]any{"id": "msg_flood",
				"type": "message", "role": "assistant", "model": "m", "content": []any{}, "stop_reason": nil, "stop_sequence": nil,
				"usage": map[string]any{"input_tokens": 10, "output_tokens": 1}}}),
				sse("content_block_start", map[string]any{"type": "content_block_start", "index": 0,
					"content_block": map[string]any{"type": "thinking", "thinking": "", "signature": ""}})...)
			delta = sse("content_block_delta", map[string]any{"type": "content_block_delta", "index": 0,
				"delta": map[string]any{"type": "thinking_delta", "thinking": piece}})
			end = sse("message_stop", map[string]any{"type": "message_stop"})
		}
		if !write(head) {
			return
		}
		for left := n; left > 0; left -= len(piece) {
			if !write(delta) {
				return
			}
		}
		write(end)
	})
}

// streamEnds is the stream_end of every ledger row of user (opened while the process runs).
func streamEnds(t *testing.T, db, user string) []string {
	t.Helper()
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	q := `SELECT stream_end FROM ledger WHERE user_id = ? ORDER BY time, request_id`
	if st.Dialect == "postgres" {
		q = strings.Replace(q, "?", "$1", 1)
	}
	rows, err := st.DB.QueryContext(context.Background(), q, user)
	if err != nil {
		t.Fatal(err)
	}
	defer rows.Close()
	var out []string
	for rows.Next() {
		var s string
		rows.Scan(&s)
		out = append(out, s)
	}
	return out
}

// TestStreamCapRSS: with the default PROVANT_MAX_STREAM_CONTENT_MB (32), a hostile provider
// streaming 200 MB of tool-call argument deltas to /v1/chat/completions is cut at the cap (and so
// are 200 MB of text deltas, and of Anthropic thinking deltas, each in a process of its own: figures
// of docs/OPERATIONS.md, "Memory sizing"): its connection is closed before it sent them, the client
// gets the error event stream_too_large and no [DONE], the stream is charged in one ledger row whose
// stream_end is too_large, and the gateway's peak RSS (VmHWM) stays under 256 MiB in lib mode; in
// exec mode the gateway and the stream's core process each stay under 256 MiB. The gateway then
// answers the next request.
func TestStreamCapRSS(t *testing.T) {
	bin := testproc.Build(t)
	var wrote atomic.Int64
	var closed atomic.Bool
	us := httptest.NewServer(floodUpstream(&wrote, &closed))
	defer us.Close()
	const flood = 200_000_000
	kinds := []struct{ kind, route, what string }{
		{"tool", "cheap", "tool-call argument deltas"},
		{"text", "cheap", "text deltas"},
		{"think", "anth", "Anthropic thinking deltas"},
	}
	for _, mode := range []string{"lib", "exec"} {
		for _, k := range kinds {
			t.Run(mode+"/"+k.kind, func(t *testing.T) {
				dir := t.TempDir()
				cfg := testproc.Config(t, dir, us.URL, "",
					`"cheap": {"strategy": {"deployment": "mockoai/gpt-small"}, "on": ["overloaded"]},`,
					`"cheap": {"strategy": {"deployment": "mockoai/gpt-small"}, "on": ["overloaded"]}, "anth": {"strategy": {"deployment": "mockanth/claude-big"}, "on": ["overloaded"]},`,
					`"routes": ["default", "cheap", "fallback", "smart"]`, `"routes": ["default", "cheap", "fallback", "smart", "anth"]`)
				db := dbFor(t, dir)
				env := []string{"PROVANT_DB=" + db, "PROVANT_ADMIN_TOKEN=" + adminTok}
				if mode == "exec" {
					env = append(env, "PROVANT_CORE=exec", "PROVANT_CORE_BIN="+filepath.Join(testproc.Root(t), "core/app"))
				}
				p := testproc.Start(t, bin, cfg, testproc.Addr(t, 80), env...)
				defer p.Kill()
				if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "flood", "plan": "pro"}); st != 201 {
					t.Fatalf("user: %d %s", st, b)
				}
				stop := make(chan struct{})
				childPeak, wg := streamChildrenPeak(p.Pid(), stop)
				t0 := time.Now()
				st, b := call(t, p, "POST", "/v1/chat/completions", appKey, map[string]any{"model": k.route, "stream": true,
					"user": "flood", "max_tokens": 50000000,
					"messages": []any{map[string]any{"role": "user", "content": k.kind + "flood:" + strconv.Itoa(flood)}}})
				took := time.Since(t0)
				close(stop)
				wg.Wait()
				gw := peakRSS(t, p.Pid())
				cp, kids := childPeak()
				tail := b[max(0, len(b)-600):]
				if st != 200 || !bytes.Contains(tail, []byte(`"code":"stream_too_large"`)) || bytes.Contains(b, []byte("data: [DONE]")) {
					t.Fatalf("200 MB of %s: %d, %d bytes, ends %q", k.what, st, len(b), tail)
				}
				// the chat wire carries a reasoning delta twice (reasoning_content and reasoning)
				wire := 1
				if k.kind == "think" {
					wire = 2
				}
				if len(b) < wire*32<<20 || len(b) > wire*40<<20 {
					t.Fatalf("200 MB of %s: the client got %d bytes, want just over the 32 MiB of content (%d times over: the wire)", k.what, len(b), wire)
				}
				sent := wrote.Load()
				waitUntil(10*time.Second, func() bool { return closed.Load() })
				if !closed.Load() || wrote.Load() >= flood {
					t.Fatalf("the provider's connection was not closed: it wrote %d bytes", wrote.Load())
				}
				var ends []string
				waitUntil(10*time.Second, func() bool { ends = streamEnds(t, db, "flood"); return len(ends) == 1 })
				if len(ends) != 1 || ends[0] != "too_large" {
					t.Fatalf("ledger rows of the stream: stream_end %q, want one too_large", ends)
				}
				t.Logf("200 MB of %s: cut in %s, the provider closed after %d bytes, the client got %d bytes and stream_too_large; one row too_large; peak RSS gateway %d MiB, stream core %d MiB (%d seen)",
					k.what, took.Round(time.Millisecond), sent, len(b), gw>>20, cp>>20, kids)
				if gw >= 256<<20 || cp >= 256<<20 {
					t.Fatalf("peak RSS: gateway %d MiB, stream core %d MiB; want each under 256 MiB", gw>>20, cp>>20)
				}
				if mode == "exec" && kids == 0 {
					t.Fatal("exec mode: no `app stream` child seen")
				}
				if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "next", "plan": "pro"}); st != 201 {
					t.Fatalf("user: %d %s", st, b)
				}
				if st, b := call(t, p, "POST", "/v1/chat/completions", appKey, map[string]any{"model": "cheap", "user": "next",
					"max_tokens": 20, "messages": []any{map[string]any{"role": "user", "content": "hello"}}}); st != 200 {
					t.Fatalf("the next request: %d %s", st, b)
				}
				if !strings.Contains(p.Log(), `"stream_end":"too_large"`) {
					t.Fatalf("no request log line with stream_end too_large:\n%.3000s", p.Log())
				}
				t.Logf("PASS %s: 200 MB of %s cut at the default 32 MiB cap in %s (provider closed after %d bytes; stream_too_large, no [DONE]; one row stream_end too_large); peak RSS gateway %d MiB, stream core %d MiB (each under 256 MiB); the next request 200",
					mode, k.what, took.Round(time.Millisecond), sent, gw>>20, cp>>20)
			})
		}
	}
}

// TestStreamContentCapStart: the binary refuses to start with PROVANT_MAX_STREAM_CONTENT_MB
// negative, fractional, empty or not a number: it exits non-zero before it listens, with a message
// naming the variable and the values it accepts, and no secret in its output. With 0 (no cap) it
// starts.
func TestStreamContentCapStart(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(&mock.Upstream{})
	defer us.Close()
	dir := t.TempDir()
	cfg := testproc.Config(t, dir, us.URL, "")
	for _, v := range []string{"-1", "abc", "1.5", ""} {
		addr := testproc.Addr(t, 81)
		p := testproc.StartNoWait(t, bin, cfg, addr, "PROVANT_DB=sqlite:"+filepath.Join(dir, "provant.db"),
			"PROVANT_ADMIN_TOKEN="+adminTok, "PROVANT_MAX_STREAM_CONTENT_MB="+v)
		code, ended := p.Wait(20 * time.Second)
		if !ended || code == 0 {
			p.Kill()
			t.Fatalf("PROVANT_MAX_STREAM_CONTENT_MB=%q: exit %d (ended %v), want a refused start:\n%s", v, code, ended, p.Log())
		}
		if r, err := http.Get("http://" + addr + "/healthz"); err == nil {
			r.Body.Close()
			t.Fatalf("PROVANT_MAX_STREAM_CONTENT_MB=%q: something answers on %s", v, addr)
		}
		l := p.Log()
		if !strings.Contains(l, "PROVANT_MAX_STREAM_CONTENT_MB") || !strings.Contains(l, "whole number of MiB, 0 (no cap) or more") ||
			strings.Contains(l, adminTok) || strings.Contains(l, appKey) || strings.Contains(l, "mock-provider-key") {
			t.Fatalf("PROVANT_MAX_STREAM_CONTENT_MB=%q: the refusal does not name the variable and its values, or shows a secret:\n%s", v, l)
		}
		t.Logf("PASS PROVANT_MAX_STREAM_CONTENT_MB=%q: exit %d before listening: %s", v, code, strings.TrimSpace(l))
	}
	p := testproc.Start(t, bin, cfg, testproc.Addr(t, 81), "PROVANT_DB=sqlite:"+filepath.Join(dir, "provant.db"),
		"PROVANT_ADMIN_TOKEN="+adminTok, "PROVANT_MAX_STREAM_CONTENT_MB=0")
	p.Kill()
	t.Log("PASS PROVANT_MAX_STREAM_CONTENT_MB=0: the gateway starts (no cap)")
}
