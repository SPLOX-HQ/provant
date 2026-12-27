package process

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

var memRe = regexp.MustCompile(`(toolarr|toolbad|tool|text|anthtext|anthblocks|gemone)mem:(\d+)`)

// memUpstream is the mock, but a request holding "<kind>mem:N" is answered with one stream of that
// kind whose content adds up to N bytes and that ends normally: tool one tool call's argument
// deltas spelling one JSON object {"a": "aaa..."} (as a tool call's arguments are), toolarr the
// same spelling an array [1,1,...] and toolbad the object with one brace too many, which is no JSON
// (both are kept as the text the model wrote), text text deltas (OpenAI chat, 16 KiB each), anthtext one
// Anthropic text block (16 KiB deltas), anthblocks Anthropic text blocks of 1 MiB each (16 KiB
// deltas), gemone one Gemini event of N parts of one character each (the single huge event the core
// reads as one JSON tree).
func memUpstream() http.Handler {
	up := &mock.Upstream{}
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		m := memRe.FindSubmatch(b)
		if m == nil {
			r.Body = io.NopCloser(bytes.NewReader(b))
			up.ServeHTTP(w, r)
			return
		}
		kind := string(m[1])
		n, _ := strconv.Atoi(string(m[2]))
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
			c := map[string]any{"id": "chatcmpl-mem", "object": "chat.completion.chunk", "created": 1, "model": "m",
				"choices": []any{map[string]any{"index": 0, "delta": delta, "finish_reason": finish}}}
			if finish != nil {
				c["usage"] = map[string]any{"prompt_tokens": 10, "completion_tokens": 50, "total_tokens": 60}
			}
			return sse("", c)
		}
		piece := strings.Repeat("a", 16<<10)
		repeat := func(ev []byte, total int) {
			for left := total; left > 0; left -= len(piece) {
				if _, err := w.Write(ev); err != nil {
					return
				}
			}
		}
		anth := func(name string, v map[string]any) []byte { v["type"] = name; return sse(name, v) }
		switch kind {
		case "tool", "toolarr", "toolbad":
			w.Write(chunk(map[string]any{"role": "assistant", "content": nil, "tool_calls": []any{map[string]any{"index": 0,
				"id": "call_mem", "type": "function", "function": map[string]any{"name": "f", "arguments": ""}}}}, nil))
			args := func(a string) []byte {
				return chunk(map[string]any{"tool_calls": []any{map[string]any{"index": 0, "function": map[string]any{"arguments": a}}}}, nil)
			}
			if kind != "toolarr" {
				w.Write(args(`{"a":"`))
				repeat(args(piece), n)
				w.Write(args(map[string]string{"tool": `"}`, "toolbad": `"}}`}[kind]))
			} else {
				ones := strings.Repeat("1,", len(piece)/2)
				w.Write(args(`[`))
				repeat(args(ones), n)
				w.Write(args(`1]`))
			}
			w.Write(append(chunk(map[string]any{}, "tool_calls"), []byte("data: [DONE]\n\n")...))
		case "text":
			w.Write(chunk(map[string]any{"role": "assistant", "content": ""}, nil))
			repeat(chunk(map[string]any{"content": piece}, nil), n)
			w.Write(append(chunk(map[string]any{}, "stop"), []byte("data: [DONE]\n\n")...))
		case "anthtext", "anthblocks":
			w.Write(anth("message_start", map[string]any{"message": map[string]any{"id": "msg_mem", "type": "message",
				"role": "assistant", "model": "m", "content": []any{}, "stop_reason": nil, "stop_sequence": nil,
				"usage": map[string]any{"input_tokens": 10, "output_tokens": 1}}}))
			block := n
			if kind == "anthblocks" {
				block = 1 << 20
			}
			for i := 0; i*block < n; i++ {
				w.Write(anth("content_block_start", map[string]any{"index": i, "content_block": map[string]any{"type": "text", "text": ""}}))
				repeat(anth("content_block_delta", map[string]any{"index": i, "delta": map[string]any{"type": "text_delta", "text": piece}}), min(block, n-i*block))
				w.Write(anth("content_block_stop", map[string]any{"index": i}))
			}
			w.Write(anth("message_delta", map[string]any{"delta": map[string]any{"stop_reason": "end_turn", "stop_sequence": nil},
				"usage": map[string]any{"output_tokens": 50}}))
			w.Write(anth("message_stop", map[string]any{}))
		case "gemone":
			var ev bytes.Buffer
			ev.WriteString(`data: {"candidates":[{"content":{"role":"model","parts":[`)
			for i := 0; i < n; i++ {
				if i > 0 {
					ev.WriteByte(',')
				}
				ev.WriteString(`{"text":"a"}`)
			}
			ev.WriteString(`]},"finishReason":"STOP","index":0}],"usageMetadata":{"promptTokenCount":10,"candidatesTokenCount":50,"totalTokenCount":60}}` + "\n\n")
			w.Write(ev.Bytes())
		}
	})
}

// TestSessionMemoryRSS: the memory of the core's stream session, per kind of stream. One stream of
// each kind, each in a gateway process of its own, through /v1/chat/completions, ends normally
// ([DONE], one ledger row stream_end clean), and its peak RSS (VmHWM) is measured: the gateway's in
// lib mode, the gateway's and the stream's core process's in exec mode. With the content cap raised
// to 128 MiB so that nothing is cut: 64 MiB of chat tool-call argument deltas spelling one JSON
// object and spelling an array, 64 MiB of chat text deltas, 64 MiB of Anthropic text in one block and
// in 1 MiB blocks (the close copies the reply's content once more), one Gemini event of 1,000,000
// parts (13 MB). And, with the default cap (32 MiB), 31 MiB of tool-call arguments spelling one
// object, and 31 MiB that are no JSON, which cost the most: the close reads them as a list of
// characters. Each peak must stay under the case's bound.
// The figures are the table of docs/OPERATIONS.md, "Memory sizing".
//
// PROVANT_CORE_BIN, when set, is the core binary of exec mode (default core/app): the same test
// against another core's app gives its figures.
func TestSessionMemoryRSS(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(memUpstream())
	defer us.Close()
	const mb64 = 64 << 20
	kinds := []struct {
		name, kind, route, what string
		n                       int
		capMB                   string // PROVANT_MAX_STREAM_CONTENT_MB; "" the default
		bound                   int64
	}{
		{"tool", "tool", "cheap", "64 MiB of chat tool-call argument deltas spelling one JSON object", mb64, "128", 1536 << 20},
		{"toolarr", "toolarr", "cheap", "64 MiB of chat tool-call argument deltas spelling an array", mb64, "128", 1536 << 20},
		{"text", "text", "cheap", "64 MiB of chat text deltas", mb64, "128", 512 << 20},
		{"anthtext", "anthtext", "anth", "64 MiB of Anthropic text in one block", mb64, "128", 512 << 20},
		{"anthblocks", "anthblocks", "anth", "64 MiB of Anthropic text in 1 MiB blocks", mb64, "128", 512 << 20},
		{"gemone", "gemone", "gem", "one Gemini event of 1,000,000 parts (13 MB)", 1_000_000, "128", 3072 << 20},
		{"toolcap", "tool", "cheap", "31 MiB of chat tool-call argument deltas spelling one JSON object, under the default cap", 31 << 20, "", 768 << 20},
		{"badcap", "toolbad", "cheap", "31 MiB of chat tool-call argument deltas that are no JSON, under the default cap", 31 << 20, "", 1536 << 20},
	}
	for _, mode := range []string{"lib", "exec"} {
		for _, k := range kinds {
			t.Run(mode+"/"+k.name, func(t *testing.T) {
				dir := t.TempDir()
				cfg := testproc.Config(t, dir, us.URL, "",
					`"mockanth": {"module": "anthropic/anthropic", "url": "`+us.URL+`", "key": "mock"}`,
					`"mockanth": {"module": "anthropic/anthropic", "url": "`+us.URL+`", "key": "mock"}, "mockgem": {"module": "gemini/ai_studio", "url": "`+us.URL+`", "key": "mock"}`,
					`{"model": "small", "provider": "mockoai", "name": "fail-small", "issuer": "openai"}`,
					`{"model": "small", "provider": "mockoai", "name": "fail-small", "issuer": "openai"}, {"model": "small", "provider": "mockgem", "name": "gem-small", "issuer": "google"}`,
					`"cheap": {"strategy": {"deployment": "mockoai/gpt-small"}, "on": ["overloaded"]},`,
					`"cheap": {"strategy": {"deployment": "mockoai/gpt-small"}, "on": ["overloaded"]}, "anth": {"strategy": {"deployment": "mockanth/claude-big"}, "on": ["overloaded"]}, "gem": {"strategy": {"deployment": "mockgem/gem-small"}, "on": ["overloaded"]},`,
					`"routes": ["default", "cheap", "fallback", "smart"]`, `"routes": ["default", "cheap", "fallback", "smart", "anth", "gem"]`)
				db := dbFor(t, dir)
				env := []string{"PROVANT_DB=" + db, "PROVANT_ADMIN_TOKEN=" + adminTok}
				if k.capMB != "" {
					env = append(env, "PROVANT_MAX_STREAM_CONTENT_MB="+k.capMB)
				}
				if mode == "exec" {
					env = append(env, "PROVANT_CORE=exec", "PROVANT_CORE_BIN="+coreBin(t))
				}
				p := testproc.Start(t, bin, cfg, testproc.Addr(t, 82), env...)
				defer p.Kill()
				if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "mem", "plan": "pro"}); st != 201 {
					t.Fatalf("user: %d %s", st, b)
				}
				base := peakRSS(t, p.Pid())
				stop := make(chan struct{})
				childPeak, wg := streamChildrenPeak(p.Pid(), stop)
				t0 := time.Now()
				st, b := call(t, p, "POST", "/v1/chat/completions", appKey, map[string]any{"model": k.route, "stream": true,
					"user": "mem", "max_tokens": 50000000,
					"messages": []any{map[string]any{"role": "user", "content": k.kind + "mem:" + strconv.Itoa(k.n)}}})
				took := time.Since(t0)
				close(stop)
				wg.Wait()
				gw := peakRSS(t, p.Pid())
				cp, kids := childPeak()
				tail := b[max(0, len(b)-400):]
				const wantEnd, ended = "clean", "ended clean"
				if st != 200 || !bytes.HasSuffix(b, []byte("data: [DONE]\n\n")) || bytes.Contains(b, []byte(`"error"`)) {
					t.Fatalf("%s: %d, %d bytes, ends %q", k.what, st, len(b), tail)
				}
				var ends []string
				waitUntil(10*time.Second, func() bool { ends = streamEnds(t, db, "mem"); return len(ends) == 1 })
				if len(ends) != 1 || ends[0] != wantEnd {
					t.Fatalf("%s: ledger rows of the stream: stream_end %q, want one %s", k.what, ends, wantEnd)
				}
				if mode == "exec" && kids == 0 {
					t.Fatal("exec mode: no `app stream` child seen")
				}
				peak := max(gw, cp)
				fig := fmt.Sprintf("peak RSS gateway %d MiB (%d MiB before the stream)", gw>>20, base>>20)
				if mode == "exec" {
					fig += fmt.Sprintf(", stream core %d MiB", cp>>20)
				}
				if peak >= k.bound {
					t.Fatalf("%s (%s): %s; want each under %d MiB", k.what, mode, fig, k.bound>>20)
				}
				t.Logf("PASS %s %s: %s in %s (%d bytes to the client, one row %s); %s; under %d MiB",
					mode, k.what, ended, took.Round(time.Millisecond), len(b), wantEnd, fig, k.bound>>20)
			})
		}
	}
}

// coreBin is PROVANT_CORE_BIN when set, else core/app.
func coreBin(t *testing.T) string {
	if b := os.Getenv("PROVANT_CORE_BIN"); b != "" {
		return b
	}
	return filepath.Join(testproc.Root(t), "core/app")
}
