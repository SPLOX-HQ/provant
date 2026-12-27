package process

import (
	"bufio"
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

var biglineRe = regexp.MustCompile(`bigline:(\d+)`)

// bigLineUpstream is the mock, but a request holding "bigline:N" is answered with one over-long
// line: an OpenAI-chat stream whose first chunk carries N bytes of content in one line, or a
// Responses stream whose response.created event is followed by one output_text.delta event of N
// bytes (one line).
func bigLineUpstream() http.Handler {
	up := &mock.Upstream{}
	return http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		m := biglineRe.FindSubmatch(b)
		if m == nil {
			r.Body = io.NopCloser(bytes.NewReader(b))
			up.ServeHTTP(w, r)
			return
		}
		n, _ := strconv.Atoi(string(m[1]))
		w.Header().Set("content-type", "text/event-stream")
		w.WriteHeader(200)
		x := bytes.Repeat([]byte("x"), 1<<20)
		writeN := func() bool {
			for left := n; left > 0; left -= len(x) {
				if _, err := w.Write(x[:min(left, len(x))]); err != nil {
					return false
				}
			}
			return true
		}
		if strings.HasSuffix(r.URL.Path, "/responses") {
			io.WriteString(w, "event: response.created\ndata: "+`{"type":"response.created","response":{"id":"resp_bad","object":"response","created_at":1,"status":"in_progress","model":"bad","output":[]}}`+"\n\n")
			io.WriteString(w, "event: response.output_text.delta\ndata: "+`{"type":"response.output_text.delta","item_id":"msg_1","output_index":0,"content_index":0,"delta":"`)
			if writeN() {
				io.WriteString(w, `"}`+"\n\n")
			}
			return
		}
		io.WriteString(w, `data: {"id":"chatcmpl-bad","object":"chat.completion.chunk","created":1,"model":"bad","choices":[{"index":0,"delta":{"role":"assistant","content":"`)
		if writeN() {
			io.WriteString(w, `"},"finish_reason":null}]}`+"\n\ndata: [DONE]\n\n")
		}
	})
}

// vmHWM is the peak RSS (VmHWM) of a process, in bytes; 0 when it is gone.
func vmHWM(pid int) int64 {
	b, err := os.ReadFile("/proc/" + strconv.Itoa(pid) + "/status")
	if err != nil {
		return 0
	}
	for _, l := range strings.Split(string(b), "\n") {
		if strings.HasPrefix(l, "VmHWM:") {
			kb, _ := strconv.ParseInt(strings.Fields(l)[1], 10, 64)
			return kb << 10
		}
	}
	return 0
}

// streamChildrenPeak follows, until stop is closed, the peak RSS of every `app stream` child of
// pid (exec mode: one per stream), and answers the highest seen and how many it saw.
func streamChildrenPeak(pid int, stop chan struct{}) (func() (int64, int), *sync.WaitGroup) {
	var peak atomic.Int64
	seen := map[int]bool{}
	var mu sync.Mutex
	var wg sync.WaitGroup
	wg.Add(1)
	go func() {
		defer wg.Done()
		for {
			ents, _ := os.ReadDir("/proc")
			for _, e := range ents {
				c, err := strconv.Atoi(e.Name())
				if err != nil {
					continue
				}
				st, err := os.ReadFile("/proc/" + e.Name() + "/stat")
				if err != nil {
					continue
				}
				f := strings.Fields(string(st[bytes.LastIndexByte(st, ')')+1:]))
				if len(f) < 2 || f[1] != strconv.Itoa(pid) {
					continue
				}
				cmd, _ := os.ReadFile("/proc/" + e.Name() + "/cmdline")
				if !bytes.Contains(cmd, []byte("stream")) {
					continue
				}
				mu.Lock()
				seen[c] = true
				mu.Unlock()
				if h := vmHWM(c); h > peak.Load() {
					peak.Store(h)
				}
			}
			select {
			case <-stop:
				return
			case <-time.After(50 * time.Millisecond):
			}
		}
	}()
	return func() (int64, int) {
		mu.Lock()
		defer mu.Unlock()
		return peak.Load(), len(seen)
	}, &wg
}

// TestBigStreamRSS: the gateway keeps no copy of a stream. A 200 MB stream of ordinary content
// chunks through /v1/chat/completions to an OpenAI-chat target completes with [DONE] and one ledger
// row; the gateway's peak RSS stays under 512 MiB in lib mode, and in exec mode the gateway and its
// stream's core process each stay under 512 MiB. Then streams with one 200 MB line
// (bigline:200000000, to a chat target on /v1/chat/completions and to a Responses target on
// /v1/responses): the over-long line ends the attempt before content, as a target failure that is
// not charged; the gateway stays up, its peak RSS under 512 MiB. It runs with
// PROVANT_MAX_STREAM_CONTENT_MB=256 so that the 200 MB stream is not cut by the content cap
// (TestStreamCapRSS is the capped case).
func TestBigStreamRSS(t *testing.T) {
	bin := testproc.Build(t)
	us := httptest.NewServer(bigLineUpstream())
	defer us.Close()
	for _, mode := range []string{"lib", "exec"} {
		t.Run(mode, func(t *testing.T) {
			dir := t.TempDir()
			cfg := testproc.Config(t, dir, us.URL, "",
				`"mockanth": {"module": "anthropic/anthropic", "url": "`+us.URL+`", "key": "mock"}`,
				`"mockanth": {"module": "anthropic/anthropic", "url": "`+us.URL+`", "key": "mock"}, "mockresp": {"module": "responses/openai", "url": "`+us.URL+`/v1", "key": "mock"}`,
				`{"model": "small", "provider": "mockoai", "name": "fail-small", "issuer": "openai"}`,
				`{"model": "small", "provider": "mockoai", "name": "fail-small", "issuer": "openai"}, {"model": "small", "provider": "mockresp", "name": "resp-small", "issuer": "openai"}`,
				`"cheap": {"strategy": {"deployment": "mockoai/gpt-small"}, "on": ["overloaded"]},`,
				`"cheap": {"strategy": {"deployment": "mockoai/gpt-small"}, "on": ["overloaded"]}, "resp": {"strategy": {"deployment": "mockresp/resp-small"}, "on": ["overloaded"]},`,
				`"routes": ["default", "cheap", "fallback", "smart"]`, `"routes": ["default", "cheap", "fallback", "smart", "resp"]`)
			db := dbFor(t, dir)
			// the content cap raised over the 200 MB stream, which this test streams whole
			env := []string{"PROVANT_DB=" + db, "PROVANT_ADMIN_TOKEN=" + adminTok, "PROVANT_MAX_STREAM_CONTENT_MB=256"}
			if mode == "exec" {
				env = append(env, "PROVANT_CORE=exec", "PROVANT_CORE_BIN="+filepath.Join(testproc.Root(t), "core/app"))
			}
			p := testproc.Start(t, bin, cfg, testproc.Addr(t, 79), env...)
			defer p.Kill()
			if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "big", "plan": "pro"}); st != 201 {
				t.Fatalf("user: %d %s", st, b)
			}
			stop := make(chan struct{})
			childPeak, wg := streamChildrenPeak(p.Pid(), stop)
			post := func(path string, body map[string]any) (int, int64, []byte) {
				b, _ := json.Marshal(body)
				req, _ := http.NewRequest("POST", p.URL(path), bytes.NewReader(b))
				req.Header.Set("Authorization", "Bearer "+appKey)
				req.Header.Set("content-type", "application/json")
				r, err := http.DefaultClient.Do(req)
				if err != nil {
					t.Fatal(err)
				}
				defer r.Body.Close()
				// read it all, keeping only the last 4 KiB
				br := bufio.NewReaderSize(r.Body, 1<<20)
				var n int64
				tail := make([]byte, 0, 8<<10)
				buf := make([]byte, 1<<20)
				for {
					k, err := br.Read(buf)
					n += int64(k)
					tail = append(tail, buf[:k]...)
					if len(tail) > 4<<10 {
						tail = append(tail[:0], tail[len(tail)-4<<10:]...)
					}
					if err != nil {
						break
					}
				}
				return r.StatusCode, n, tail
			}
			t0 := time.Now()
			st, n, tail := post("/v1/chat/completions", map[string]any{"model": "cheap", "stream": true, "user": "big",
				"max_tokens": 100000000, "messages": []any{map[string]any{"role": "user", "content": "bytes:200000000"}}})
			if st != 200 || n < 200_000_000 || !bytes.Contains(tail, []byte("data: [DONE]")) {
				t.Fatalf("200 MB stream: %d, %d bytes, ends %q", st, n, tail[max(0, len(tail)-200):])
			}
			if rows := ledgerRows(t, db, "big"); rows != 1 {
				t.Fatalf("200 MB stream: %d ledger rows, want 1", rows)
			}
			// The stream's own peak: VmHWM is the process's peak so far, here the 200 MB stream's
			// (and the start's). The over-long lines below can only raise it.
			gwStream := peakRSS(t, p.Pid())
			cpStream, kids := childPeak()
			t.Logf("200 MB stream (%d bytes to the client in %s): [DONE], one ledger row; gateway peak RSS %d MiB; stream core processes seen %d, their peak RSS %d MiB",
				n, time.Since(t0).Round(time.Millisecond), gwStream>>20, kids, cpStream>>20)
			if gwStream >= 512<<20 || cpStream >= 512<<20 {
				t.Fatalf("peak RSS: gateway %d MiB, stream core %d MiB; want each under 512 MiB", gwStream>>20, cpStream>>20)
			}
			if mode == "exec" && kids == 0 {
				t.Fatal("exec mode: no `app stream` child seen")
			}
			for _, c := range []struct {
				path string
				body map[string]any
			}{
				{"/v1/chat/completions", map[string]any{"model": "cheap", "stream": true, "user": "big", "max_tokens": 20,
					"messages": []any{map[string]any{"role": "user", "content": "bigline:200000000"}}}},
				{"/v1/responses", map[string]any{"model": "resp", "stream": true, "user": "big", "input": "bigline:200000000"}},
			} {
				st, n, tail := post(c.path, c.body)
				if st == 200 {
					t.Fatalf("%s bigline:200000000: answered 200 (%d bytes) %q", c.path, n, tail)
				}
				if rows := ledgerRows(t, db, "big"); rows != 1 {
					t.Fatalf("%s bigline: %d ledger rows (the failed attempt was charged)", c.path, rows-1)
				}
				if st2, b := call(t, p, "GET", "/healthz", "", nil); st2 != 200 {
					t.Fatalf("after %s bigline: the gateway is not up: %d %s", c.path, st2, b)
				}
				t.Logf("%s bigline:200000000: answered %d %s (the attempt failed before content: a target failure), no ledger row, the gateway up", c.path, st, bytes.TrimSpace(tail))
			}
			close(stop)
			wg.Wait()
			gw := peakRSS(t, p.Pid())
			cp, _ := childPeak()
			if gw >= 512<<20 || cp >= 512<<20 {
				t.Fatalf("peak RSS after the over-long lines: gateway %d MiB, stream core %d MiB; want each under 512 MiB", gw>>20, cp>>20)
			}
			if !strings.Contains(p.Log(), "upstream_body_too_large") {
				t.Fatalf("no upstream_body_too_large in the log:\n%.3000s", p.Log())
			}
			t.Logf("PASS %s: 200 MB stream [DONE] with one ledger row, peak RSS after it: gateway %d MiB, stream core %d MiB; one 200 MB line to chat and Responses targets: target failures before content, not charged; peak RSS after them: gateway %d MiB, stream core %d MiB (each under 512 MiB)",
				mode, gwStream>>20, cpStream>>20, gw>>20, cp>>20)
		})
	}
}
