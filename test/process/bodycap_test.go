package process

import (
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"net/http/httptest"
	"os"
	"strconv"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// TestUpstreamBodyCapRSS: a provider answers with a 200 MB non-stream body. The gateway reads at
// most PROVANT_MAX_UPSTREAM_BODY_MB (default 64) of it: the answer is a 502 upstream failure of that
// target, and the route falls back to its second target, which answers 200. The gateway's peak RSS
// stays under 512 MiB.
func TestUpstreamBodyCapRSS(t *testing.T) {
	bin := testproc.Build(t)
	up := &mock.Upstream{}
	chunk := bytes.Repeat([]byte("x"), 1<<20)
	var bigServed int
	us := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		r.Body = io.NopCloser(bytes.NewReader(b))
		var req map[string]any
		json.Unmarshal(b, &req)
		if req["model"] != "fail-small" {
			up.ServeHTTP(w, r)
			return
		}
		// 200 MB: a JSON chat answer padded in a string member.
		w.Header().Set("content-type", "application/json")
		w.Header().Set("content-length", strconv.Itoa(200<<20+len(`{"id":"chatcmpl-big","object":"chat.completion","pad":""}`)))
		io.WriteString(w, `{"id":"chatcmpl-big","object":"chat.completion","pad":"`)
		for i := 0; i < 200; i++ {
			if _, err := w.Write(chunk); err != nil {
				return
			}
			bigServed++
		}
		io.WriteString(w, `"}`)
	}))
	defer us.Close()
	dir := t.TempDir()
	cfg := testproc.Config(t, dir, us.URL, "")
	p := testproc.Start(t, bin, cfg, testproc.Addr(t, 76), "PROVANT_DB="+dbFor(t, dir), "PROVANT_ADMIN_TOKEN="+adminTok)
	defer p.Kill()
	if st, b := call(t, p, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "big", "plan": "pro"}); st != 201 {
		t.Fatalf("user: %d %s", st, b)
	}
	before := peakRSS(t, p.Pid())
	chat := func(route string) (int, http.Header, string) {
		b, _ := json.Marshal(map[string]any{"model": route, "max_tokens": 20, "user": "big",
			"messages": []any{map[string]any{"role": "user", "content": "hello"}}})
		req, _ := http.NewRequest("POST", p.URL("/v1/chat/completions"), bytes.NewReader(b))
		req.Header.Set("Authorization", "Bearer "+appKey)
		req.Header.Set("content-type", "application/json")
		r, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		defer r.Body.Close()
		body, _ := io.ReadAll(r.Body)
		return r.StatusCode, r.Header, string(body)
	}
	// Three times through the route whose first target answers 200 MB: each falls back to the
	// second target (mockanth/claude-big) and answers 200.
	for i := 0; i < 3; i++ {
		st, h, body := chat("fallback")
		if st != 200 || h.Get("X-Provant-Deployment") != "mockanth/claude-big" {
			t.Fatalf("fallback %d: %d %s %s", i, st, h.Get("X-Provant-Deployment"), body)
		}
	}
	peak := peakRSS(t, p.Pid())
	t.Logf("gateway peak RSS %d MiB before, %d MiB after three 200 MB answers (the provider wrote %d MiB in all before the gateway hung up)", before>>20, peak>>20, bigServed)
	if peak >= 512<<20 {
		t.Fatalf("peak RSS %d MiB, want under 512 MiB", peak>>20)
	}
	if !strings.Contains(p.Log(), "upstream_body_too_large") && !strings.Contains(p.Log(), "body_too_large") {
		t.Fatalf("no body_too_large in the gateway log:\n%s", p.Log())
	}
	t.Log("PASS 200 MB non-stream answers: the target failed (body over PROVANT_MAX_UPSTREAM_BODY_MB 64), the route fell back to its second target (200), peak RSS under 512 MiB")
}

// peakRSS is VmHWM of pid, in bytes.
func peakRSS(t *testing.T, pid int) int64 {
	t.Helper()
	b, err := os.ReadFile("/proc/" + strconv.Itoa(pid) + "/status")
	if err != nil {
		t.Fatal(err)
	}
	for _, l := range strings.Split(string(b), "\n") {
		if strings.HasPrefix(l, "VmHWM:") {
			f := strings.Fields(l)
			kb, _ := strconv.ParseInt(f[1], 10, 64)
			return kb << 10
		}
	}
	t.Fatal("no VmHWM")
	return 0
}
