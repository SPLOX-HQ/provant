package gateway_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"regexp"
	"strings"
	"sync/atomic"
	"testing"
	"time"
)

// TestHugeExponentEndpoints: every endpoint, client and admin, answers numbers with exponents of 5
// and more digits (1e99999, 1e999999) in request bodies, inside tool-call argument strings, in
// upstream non-stream answers and in upstream streams in under 1 s (the fastest of 3 runs), with
// the same status and body in exec and lib, never 500, and the gateway stays up. Inside an argument
// string the number passes through unchanged with 200.
func TestHugeExponentEndpoints(t *testing.T) {
	type result struct {
		what, answer string
	}
	run := func(mode string) []result {
		t.Setenv("PROVANT_CORE", mode)
		e, f := errorsSetup(t)
		// Every admin route 3 times a number: above the admin token's default rate.
		e.reconfigure(map[string]any{"limits": map[string]any{"admin_rps": 100000, "admin_burst": 100000}})
		e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ex", "plan": "pro"}, 201)
		var out []result
		// send runs one request 3 times: each answered in under 1 s (the fastest of the 3), never
		// 500; the first answer is kept for the exec/lib comparison.
		send := func(what, method, path, token string, body []byte) (int, string) {
			t.Helper()
			var first string
			var status int
			best := time.Hour
			var runs []string
			for i := 0; i < 3; i++ {
				req, _ := http.NewRequest(method, e.gw.URL+path, bytes.NewReader(body))
				req.Header.Set("Authorization", "Bearer "+token)
				req.Header.Set("content-type", "application/json")
				t0 := time.Now()
				r, err := http.DefaultClient.Do(req)
				if err != nil {
					t.Fatalf("%s %s: %v (gateway down?)", mode, what, err)
				}
				b, _ := io.ReadAll(r.Body)
				r.Body.Close()
				d := time.Since(t0)
				best = min(best, d)
				runs = append(runs, d.Round(time.Microsecond).String())
				if r.StatusCode == 500 {
					t.Fatalf("%s %s: 500 %s", mode, what, b)
				}
				if i == 0 {
					status, first = r.StatusCode, string(b)
				}
			}
			t.Logf("RUN %s %s: %s, fastest %v", mode, what, strings.Join(runs, " "), best.Round(time.Microsecond))
			if best >= time.Second {
				t.Errorf("%s %s: %v (fastest of 3)", mode, what, best)
			}
			out = append(out, result{what, fmt.Sprintf("%d %s", status, normalize(first))})
			return status, first
		}
		for _, x := range []string{"1e99999", "1e999999"} {
			// 1. Request bodies: every route the gateway serves, its path parameters x, the number in
			// the members a body of it reads and in its query.
			for _, p := range e.srv.Routes() {
				method, path, _ := strings.Cut(p, " ")
				token := adminToken
				if !strings.HasPrefix(path, "/v1/admin") {
					token = appKey
				}
				url := regexp.MustCompile(`\{[a-z_]+\}`).ReplaceAllString(path, "x") + "?from=" + x + "&to=" + x + "&limit=" + x + "&chunk=" + x
				var body string
				switch {
				case path == "/v1/chat/completions":
					body = `{"model":"c3","user":"ex","max_tokens":` + x + `,"temperature":` + x + `,"n":` + x + `,"messages":[{"role":"user","content":"hi"}]}`
				case path == "/v1/responses":
					body = `{"model":"r3","user":"ex","max_output_tokens":` + x + `,"input":"hi","temperature":` + x + `}`
				case path == "/v1/embeddings":
					body = `{"model":"e3","user":"ex","input":[` + x + `],"dimensions":` + x + `}`
				case path == "/v1/admin/mcp":
					body = `{"jsonrpc":"2.0","id":` + x + `,"method":"tools/call","params":{"name":"get_user","arguments":{"id":` + x + `}}}`
				case method == "POST" || method == "PUT" || method == "PATCH":
					body = `{"id":"exp-` + x + `","plan":"pro","rpm":` + x + `,"amount":` + x + `,"op_id":"op-` + x + `","expires_at":` + x +
						`,"limits":[{"name":"d","window":"calendar_day","amount":` + x + `}],"user":"ex","name":"n-` + x + `"}`
				}
				st, ans := send(x+" body "+p, method, url, token, []byte(body))
				if p == "POST /v1/admin/balances/{owner}/credit" {
					// The one such input that is refused: an amount must have a value, and a literal
					// with an exponent of 50 or more has none (the core's Json.numLit): 400.
					if er := shaped(t, "credit "+x, []byte(ans)); st != 400 || er["code"] != "invalid_request" {
						t.Fatalf("%s credit amount %s: %d %s", mode, x, st, ans)
					}
				}
			}
			// 2. Tool-call argument strings, to a chat target and to a Responses target: passed through
			// unchanged with 200.
			args := `{"v":` + x + `,"w":[` + x + `]}`
			argsJSON, _ := json.Marshal(args)
			chat := `{"model":"c3","user":"ex","messages":[{"role":"user","content":"hi"},` +
				`{"role":"assistant","content":null,"tool_calls":[{"id":"call_1","type":"function","function":{"name":"f","arguments":` + string(argsJSON) + `}}]},` +
				`{"role":"tool","tool_call_id":"call_1","content":` + string(argsJSON) + `}],` +
				`"tools":[{"type":"function","function":{"name":"f","parameters":{"type":"object","properties":{"v":{"type":"number"}}}}}]}`
			resp := `{"model":"r3","user":"ex","input":[{"role":"user","content":"hi"},{"type":"function_call","call_id":"call_1","name":"f","arguments":` +
				string(argsJSON) + `},{"type":"function_call_output","call_id":"call_1","output":` + string(argsJSON) + `}]}`
			for _, c := range []struct{ what, path, body string }{
				{"chat", "/v1/chat/completions", chat},
				{"responses", "/v1/responses", resp},
				{"responses to a chat target", "/v1/responses", strings.Replace(resp, `"r3"`, `"c3"`, 1)},
			} {
				st, b := send(x+" arguments "+c.what, "POST", c.path, appKey, []byte(c.body))
				last, _ := e.up.Last.Load().(string)
				if st != 200 || !strings.Contains(last, strings.Trim(string(argsJSON), `"`)) && !strings.Contains(last, args) {
					t.Fatalf("%s %s arguments %s: %d %s; the upstream received %s", mode, x, c.what, st, b, last)
				}
			}
			// 3 and 4. Upstream answers and streams carrying the number (created, an argument string,
			// an embedding value, the usage).
			for _, um := range []string{"exp:" + x, "expusage:" + x} {
				f.mode.Store(um)
				for _, ep := range []string{"chat", "responses", "embeddings"} {
					for _, stream := range []bool{false, true} {
						if stream && ep == "embeddings" {
							continue
						}
						path, body := bodyFor(ep, routeOf(ep, "1"), "ex", stream)
						b, _ := json.Marshal(body)
						st, ans := send(fmt.Sprintf("%s upstream %s stream=%v", um, ep, stream), "POST", path, appKey, b)
						if um == "exp:"+x && ep != "embeddings" && st == 200 && !strings.Contains(ans, strings.Trim(string(argsJSON), `"`)) {
							t.Fatalf("%s %s upstream %s stream=%v: the argument string did not pass through: %s", mode, x, ep, stream, ans)
						}
					}
				}
				f.mode.Store("ok")
			}
		}
		if r, err := http.Get(e.gw.URL + "/healthz"); err != nil || r.StatusCode != 200 {
			t.Fatalf("%s: the gateway is down after the inputs", mode)
		}
		return out
	}
	ex, lib := run("exec"), run("lib")
	if len(ex) != len(lib) {
		t.Fatalf("exec answered %d requests, lib %d", len(ex), len(lib))
	}
	for i := range ex {
		if ex[i] != lib[i] {
			t.Errorf("%s: exec and lib differ\nexec: %s\nlib:  %s", ex[i].what, ex[i].answer, lib[i].answer)
		}
	}
	if !t.Failed() {
		t.Logf("PASS %d requests with 1e99999 and 1e999999 (bodies of every route, tool-call arguments, upstream answers and streams): each under 1 s (fastest of 3), never 500, exec == lib, the gateway up", len(ex))
	}
}

// volatile are the members whose values differ between two gateways answering the same requests:
// ids the gateway or the mock draw, secrets, times of the wall clock.
var volatile = regexp.MustCompile(`"(id|request_id|original_request_id|key|secret|prefix|created|created_at|last_used_at|started_at|response_id|item_id|call_id|system_fingerprint|config_sha256)":\s*("(?:[^"\\]|\\.)*"|-?[0-9][0-9.eE+-]*)`)

var volatileIDs = regexp.MustCompile(`(chatcmpl|resp|msg|req|key|evt|call|fc|rs)_[A-Za-z0-9]+`)

func normalize(s string) string {
	s = volatile.ReplaceAllString(s, `"$1":"*"`)
	return volatileIDs.ReplaceAllString(s, `${1}_*`)
}

// expAnswer is the mock's answer to r with the number x written into it: created/created_at, an
// embedding value, a tool-call argument string, and (usage) the usage counts.
func expAnswer(e *env, w http.ResponseWriter, r *http.Request, x string, usage bool) {
	rec := httptest.NewRecorder()
	e.up.ServeHTTP(rec, r)
	out := rec.Body.String()
	out = regexp.MustCompile(`"(created|created_at)":\s*\d+`).ReplaceAllString(out, `"$1":`+x)
	out = regexp.MustCompile(`"embedding":\s*\[`).ReplaceAllString(out, `"embedding":[`+x+`,`)
	if usage {
		out = usageRe.ReplaceAllString(out, `"${1}":`+x)
	}
	args, _ := json.Marshal(`{"v":` + x + `,"w":[` + x + `]}`)
	// The answer's text becomes the argument string, so that a passed-through answer carries it.
	out = regexp.MustCompile(`"(content|text|delta)":\s*"[^"]*"`).ReplaceAllString(out, `"$1":`+string(args))
	for k, vs := range rec.Header() {
		if k != "Content-Length" {
			w.Header()[k] = vs
		}
	}
	w.WriteHeader(rec.Code)
	io.WriteString(w, out)
}

// TestManyExponents: a request of many numbers with an exponent is sent on at most about ten times
// longer than it came, and with big exponents as it was written.
func TestManyExponents(t *testing.T) {
	e, f := errorsSetup(t)
	var sent atomic.Int64
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		sent.Store(int64(len(b)))
		r.Body = io.NopCloser(bytes.NewReader(b))
		f.serve(w, r)
	})
	e.override.Store(&h)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "many", "plan": "pro"}, 201)
	for _, c := range []struct {
		number string
		times  int
	}{{"1e9999", 1}, {"1e50", 1}, {"1e49", 11}, {"1e-49", 11}} {
		schema := `{"type":"number","enum":[` + strings.Repeat(c.number+",", 1999) + c.number + `]}`
		for path, body := range map[string]string{
			"/v1/chat/completions": `{"model":"c3","user":"many","messages":[{"role":"user","content":"hi"}],"tools":[{"type":"function","function":{"name":"f","parameters":` + schema + `}}]}`,
			"/v1/responses":        `{"model":"r3","user":"many","input":"hi","tools":[{"type":"function","name":"f","parameters":` + schema + `}]}`,
		} {
			req, _ := http.NewRequest("POST", e.gw.URL+path, strings.NewReader(body))
			req.Header.Set("Authorization", "Bearer "+appKey)
			req.Header.Set("content-type", "application/json")
			r, err := http.DefaultClient.Do(req)
			if err != nil {
				t.Fatal(err)
			}
			b, _ := io.ReadAll(r.Body)
			r.Body.Close()
			// A provider may refuse such a number: what counts is the length it was sent.
			if n := sent.Swap(0); r.StatusCode >= 500 || n == 0 || n > int64(c.times*len(body)+1000) {
				t.Errorf("%s with %s: %d, %d bytes sent on of %d: %.300s", path, c.number, r.StatusCode, n, len(body), b)
			}
		}
	}
}
