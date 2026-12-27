package gateway_test

import (
	"bufio"
	"encoding/json"
	"fmt"
	"strings"
	"testing"
)

// streamTo sends a stream request and reads it like a strictly sequential client: up to its
// terminal event (data: [DONE] or response.completed), where it stops reading and closes the
// connection, or to its end. The status, the lines read, and whether the terminal event came.
func (e *env) streamTo(t *testing.T, path, route, user, text string) (int, []string, bool) {
	t.Helper()
	var body map[string]any
	if path == "/v1/responses" {
		body = respBody(route, text, map[string]any{"user": user, "stream": true})
	} else {
		body = chatBody(route, text, map[string]any{"user": user, "stream": true,
			"stream_options": map[string]any{"include_usage": true}})
	}
	hr := e.post(path, body, map[string]string{"Authorization": "Bearer " + appKey})
	defer hr.Body.Close()
	var lines []string
	done := false
	sc := bufio.NewScanner(hr.Body)
	sc.Buffer(make([]byte, 1<<20), 1<<24)
	for sc.Scan() {
		l := sc.Text()
		lines = append(lines, l)
		if l == "data: [DONE]" || l == "event: response.completed" {
			done = true
			break
		}
	}
	return hr.StatusCode, lines, done
}

// TestSequentialAfterDone: a strictly sequential client reads each stream to its terminal event
// before sending the next request. 20 users on plan free each send 3 streams (route default) that
// use up the plan's month (tokens:300000); the charges wait 200 ms in the group commit
// (PROVANT_LEDGER_BATCH_WAIT_MS). The terminal event is written only after the charge commits, so
// each user's first stream is admitted and the next two are refused (402): 0 of 20 users get a
// second stream admitted on the used-up limit, and the ledger has 20 rows.
func TestSequentialAfterDone(t *testing.T) {
	t.Setenv("PROVANT_LEDGER_BATCH_WAIT_MS", "200")
	e := setup(t)
	for _, path := range []string{"/v1/chat/completions", "/v1/responses"} {
		over, rows := 0, 0
		var per []string
		for u := 0; u < 20; u++ {
			uid := fmt.Sprintf("seq%d-%s", u, strings.Trim(strings.ReplaceAll(path, "/", "-"), "-"))
			e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": uid, "plan": "free"}, 201)
			var st []int
			for i := 0; i < 3; i++ {
				code, _, done := e.streamTo(t, path, "default", uid, fmt.Sprintf("tokens:300000 s%d", i))
				if code == 200 && !done {
					t.Fatalf("%s %s stream %d: 200 without its terminal event", path, uid, i)
				}
				st = append(st, code)
			}
			if st[1] == 200 || st[2] == 200 {
				over++
			}
			per = append(per, fmt.Sprint(st))
			n, _ := e.rowsOfUser(uid)
			rows += n
		}
		if over != 0 || rows != 20 {
			t.Fatalf("%s: %d of 20 users got a second stream admitted after the first one's terminal event; ledger rows %d (want 20); statuses %v",
				path, over, rows, per)
		}
		t.Logf("PASS %s: 20 sequential users, 3 streams each over a used-up limit: 0 second streams admitted (each [200 402 402]), 20 ledger rows", path)
	}
}

// TestStreamEndChargeFails: when a stream's charge cannot be committed (here a database trigger
// refuses the user's ledger rows), the stream ends with an error event (code charge_failed) and
// never with its terminal event, on /v1/chat/completions and /v1/responses.
func TestStreamEndChargeFails(t *testing.T) {
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "failme", "plan": "pro"}, 201)
	var stmts []string
	if e.st.Dialect == "postgres" {
		stmts = []string{
			`CREATE OR REPLACE FUNCTION provant_test_fail() RETURNS trigger AS $$ BEGIN RAISE EXCEPTION 'injected ledger failure'; END $$ LANGUAGE plpgsql`,
			`CREATE TRIGGER provant_test_fail BEFORE INSERT ON ledger FOR EACH ROW WHEN (NEW.user_id = 'failme') EXECUTE FUNCTION provant_test_fail()`,
		}
	} else {
		stmts = []string{`CREATE TRIGGER provant_test_fail BEFORE INSERT ON ledger WHEN NEW.user_id = 'failme' BEGIN SELECT RAISE(ABORT, 'injected ledger failure'); END`}
	}
	for _, q := range stmts {
		if _, err := e.st.DB.Exec(q); err != nil {
			t.Fatal(err)
		}
	}
	logs := captureLogs(t)
	for _, run := range [][2]string{{"/v1/chat/completions", "hello"}, {"/v1/responses", "hello"},
		{"/v1/chat/completions", "hello nousage"}, {"/v1/responses", "hello nousage"}} {
		// "nousage": the provider reports no usage, the charge is the core's estimate
		path := run[0]
		logs.Reset()
		unb := e.metric(`provant_unbilled_total{reason="charge_failed"}`)
		code, lines, done := e.streamTo(t, path, "cheap", "failme", run[1])
		text := strings.Join(lines, "\n")
		if code != 200 || done || !strings.Contains(text, "charge_failed") {
			t.Fatalf("%s: %d, terminal event %v, charge_failed %v:\n%.600s", path, code, done, strings.Contains(text, "charge_failed"), text)
		}
		// The error event carries provant {origin: gateway}, as the gateway's other errors do: in
		// the error object on the chat path, beside type "error" on /v1/responses.
		var ev map[string]any
		for _, l := range lines {
			if d, ok := strings.CutPrefix(l, "data: "); ok && strings.Contains(d, "charge_failed") {
				json.Unmarshal([]byte(d), &ev)
			}
		}
		if er, ok := ev["error"].(map[string]any); ok {
			ev = er
		}
		if sp, _ := ev["provant"].(map[string]any); ev["code"] != "charge_failed" || sp["origin"] != "gateway" {
			t.Fatalf("%s: the charge_failed event has no provant origin gateway:\n%.600s", path, text)
		}
		if n, _ := e.rowsOfUser("failme"); n != 0 {
			t.Fatalf("%s: %d ledger rows", path, n)
		}
		if got := e.metric(`provant_unbilled_total{reason="charge_failed"}`); got != unb+1 {
			t.Fatalf("%s %q: provant_unbilled_total{reason=\"charge_failed\"} %v -> %v", path, run[1], unb, got)
		}
		var errLines []string
		for _, l := range strings.Split(logs.String(), "\n") {
			if strings.Contains(l, "level=ERROR") && strings.Contains(l, "reason=charge_failed") {
				errLines = append(errLines, l)
			}
		}
		if len(errLines) != 1 {
			t.Fatalf("%s %q: %d ERROR lines with reason=charge_failed, want 1:\n%s", path, run[1], len(errLines), logs.String())
		}
		t.Logf("PASS %s %q: the charge failed to commit: the stream ended with an error event (charge_failed, provant origin gateway), no terminal event, one ERROR line, provant_unbilled_total{reason=\"charge_failed\"} +1", path, run[1])
	}
}
