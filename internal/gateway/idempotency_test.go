package gateway_test

import (
	"fmt"
	"os"
	"strings"
	"sync"
	"testing"
)

// TestRequestIDNotAKey: the ledger key is the gateway's own id, and the client's X-Request-Id is
// only kept as client_request_id. The same X-Request-Id sent sequentially, by another user (bob
// reusing alice's id) and 20 times at once gives answers that are all charged: ledger rows =
// answers, X-Provant-Charged true on each.
func TestRequestIDNotAKey(t *testing.T) {
	e := setup(t)
	for _, u := range []string{"alice", "bob"} {
		e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": u, "plan": "pro"}, 201)
	}
	var mu sync.Mutex
	answers, uncharged := 0, 0
	seen := map[string]bool{}
	check := func(what string, r resp) {
		mu.Lock()
		defer mu.Unlock()
		if r.Status != 200 {
			t.Errorf("%s: %d %s", what, r.Status, r.Raw)
			return
		}
		answers++
		id := r.Header.Get("X-Request-Id")
		if r.Header.Get("X-Provant-Charged") == "false" || r.Header.Get("X-Provant-Charge-Error") != "" || id == "" || seen[id] || id == "same-id" {
			uncharged++
			t.Errorf("%s: charged %q, charge error %q, request id %q", what, r.Header.Get("X-Provant-Charged"),
				r.Header.Get("X-Provant-Charge-Error"), id)
		}
		seen[id] = true
	}
	h := map[string]string{"X-Request-Id": "same-id"}
	check("alice #1", e.chat("alice", "cheap", "hello", h))
	check("alice #2 (sequential, same id)", e.chat("alice", "cheap", "a different, longer prompt tokens:30000", h))
	check("bob reusing alice's id", e.chat("bob", "cheap", "hello", h))
	var wg sync.WaitGroup
	for i := 0; i < 20; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			u := "alice"
			if i%2 == 1 {
				u = "bob"
			}
			check(fmt.Sprintf("concurrent #%d (%s)", i, u), e.chat(u, "cheap", "hello", h))
		}(i)
	}
	wg.Wait()
	rows, _ := e.rowsOf("same-id")
	if rows != answers || uncharged != 0 {
		t.Fatalf("%d answers, %d ledger rows with client_request_id same-id, %d uncharged", answers, rows, uncharged)
	}
	rec := e.mustAdmin("GET", "/v1/admin/ledger/"+e.idOf("same-id"), nil, 200)
	csv := e.admin("GET", "/v1/admin/ledger.csv", nil).Raw
	// the CSV's client_request_id column is the one before estimated_parts (empty: not estimated)
	if rec.Body["client_request_id"] != "same-id" || !strings.Contains(strings.SplitN(csv, "\n", 2)[0], "client_request_id,estimated_parts") ||
		strings.Count(csv, ",same-id,\n") != answers {
		t.Fatalf("client_request_id: record %v, csv header %q, %d csv rows end with it", rec.Body["client_request_id"],
			strings.SplitN(csv, "\n", 2)[0], strings.Count(csv, ",same-id,\n"))
	}
	t.Logf("PASS one X-Request-Id sent %d times (sequential, by another user, 20 at once): %d answers, %d ledger rows, 0 uncharged; kept as client_request_id (record, CSV)", answers, answers, rows)
}

// TestRequestIDRateLimits: a plan with rpm 3 and tpm 5000 refuses requests that carry one fixed
// X-Request-Id exactly as it refuses them without it.
func TestRequestIDRateLimits(t *testing.T) {
	e := setup(t)
	b, _ := os.ReadFile(e.cfg)
	text := strings.Replace(string(b), `"plans": {`, `"plans": {"rl": {"limits": [{"name": "day", "window": "calendar_day", "amount": 1000000}], "rpm": 3, "tpm": 5000}, `, 1)
	os.WriteFile(e.cfg, []byte(text), 0o600)
	if err := e.srv.Reload(); err != nil || !strings.Contains(text, `"rl"`) {
		t.Fatalf("plan rl: %v", err)
	}
	statuses := func(user string, h map[string]string) []int {
		e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": user, "plan": "rl"}, 201)
		var out []int
		for i := 0; i < 6; i++ {
			out = append(out, e.chat(user, "cheap", fmt.Sprintf("tokens:4000 x%d", i), h).Status)
		}
		return out
	}
	with := statuses("rl1", map[string]string{"X-Request-Id": "rl-fixed"})
	without := statuses("rl2", nil)
	if fmt.Sprint(with) != fmt.Sprint(without) || without[len(without)-1] != 429 {
		t.Fatalf("rpm 3 / tpm 5000: with one fixed X-Request-Id %v, without %v (want the same, ending in 429)", with, without)
	}
	t.Logf("PASS plan rpm 3 / tpm 5000, requests of 4000 tokens: with one fixed X-Request-Id %v = without %v", with, without)
}

// TestIdempotencyKey: an Idempotency-Key, scoped to (user, key), is recorded at admission before the
// upstream call. On /v1/chat/completions, /v1/responses and /v1/embeddings: 20 concurrent requests
// with one key give exactly 1 upstream call, one 200 and 19 x 409 idempotency_key_reused naming the
// original request id; a reuse after the first completed is 409 too; the same key from another user
// is independent; after PROVANT_IDEMPOTENCY_TTL_S the key is accepted again.
func TestIdempotencyKey(t *testing.T) {
	t.Setenv("PROVANT_IDEMPOTENCY_TTL_S", "600")
	e := setupWith(t, "testdata/features.json")
	for _, u := range []string{"alice", "bob"} {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": "pro"}, 201)
	}
	send := func(path, user, key string) resp {
		h := map[string]string{"Authorization": "Bearer " + appKey, "Idempotency-Key": key}
		switch path {
		case "/v1/responses":
			return e.do("POST", path, respBody("resp", "hello", map[string]any{"user": user}), h)
		case "/v1/embeddings":
			return e.do("POST", path, map[string]any{"model": "embed", "input": "hello", "user": user}, h)
		}
		return e.do("POST", path, chatBody("cheap", "hello", map[string]any{"user": user}), h)
	}
	for _, path := range []string{"/v1/chat/completions", "/v1/responses", "/v1/embeddings"} {
		key := "idem-" + strings.TrimPrefix(path, "/v1/")
		calls := e.up.Calls.Load()
		out := make([]resp, 20)
		var wg sync.WaitGroup
		for i := range out {
			wg.Add(1)
			go func(i int) { defer wg.Done(); out[i] = send(path, "alice", key) }(i)
		}
		wg.Wait()
		var ok []resp
		reused := 0
		for _, r := range out {
			switch {
			case r.Status == 200:
				ok = append(ok, r)
			case r.Status == 409 && errCode(r) == "idempotency_key_reused":
				reused++
			default:
				t.Fatalf("%s: %d %s", path, r.Status, r.Raw)
			}
		}
		if len(ok) != 1 || reused != 19 || e.up.Calls.Load()-calls != 1 {
			t.Fatalf("%s, 20 at once with one key: %d x 200, %d x 409, %d upstream calls (want 1, 19, 1)", path, len(ok), reused, e.up.Calls.Load()-calls)
		}
		orig := ok[0].Header.Get("X-Request-Id")
		for _, r := range out {
			if r.Status == 409 {
				er := r.Body["error"].(map[string]any)
				sp, _ := er["provant"].(map[string]any)
				if sp["original_request_id"] != orig || sp["origin"] != "gateway" || !strings.Contains(er["message"].(string), orig) || er["type"] != "invalid_request_error" {
					t.Fatalf("%s: 409 does not name the original request %s: %s", path, orig, r.Raw)
				}
			}
		}
		// After completion: still 409, no upstream call.
		calls = e.up.Calls.Load()
		if r := send(path, "alice", key); r.Status != 409 || e.up.Calls.Load() != calls {
			t.Fatalf("%s: reuse after completion: %d (+%d upstream calls) %s", path, r.Status, e.up.Calls.Load()-calls, r.Raw)
		}
		// Another user: independent.
		if r := send(path, "bob", key); r.Status != 200 {
			t.Fatalf("%s: the same key from bob: %d %s", path, r.Status, r.Raw)
		}
		t.Logf("PASS %s: 20 at once with one Idempotency-Key -> 1 upstream call, one 200 and 19 x 409 idempotency_key_reused naming %s; reuse after completion 409 without an upstream call; bob's same key independent (200)", path, orig)
	}
	// After the TTL the key is accepted again.
	e.clock.Add(601)
	if r := send("/v1/chat/completions", "alice", "idem-chat/completions"); r.Status != 200 {
		t.Fatalf("after PROVANT_IDEMPOTENCY_TTL_S: %d %s", r.Status, r.Raw)
	}
	t.Log("PASS after PROVANT_IDEMPOTENCY_TTL_S (600 s here) the key is accepted again")
}
