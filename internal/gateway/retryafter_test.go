package gateway_test

import (
	"fmt"
	"net/http"
	"strconv"
	"testing"
)

// TestRetryAfter: Retry-After, in whole seconds of at least 1, on every 429 and 503 the gateway
// answers for a reason that ends.
func TestRetryAfter(t *testing.T) {
	e, f := errorsSetup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "ra", "plan": "pro"}, 201)
	n := 0
	check := func(what string, a answer, status int, want string) {
		t.Helper()
		n++
		if a.status != status || a.hdr.Get("Retry-After") != want {
			t.Fatalf("%s: %d Retry-After %q, want %d Retry-After %s: %s", what, a.status, a.hdr.Get("Retry-After"), status, want, a.body)
		}
	}
	for _, c := range []struct{ mode, route, want string }{
		{"status:429", "1", "7"},        // the provider's Retry-After: 7
		{"status:429date", "1", "9"},    // an HTTP-date 9 s after the gateway's clock
		{"both429", "3", "4"},           // every target 429 (7 and 4): the smallest
		{"status:429frac", "1", "3"},    // 2.5 s: whole seconds, rounded up
		{"status:429past", "1", "1"},    // a date already past: at least 1
		{"status:429none", "1", ""},     // none given: none sent
		{"status:429bad", "1", ""},      // not a number nor a date: none sent
		{"status:429zero", "1", "1"},    // 0: at least 1
		{"status:429huge", "1", "3600"}, // passed on as given
	} {
		f.mode.Store(c.mode)
		for _, ep := range []string{"chat", "responses", "embeddings"} {
			for _, stream := range []bool{false, true} {
				if stream && ep == "embeddings" {
					continue
				}
				check(fmt.Sprintf("%s %s stream=%v", c.mode, ep, stream), e.send(bodyFor(ep, routeOf(ep, c.route), "ra", stream)), 429, c.want)
				e.clock.Add(4000) // past the deployment's rest (its provider asked for up to 3600 s)
			}
		}
	}
	// The gateway's own limit: rpm 1, the second request in the minute is refused 429 rpm_reached
	// with the seconds until the window frees (the core's resets_at).
	f.mode.Store("ok")
	e.mustAdmin("PUT", "/v1/admin/users/ra", map[string]any{"plan": "pro", "rpm": 1}, 200)
	for _, ep := range []string{"chat", "responses", "embeddings"} {
		e.clock.Add(61) // a fresh minute
		if a := e.send(bodyFor(ep, routeOf(ep, "2"), "ra", false)); a.status != 200 {
			t.Fatalf("rpm 1, first request: %d %s", a.status, a.body)
		}
		e.clock.Add(20)
		a := e.send(bodyFor(ep, routeOf(ep, "2"), "ra", false))
		er := shaped(t, "rpm_reached", []byte(a.body))
		sp, _ := er["provant"].(map[string]any)
		resets, _ := sp["resets_at"].(float64)
		if er["code"] != "rpm_reached" || resets == 0 {
			t.Fatalf("rpm 1, second request: %d %s", a.status, a.body)
		}
		// The core answers the window's end as resets_at (it is given the minute's count only).
		want := int64(resets) - e.clock.Load()
		if want < 1 || want > 60 {
			t.Fatalf("rpm_reached: resets_at %v is %d s away", resets, want)
		}
		check("rpm_reached "+ep, a, 429, strconv.FormatInt(want, 10))
	}
	t.Logf("PASS %d answers: Retry-After from the provider (seconds, HTTP-date, the smallest of every target's, rounded up, at least 1) on chat, responses and embeddings, stream and non-stream; rpm_reached from the core's resets_at", n)
}

// TestRetryAfterNoTarget: a 503 no_target, every target of the route resting, carries the seconds
// until the first resting deployment returns (health allowed_fails 3, cooldown 60).
func TestRetryAfterNoTarget(t *testing.T) {
	e := setup(t)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "nt", "plan": "pro"}, 201)
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("content-type", "application/json")
		w.WriteHeader(500)
		w.Write([]byte(`{"error":{"message":"down","type":"server_error"}}`))
	})
	e.override.Store(&h)
	defer e.override.Store(nil)
	// Four failures 10 s apart: the fourth puts the deployment over allowed_fails 3; it returns
	// when the first of them is 60 s old.
	t0 := e.clock.Load()
	for i := 0; i < 4; i++ {
		if r := e.chat("nt", "cheap", "fail", nil); r.Status < 500 {
			t.Fatalf("failure %d: %d %s", i, r.Status, r.Raw)
		}
		e.clock.Add(10)
	}
	// now t0+40: the first failure (t0) is 60 s old at t0+60, so 20 s.
	r := e.chat("nt", "cheap", "resting", nil)
	if r.Status != 503 || r.Header.Get("Retry-After") != "20" {
		t.Fatalf("resting: %d Retry-After %q (clock +%d): %s", r.Status, r.Header.Get("Retry-After"), e.clock.Load()-t0, r.Raw)
	}
	e.clock.Add(15)
	r = e.chat("nt", "cheap", "resting", nil)
	if r.Status != 503 || r.Header.Get("Retry-After") != "5" {
		t.Fatalf("resting, 15 s later: %d Retry-After %q: %s", r.Status, r.Header.Get("Retry-After"), r.Raw)
	}
	e.override.Store(nil)
	e.clock.Add(6)
	if r := e.chat("nt", "cheap", "back", nil); r.Status != 200 {
		t.Fatalf("after Retry-After: %d %s", r.Status, r.Raw)
	}
	t.Log("PASS 503 no_target: Retry-After 20, then 5 (the first resting deployment's return), and 200 once it passed")
}
