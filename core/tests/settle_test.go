package tests

import (
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

func TestSettle(t *testing.T) {
	for _, backend := range []string{"exec", "lib"} {
		t.Run(backend, func(t *testing.T) {
			c, err := core.Open(backend, "../app")
			if err != nil {
				t.Fatal(err)
			}
			left := false
			check := func(policy string, dispatched bool, status, answer any, want string) {
				t.Helper()
				var v struct{ Verdict, Reason string }
				got := "refused"
				if err := c.RunJSON("settle", map[string]any{"policy": policy, "dispatched": dispatched, "status": status, "left": left, "answer": answer}, &v); err == nil {
					got = v.Verdict
				}
				if got == "review" {
					got = v.Reason
				} else if v.Reason != "" {
					got += " " + v.Reason
				}
				if got != want {
					t.Errorf("%s, dispatched %v, status %v, left %v, %v: %s, want %s", policy, dispatched, status, left, answer, got, want)
				}
			}
			for _, policy := range []string{"postpaid", "reserved"} {
				check(policy, false, nil, nil, "cancel")
				for _, status := range []int{400, 404, 407, 409, 429, 499} {
					check(policy, true, status, nil, "cancel")
				}
				for _, status := range []any{nil, 200, 204, 302, 399, 408, 500, 503} {
					check(policy, true, status, nil, "upstream_indeterminate")
				}
				// The client left. That the provider refused, or was not asked, is still the first word.
				gone := "client_left"
				if policy == "postpaid" {
					gone = "cancel client_left"
				}
				left = true
				check(policy, false, nil, nil, "cancel")
				check(policy, true, 429, nil, "cancel")
				for _, status := range []any{nil, 200, 408, 500} {
					check(policy, true, status, nil, gone)
				}
				left = false
				a := map[string]any{"stream_end": "", "projection_rejected": false, "estimated": false,
					"tokens": [5]int{1, 2, 3, 4, 5}, "ceiling": [5]int{1, 2, 3, 4, 5}, "hold": map[string]int{"held": 7, "amount": 7}}
				answered := func(want string) {
					t.Helper()
					check(policy, true, 200, a, want)
				}
				answered("commit")
				a["stream_end"] = "clean"
				answered("commit")
				check(policy, false, 200, a, "refused")
				check(policy, true, nil, a, "refused")
				check(policy, true, 404, a, "refused")
				// Every fact below is unsafe and wins over the ones before it.
				for i := range 5 {
					ceiling := [5]int{1, 2, 3, 4, 5}
					ceiling[i]--
					a["ceiling"] = ceiling
					answered("usage_outside_contract")
				}
				delete(a, "ceiling")
				answered("usage_outside_contract")
				covered := "usage_outside_contract" // no hold under postpaid
				if policy == "reserved" {
					covered = "exceeds_reservation"
				}
				a["hold"] = map[string]int{"held": 7, "amount": 8}
				answered(covered)
				delete(a, "hold")
				answered(covered)
				a["estimated"] = true
				answered("estimated_usage")
				for _, end := range []string{"cut", "too_large"} {
					a["stream_end"] = end
					answered("incomplete_stream")
				}
				// A client that left cuts a stream; it neither makes one too large nor changes one that ended.
				left = true
				answered("incomplete_stream")
				a["stream_end"] = "clean"
				answered("estimated_usage")
				a["stream_end"] = "cut"
				answered(gone)
				a["projection_rejected"] = true
				answered("projection_rejected")
				left = false
				answered("projection_rejected")
				a["stream_end"] = "unknown"
				answered("refused")
			}
			check("other", false, nil, nil, "refused")
		})
	}
}
