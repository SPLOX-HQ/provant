package gateway_test

import (
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
	"testing"
)

// TestExactAmountHeaders: with a credit of $0.03 and no markup a charge is a non-terminating
// decimal. X-Provant-Charge and X-Provant-Balance-Remaining carry the core's exact amount
// (num/den), equal to the ledger row and the balance, never a rounded one.
func TestExactAmountHeaders(t *testing.T) {
	e := setup(t)
	e.reconfigure(map[string]any{"billing": json.RawMessage(`{"unit": {"credits": {"num": 3, "den": 100}}, ` +
		`"plans": {"free": {"limits": [{"name": "month", "window": "calendar_month", "amount": 100}]}, ` +
		`"pro": {"limits": [{"name": "5h", "window": {"rolling_hours": 5}, "amount": 500}, {"name": "7d", "window": {"rolling_days": 7}, "amount": 5000}]}, ` +
		`"prepaid": {"prepaid": true}}, ` +
		`"prices": {"markup_percent": 0}}`)})
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "x3", "plan": "prepaid"}, 201)
	e.mustAdmin("POST", "/v1/admin/balances/user:x3/credit", map[string]any{"op_id": "x3-1", "amount": 10}, 200)
	thirds := 0
	for i, tokens := range []int{12345, 1000, 777} {
		id := fmt.Sprintf("x3-%d", i)
		r := e.chat("x3", "cheap", fmt.Sprintf("tokens:%d exact", tokens), map[string]string{"X-Request-Id": id})
		if r.Status != 200 {
			t.Fatalf("%d tokens: %d %s", tokens, r.Status, r.Raw)
		}
		rec := e.record(id)
		charge := r.Header.Get("X-Provant-Charge")
		if charge != exact(rec["charge"]) {
			t.Fatalf("%d tokens: X-Provant-Charge %q, the ledger row's charge %s", tokens, charge, exact(rec["charge"]))
		}
		if strings.Contains(charge, ".") {
			t.Fatalf("%d tokens: X-Provant-Charge %q is a decimal", tokens, charge)
		}
		if _, d, ok := strings.Cut(charge, "/"); ok {
			if dn, _ := strconv.ParseInt(d, 10, 64); dn%3 == 0 {
				thirds++
			}
		}
		bal := e.mustAdmin("GET", "/v1/admin/balances/user:x3", nil, 200).Body
		if got := r.Header.Get("X-Provant-Balance-Remaining"); got != exact(bal["balance_exact"]) {
			t.Fatalf("%d tokens: X-Provant-Balance-Remaining %q, the balance %s (%v)", tokens, got, exact(bal["balance_exact"]), bal)
		}
		t.Logf("%d tokens: X-Provant-Charge %s = the ledger row; X-Provant-Balance-Remaining %s = the balance", tokens, charge, r.Header.Get("X-Provant-Balance-Remaining"))
	}
	if thirds == 0 {
		t.Fatal("no charge with a denominator divisible by 3: the test does not reach a non-terminating amount")
	}
}
