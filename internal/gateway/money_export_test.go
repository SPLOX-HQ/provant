package gateway_test

// Exported amounts: with the concurrent Stripe exporter, per Stripe customer (two users share cus_1)
// the meter values sent plus the final carry equal the exact ledger total (cost in cents, charge in
// credits); tokens and requests exact; Metronome properties byte for byte the ledger's strings. The
// test adds up exact amounts to check them; the gateway itself does no money arithmetic.

import (
	"context"
	"fmt"
	"math/big"
	"math/rand"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/gateway"
)

func TestMoneyExportAmounts(t *testing.T) {
	e := setup(t)
	ctx := context.Background()
	users := map[string]string{"eu1": "pro", "eu2": "pro", "eu3": "free", "eu4": "pro"}
	for u, p := range users {
		e.mustAdmin("PUT", "/v1/admin/users/"+u, map[string]any{"plan": p}, 201)
	}
	// eu1 and eu3 share one Stripe customer
	mapCustomers(e, map[string]map[string]any{"eu1": {"stripe": "cus_1", "metronome": "m_1"}, "eu2": {"stripe": "cus_2", "metronome": "m_2"},
		"eu3": {"stripe": "cus_1", "metronome": "m_3"}, "eu4": {"stripe": "cus_4", "metronome": "m_4"}})
	k := e.vkey(map[string]any{"user": "eu1", "name": "exp"})
	rng := rand.New(rand.NewSource(10))
	names := []string{"eu1", "eu2", "eu3", "eu4"}
	served := 0
	for i := 0; i < 70; i++ {
		u := names[rng.Intn(4)]
		route := []string{"cheap", "default"}[rng.Intn(2)]
		text := fmt.Sprintf("tokens:%d", []int{1, 3, 77, 1000, 37300, 99991}[rng.Intn(6)])
		var r resp
		if i%9 == 0 {
			r = e.chatKey(k["key"].(string), "cheap", text)
		} else if i%5 == 0 {
			r = e.do("POST", "/v1/chat/completions", chatBody(route, text, map[string]any{"user": u, "stream": true,
				"stream_options": map[string]any{"include_usage": true}}), map[string]string{"Authorization": "Bearer " + appKey})
		} else {
			r = e.chat(u, route, text, nil)
		}
		if r.Status == 200 {
			served++
		}
	}
	time.Sleep(200 * time.Millisecond)

	// the exact ledger, per Stripe customer
	cust := map[string]string{"eu1": "cus_1", "eu2": "cus_2", "eu3": "cus_1", "eu4": "cus_4"}
	type sums struct {
		cents, credits *big.Rat
		tokens, n      int64
	}
	want := map[string]*sums{}
	rows, err := e.st.DB.Query(`SELECT request_id, user_id, cost_num, cost_den, charge_num, charge_den, tokens_total FROM ledger`)
	if err != nil {
		t.Fatal(err)
	}
	ledger := map[string][6]string{}
	for rows.Next() {
		var id, u, cn, cd, hn, hd string
		var tk int64
		rows.Scan(&id, &u, &cn, &cd, &hn, &hd, &tk)
		ledger[id] = [6]string{u, cn, cd, hn, hd, fmt.Sprint(tk)}
		c := cust[u]
		if want[c] == nil {
			want[c] = &sums{new(big.Rat), new(big.Rat), 0, 0}
		}
		cost, _ := new(big.Rat).SetString(cn + "/" + cd)
		charge, _ := new(big.Rat).SetString(hn + "/" + hd)
		want[c].cents.Add(want[c].cents, new(big.Rat).Mul(cost, big.NewRat(100, 1)))
		want[c].credits.Add(want[c].credits, charge)
		want[c].tokens += tk
		want[c].n++
	}
	rows.Close()
	t.Logf("served %d, ledger rows %d", served, len(ledger))

	run := func(cfg gateway.ExportConfig) {
		t.Helper()
		e.mustAdmin("POST", "/v1/admin/exporters/"+cfg.Name+"/reset", map[string]any{"cursor": "0"}, 200)
		x, err := e.srv.AddExporter(cfg)
		if err != nil {
			t.Fatal(err)
		}
		for i := 0; i < 40; i++ {
			if err := x.RunOnce(ctx); err != nil {
				t.Fatal(err)
			}
		}
		x.Stop()
	}
	for _, v := range []string{"cost_cents", "credits", "tokens", "requests"} {
		mb, u := newBilling(t, "sk_test_mock")
		cfg := gateway.ExportConfig{Name: "stripe", URL: u, Key: "sk_test_mock", Meter: "m_" + v, Value: v, Batch: 7,
			Backoff: time.Millisecond, MaxBackoff: 5 * time.Millisecond}
		run(cfg)
		carries, _ := e.st.Carries(ctx, "stripe", cfg.Meter)
		sent := map[string]*big.Rat{}
		for _, ev := range mb.Stripe() {
			c := ev.Get("payload[stripe_customer_id]")
			n, ok := new(big.Rat).SetString(ev.Get("payload[value]"))
			if !ok {
				t.Fatalf("value %q", ev.Get("payload[value]"))
			}
			if sent[c] == nil {
				sent[c] = new(big.Rat)
			}
			sent[c].Add(sent[c], n)
		}
		for c, w := range want {
			got := new(big.Rat)
			if sent[c] != nil {
				got.Set(sent[c])
			}
			carry := new(big.Rat)
			if cr, ok := carries[c]; ok {
				carry.SetString(cr.Num + "/" + cr.Den)
			}
			var exp *big.Rat
			switch v {
			case "cost_cents":
				exp = w.cents
			case "credits":
				exp = w.credits
			case "tokens":
				exp = new(big.Rat).SetInt64(w.tokens)
			case "requests":
				exp = new(big.Rat).SetInt64(w.n)
			}
			total := new(big.Rat).Add(got, carry)
			status := "OK"
			if total.Cmp(exp) != 0 {
				status = "MISMATCH"
			}
			t.Logf("%s stripe %-10s %s: sent %s + carry %s = %s, ledger %s", status, v, c, got.RatString(), carry.RatString(),
				total.RatString(), exp.RatString())
			if status != "OK" {
				t.Errorf("stripe %s %s mismatch", v, c)
			}
		}
		_, dups, _ := mb.Stats()
		t.Logf("stripe %s: %d events accepted, %d deduplicated resends, %d conflicts", v, len(mb.Stripe()), dups, mb.Conflicts())
	}

	// Metronome: every ledger row once, properties == the ledger strings
	mb, u := newBilling(t, "mt_mock")
	run(gateway.ExportConfig{Name: "metronome", URL: u, Key: "mt_mock", Event: "provant_usage", Batch: 7,
		Backoff: time.Millisecond, MaxBackoff: 5 * time.Millisecond})
	got := mb.Metronome()
	bad := 0
	for id, l := range ledger {
		ev, ok := got[id]
		if !ok {
			t.Errorf("metronome: %s missing", id)
			bad++
			continue
		}
		p, _ := ev["properties"].(map[string]any)
		for i, f := range []string{"user", "cost_num", "cost_den", "charge_num", "charge_den", "tokens"} {
			if p[f] != l[i] {
				t.Errorf("metronome %s: %s = %v, ledger %s", id, f, p[f], l[i])
				bad++
			}
		}
	}
	t.Logf("metronome: %d events, %d ledger rows, %d mismatches", len(got), len(ledger), bad)
	if bad == 0 && !t.Failed() {
		t.Logf("PASS export amounts: per Stripe customer sent + carry = ledger for cost_cents and credits, tokens and requests exact, Metronome %d of %d events equal to the ledger strings", len(got), len(ledger))
	}
}
