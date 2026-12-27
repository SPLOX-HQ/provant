package gateway

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"log/slog"
	"net/http"
	"strconv"
	"strings"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// The bookkeeping is the core's: every charge, refusal and balance operation is one ledger_step
// on the slice of the ledger it touches, inside one database transaction that holds that slice's
// keys. This file loads the slice, writes back exactly the rows the core returned, and then sends
// the webhooks and sets the headers the core returned. It computes no amount itself.

// windowStatus is one window as the core shows it (admit's windows, usage_view's status).
type windowStatus struct {
	Scope     string          `json:"scope"`
	Owner     string          `json:"owner"`
	Limit     string          `json:"limit"`
	Window    json.RawMessage `json:"window"`
	Start     int64           `json:"start"`
	ResetsAt  int64           `json:"resets_at"`
	Spent     core.Rat        `json:"spent"`
	Amount    core.Rat        `json:"amount"`
	Overdraft core.Rat        `json:"overdraft"`
}

// windowUse is a window and what is left of it (core's WindowUse).
type windowUse struct {
	Status    windowStatus `json:"status"`
	Remaining core.Rat     `json:"remaining"`
}

// ledgerHeaders is ledger_step's <headers>.
type ledgerHeaders struct {
	Cost       core.Rat        `json:"cost"`
	Charge     core.Rat        `json:"charge"`
	Unit       json.RawMessage `json:"unit"`
	Charged    bool            `json:"charged"`
	Tightest   *windowUse      `json:"tightest"`
	Balance    *core.Rat       `json:"balance"`
	Deployment string          `json:"deployment"`
	User       string          `json:"user"`
	// Estimated are the parts the core estimated (the record's estimated_parts, in its order;
	// empty when the provider's counts were used): X-Provant-Charge-Estimated.
	Estimated []string `json:"-"`
}

type webhook struct {
	Type string          `json:"type"`
	Data json.RawMessage `json:"data"`
}

type stepAnswer struct {
	Stepped *struct {
		Slice    store.Slice    `json:"slice"`
		Writes   []store.Write  `json:"writes"`
		Webhooks []webhook      `json:"webhooks"`
		Headers  *ledgerHeaders `json:"headers"`
	} `json:"ledger_stepped"`
	LedgerError    json.RawMessage `json:"ledger_error"`
	InvalidConfig  json.RawMessage `json:"invalid_config"`
	InvalidBilling json.RawMessage `json:"invalid_billing"`
}

func (a *stepAnswer) err() error {
	switch {
	case a.Stepped != nil:
		return nil
	case a.LedgerError != nil:
		return fmt.Errorf("ledger_error %s", a.LedgerError)
	case a.InvalidConfig != nil:
		return fmt.Errorf("invalid_config %s", a.InvalidConfig)
	case a.InvalidBilling != nil:
		return fmt.Errorf("invalid_billing %s", a.InvalidBilling)
	}
	return fmt.Errorf("ledger_step gave no answer")
}

func (ns *state) settings() map[string]any {
	var low any
	if r, ok := core.ParseAmount(ns.file.Webhooks.BalanceLow); ok {
		low = r
	}
	return map[string]any{"balance_low": low, "usage_recorded": ns.file.Webhooks.UsageRecorded}
}

func (s *Server) ledgerStep(ns *state, sl *store.Slice, event any) (*stepAnswer, error) {
	var a stepAnswer
	if err := ns.h.RunJSON("ledger_step_h", map[string]any{"settings": ns.settings(), "slice": sl, "event": event}, &a); err != nil {
		return nil, err
	}
	return &a, a.err()
}

// chargeLedger records one charge: in one transaction, the slice of the record (its ledger row
// by request id, the counters and marks of its windows, the balance it names), ledger_step, the
// rows it returns, and the outbox rows of the webhooks it returns (delivered by the Outbox after the
// commit). at is the request's time. On Postgres the transaction is a group-committed batch of
// charges (groupcommit.go); the headers are released only after it committed.
//
// streamEnd is why a streamed answer ended ("clean", "cut", "too_large"; "" for an answer that
// was not streamed), kept on the ledger row with its stream flag.
// keyID is the virtual key the request was made through ("" for an app key), kept on the ledger
// row; keyRec, when the key has limits of its own, is the core's charge of the same request for
// the key's limit user: ledger_step'ed in the same transaction on the key's windows (keys.go).
func (s *Server) chargeLedger(ctx context.Context, c *call, recRaw json.RawMessage,
	at int64, streamEnd, keyID, clientRequestID string, keyRec json.RawMessage, turn *store.Turn) (*ledgerHeaders, error) {
	ns := c.ns
	var rec store.Record
	d := json.NewDecoder(bytes.NewReader(recRaw))
	d.UseNumber()
	if err := d.Decode(&rec); err != nil {
		return nil, fmt.Errorf("charge record: %v", err)
	}
	pricing, err := s.price(c, &rec)
	if err != nil {
		return nil, err
	}
	keys := []string{store.RecordKey(rec.RequestID)}
	for _, w := range rec.Windows {
		keys = append(keys, store.WindowKey(w))
	}
	bo := rec.BalanceOwner()
	if bo != nil {
		keys = append(keys, store.BalanceKey(*bo))
	}
	var krec store.Record
	if keyRec != nil {
		d := json.NewDecoder(bytes.NewReader(keyRec))
		d.UseNumber()
		if err := d.Decode(&krec); err != nil {
			return nil, fmt.Errorf("key charge record: %v", err)
		}
		for _, w := range krec.Windows {
			keys = append(keys, store.WindowKey(w))
		}
	}
	var ans *stepAnswer
	step := func(tx *store.Tx) error {
		if keyRec != nil {
			ksl := store.EmptySlice()
			if err := tx.LoadKeyRecord(ksl, krec.RequestID); err != nil {
				return err
			}
			for _, w := range krec.Windows {
				if err := tx.LoadWindow(ksl, w); err != nil {
					return err
				}
			}
			kans, err := s.ledgerStep(ns, ksl, map[string]any{"charged": map[string]any{"record": keyRec, "time": at}})
			if err != nil {
				return err
			}
			if err := tx.ApplyKey(kans.Stepped.Writes, keyID, at); err != nil {
				return err
			}
		}
		tx.KeyID, tx.ClientRequestID, tx.StreamEnd = keyID, clientRequestID, streamEnd
		sl := store.EmptySlice()
		if err := tx.LoadRecord(sl, rec.RequestID); err != nil {
			return err
		}
		for _, w := range rec.Windows {
			if err := tx.LoadWindow(sl, w); err != nil {
				return err
			}
		}
		if bo != nil {
			if err := tx.LoadBalance(sl, *bo); err != nil {
				return err
			}
		}
		var err error
		ans, err = s.ledgerStep(ns, sl, map[string]any{"charged": map[string]any{"record": recRaw, "time": at}})
		if err != nil {
			return err
		}
		if err := tx.Apply(ans.Stepped.Writes, streamEnd != "", at); err != nil {
			return err
		}
		if pricing != nil {
			if err := tx.RecordPricing(rec.RequestID, pricing.snapshot, pricing.operation, pricing.payload); err != nil {
				return err
			}
		}
		if turn != nil {
			if err := tx.AppendTurn(ns.history.cipher, *turn, s.Now().Unix()); err != nil {
				return err
			}
		}
		// The charge's webhook events, in its transaction.
		return tx.AddOutbox(s.hookRows(ns, ans.Stepped.Webhooks))
	}
	if s.ledger != nil {
		// Postgres: in a batch with the other charges waiting (groupcommit.go); this returns after
		// the batch committed.
		err = s.ledger.do(ctx, shardOf(rec, bo), store.BatchEvent{Keys: keys, Fn: step, Record: rec.RequestID})
	} else {
		err = s.Store.InLedger(ctx, keys, step)
	}
	if err != nil {
		return nil, err
	}
	if len(ans.Stepped.Webhooks) > 0 {
		s.outbox.Wake()
	}
	if pricing != nil && pricing.operation != "" {
		c.booked = true
		switch pricing.operation {
		case "review":
			slog.Warn("settlement requires reconciliation", "request_id", c.requestID)
		case "commit":
			s.wakeWallet()
		}
	}
	return ans.Stepped.Headers, nil
}

// refusalInput turns admit's shown reason back into the refusal ledger_step reads. The shown form
// carries every field the refusal's text and webhook show (the rule names the owner, the route and
// plan, the per-minute limit); a balance's amount is not shown and is passed as admission read it.
func refusalInput(reason json.RawMessage, keyHash string, balance *core.Rat) (any, error) {
	var r struct {
		Code     string          `json:"code"`
		Rule     string          `json:"rule"`
		ResetsAt int64           `json:"resets_at"`
		Window   json.RawMessage `json:"window"`
	}
	if err := json.Unmarshal(reason, &r); err != nil {
		return nil, err
	}
	words := strings.Fields(r.Rule)
	word := func(i int) string {
		if i < len(words) {
			return words[i]
		}
		return ""
	}
	switch r.Code {
	case "unknown_key":
		return map[string]any{"unknown_key": keyHash}, nil
	case "unknown_user":
		return map[string]any{"unknown_user": strings.TrimPrefix(r.Rule, "unknown user ")}, nil
	case "frozen": // "<scope> <owner> is frozen"
		return map[string]any{"frozen": map[string]any{"scope": word(0),
			"owner": strings.TrimSuffix(strings.TrimPrefix(r.Rule, word(0)+" "), " is frozen")}}, nil
	case "route_not_in_plan": // "route <r> not in plan <p>"
		body := strings.TrimPrefix(r.Rule, "route ")
		i := strings.LastIndex(body, " not in plan ")
		if i < 0 {
			return nil, fmt.Errorf("refusal rule %q", r.Rule)
		}
		return map[string]any{"route_not_in_plan": map[string]any{"route": body[:i], "plan": body[i+len(" not in plan "):]}}, nil
	case "route_not_in_key": // "route <r> not allowed for this key"
		return map[string]any{"route_not_in_key": strings.TrimSuffix(strings.TrimPrefix(r.Rule, "route "), " not allowed for this key")}, nil
	case "rpm_reached", "tpm_reached": // "user requests|tokens per minute <n> reached"
		n, err := strconv.ParseInt(word(len(words)-2), 10, 64)
		if err != nil {
			return nil, fmt.Errorf("refusal rule %q", r.Rule)
		}
		return map[string]any{r.Code: map[string]any{"limit": n, "resets_at": r.ResetsAt}}, nil
	case "limit_reached":
		return map[string]any{"limit_reached": r.Window}, nil
	case "balance_exhausted": // "<scope> <owner> balance exhausted"
		bal := core.Rat{Num: "0", Den: "1"}
		if balance != nil {
			bal = *balance
		}
		return map[string]any{"balance_exhausted": map[string]any{"scope": word(0),
			"owner":   strings.TrimSuffix(strings.TrimPrefix(r.Rule, word(0)+" "), " balance exhausted"),
			"balance": bal}}, nil
	}
	return nil, fmt.Errorf("refusal code %q", r.Code)
}

// A refusal changes no ledger rows. When configured, its single event must be
// stored before any part of the admission reply reaches the client.
func (s *Server) refusalRows(c *call, reason json.RawMessage) ([]store.OutboxEvent, error) {
	if c.ns.file.Webhooks.URL == "" {
		return nil, nil
	}
	ref, err := refusalInput(reason, c.keyHash, c.balance)
	if err != nil {
		return nil, err
	}
	a, err := s.ledgerStep(c.ns, store.EmptySlice(), map[string]any{"refused": map[string]any{
		"request_id": c.requestID, "user": c.who.userID, "route": c.route, "refusal": ref}})
	if err != nil {
		return nil, err
	}
	hooks := a.Stepped.Webhooks
	var data struct {
		RequestID string `json:"request_id"`
	}
	if len(hooks) != 1 || hooks[0].Type != "request.refused" ||
		json.Unmarshal(hooks[0].Data, &data) != nil || data.RequestID != c.requestID {
		return nil, fmt.Errorf("expected one matching request.refused event")
	}
	return s.hookRows(c.ns, hooks), nil
}

// balanceOp applies a top-up or adjustment once per op id: the op row and the owner's balance are
// the slice. It answers whether it was applied and the balance after (as the core's state after
// holds it; an owner with no balance row has 0).
func (s *Server) balanceOp(ctx context.Context, ns *state, opID string, o store.Owner,
	amount core.Rat) (bool, core.Rat, error) {
	var ans *stepAnswer
	err := s.Store.InLedger(ctx, []string{store.OpKey(opID), store.BalanceKey(o)}, func(tx *store.Tx) error {
		sl := store.EmptySlice()
		if err := tx.LoadOp(sl, opID); err != nil {
			return err
		}
		if err := tx.LoadBalance(sl, o); err != nil {
			return err
		}
		var err error
		ans, err = s.ledgerStep(ns, sl, map[string]any{"balance_op": store.Op{OpID: opID, Owner: o, Amount: amount}})
		if err != nil {
			return err
		}
		if err := tx.Apply(ans.Stepped.Writes, false, s.Now().Unix()); err != nil {
			return err
		}
		return tx.AddOutbox(s.hookRows(ns, ans.Stepped.Webhooks))
	})
	if err != nil {
		return false, core.Rat{}, err
	}
	if len(ans.Stepped.Webhooks) > 0 {
		s.outbox.Wake()
	}
	applied := false
	for _, w := range ans.Stepped.Writes {
		if w.InsertOp != nil {
			applied = true
		}
	}
	bal := core.Rat{Num: "0", Den: "1"}
	for _, b := range ans.Stepped.Slice.Balances {
		if b.Owner == o {
			bal = b.Amount
			break
		}
	}
	return applied, bal, nil
}

// usageView asks the core for a user's windows, the tightest and the balance.
type usageViewed struct {
	User     string      `json:"user"`
	Windows  []windowUse `json:"windows"`
	Tightest *windowUse  `json:"tightest"`
	Balance  *core.Rat   `json:"balance"`
}

type usageAnswer struct {
	Viewed         *usageViewed    `json:"usage_viewed"`
	Unknown        json.RawMessage `json:"unknown_billing_user"`
	InvalidConfig  json.RawMessage `json:"invalid_config"`
	InvalidBilling json.RawMessage `json:"invalid_billing"`
}

// countersOf reads the counters of the user and its account whose window holds now (admission
// reads them without a lock: a request in flight is not reserved).
func (s *Server) countersOf(ctx context.Context, w *who, now int64) ([]store.Counter, error) {
	var out []store.Counter
	if w.userID == "" {
		return out, nil
	}
	owners := [][2]string{{"user", w.userID}}
	if w.accountID != "" {
		owners = append(owners, [2]string{"account", w.accountID})
	}
	for _, o := range owners {
		cs, err := s.Store.Counters(ctx, o[0], o[1], now)
		if err != nil {
			return nil, err
		}
		out = append(out, cs...)
	}
	return out, nil
}

func (s *Server) usageView(ns *state, ref map[string]any, counters []store.Counter,
	balance *core.Rat, now int64) (*usageAnswer, error) {
	if counters == nil {
		counters = []store.Counter{}
	}
	var a usageAnswer
	err := ns.h.RunJSON("usage_view_h", map[string]any{"user": ref, "counters": counters, "balance": balance, "now": now}, &a)
	return &a, err
}

// ---------------------------------------------------------------- headers

func unitName(raw json.RawMessage) string {
	var s string
	if json.Unmarshal(raw, &s) == nil {
		return s
	}
	var m map[string]any
	if json.Unmarshal(raw, &m) == nil {
		for k := range m {
			return k
		}
	}
	return string(raw)
}

func setTightest(h http.Header, t *windowUse) {
	if t == nil {
		return
	}
	h.Set("X-Provant-Limit-Remaining", t.Remaining.Exact())
	h.Set("X-Provant-Limit-Reset", strconv.FormatInt(t.Status.ResetsAt, 10))
	h.Set("X-Provant-Limit-Name", t.Status.Scope+":"+t.Status.Limit)
}

// setLedgerHeaders renders ledger_step's headers.
func setLedgerHeaders(h http.Header, lh *ledgerHeaders) {
	h.Set("X-Provant-Cost", lh.Cost.Exact())
	h.Set("X-Provant-Charge", lh.Charge.Exact())
	h.Set("X-Provant-Charge-Unit", unitName(lh.Unit))
	if len(lh.Estimated) > 0 {
		h.Set("X-Provant-Charge-Estimated", strings.Join(lh.Estimated, ","))
	}
	if !lh.Charged {
		h.Set("X-Provant-Charged", "false")
	}
	setTightest(h, lh.Tightest)
	if lh.Balance != nil {
		h.Set("X-Provant-Balance-Remaining", lh.Balance.Exact())
	}
	h.Set("X-Provant-Deployment", lh.Deployment)
	if lh.User != "" {
		h.Set("X-Provant-User", lh.User)
	}
}
