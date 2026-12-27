package gateway

import (
	"cmp"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"sort"
	"strings"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// A book quotes a public route, not a deployment. Provider cost stays separate.
// Named rates are integral millionths of a book unit per token. All five are
// mandatory; an explicit zero and an absent price have different meanings.
var bucketNames = [...]string{"input", "cache_read", "cache_write", "output", "reasoning"}

type bookSpec struct {
	Unit           string                       `json:"unit"`
	Round          string                       `json:"round"`
	MergeReasoning bool                         `json:"merge_reasoning,omitempty"`
	Routes         map[string]map[string]*int64 `json:"routes"`
}

type priceConfig struct {
	Version    string              `json:"pricing_version"`
	Books      map[string]bookSpec `json:"price_books"`
	Settlement *walletConfig       `json:"settlement"`
}

type bookRate struct {
	Rates [5]int64 `json:"rates"`
	Round string   `json:"round"`
}

type routeBooks struct {
	names, units []string
	books        []bookRate
}

type pricePlan struct {
	version string
	routes  map[string]*routeBooks
}

type bookAmount struct {
	Unit  string `json:"unit"`
	Value int64  `json:"value"`
}
type amounts map[string]bookAmount

// The file is decoded again from raw JSON, never from a map of float64.
func (ns *state) loadPrices(raw []byte, engine *core.Core) error {
	var p priceConfig
	if err := json.Unmarshal(ns.file.Billing, &p); err != nil {
		return errors.New("invalid billing.price_books or settlement")
	}
	_, books := ns.billing["price_books"]
	_, settlement := ns.billing["settlement"]
	_, version := ns.billing["pricing_version"]
	var fields map[string]json.RawMessage
	if err := json.Unmarshal(raw, &fields); err != nil {
		return errors.New("invalid configuration")
	}
	if _, declared := fields["external_auth"]; ns.file.ExternalAuth == nil && (declared || len(ns.file.IdentityScope) > 0) {
		return errors.New("external_auth must be an object")
	}
	if !books && !settlement && !version && ns.file.ExternalAuth == nil {
		return nil
	}
	if !replayJSON(raw) {
		return errors.New("ambiguous configuration JSON")
	}
	if len(unknownFields(raw)) != 0 {
		return errors.New("unknown field in priced or externally authorized configuration")
	}
	if _, unknown := checkSections(ns.file.Config, ns.file.Billing); len(unknown) > 0 {
		return errors.New("unknown config or billing option with external_auth or price_books")
	}
	if ns.file.ExternalAuth != nil {
		if err := ns.loadIdentity(engine); err != nil {
			return err
		}
	}
	if !books && !settlement && !version {
		return nil
	}
	if ok, err := fits(engine, "label", p.Version); err != nil || !ok || len(p.Books) == 0 || len(p.Books) > 128 {
		return cmp.Or(err, errors.New("pricing_version and 1 to 128 price_books required"))
	}
	if settlement && p.Settlement == nil {
		return errors.New("settlement must be an object")
	}
	// Bind the revision to its contents as well: reusing a revision name cannot
	// silently change its meaning. No secret, URL or internal model is included.
	encoded, err := json.Marshal(p.Books)
	if err != nil {
		return err
	}
	plan := &pricePlan{version: p.Version + ":" + strings.TrimPrefix(KeyHash(string(encoded)), "sha256:"), routes: map[string]*routeBooks{}}
	names := make([]string, 0, len(p.Books))
	for name, b := range p.Books {
		if ok, err := fits(engine, "label", name, b.Unit); err != nil || !ok || (b.Round != "total" && b.Round != "bucket") || len(b.Routes) != len(ns.routes) {
			return cmp.Or(err, errors.New("price_books: invalid name, unit, rounding or route set"))
		}
		names = append(names, name)
	}
	sort.Strings(names)
	for route := range ns.routes {
		r := new(routeBooks)
		for _, name := range names {
			b := p.Books[name]
			rates := b.Routes[route]
			if len(rates) != len(bucketNames) {
				return fmt.Errorf("price_books.%s: need all five rates for %s", name, route)
			}
			spec := bookRate{Round: b.Round}
			for i, key := range bucketNames {
				v := rates[key]
				if v == nil || *v < 0 {
					return fmt.Errorf("price_books.%s: invalid rate %s for %s", name, key, route)
				}
				spec.Rates[i] = *v
			}
			if b.MergeReasoning {
				if spec.Rates[3] != spec.Rates[4] {
					return errors.New("merge_reasoning requires identical output and reasoning rates")
				}
				if b.Round == "bucket" {
					spec.Round = "output_bucket"
				}
			}
			r.names = append(r.names, name)
			r.units = append(r.units, b.Unit)
			r.books = append(r.books, spec)
		}
		plan.routes[route] = r
	}
	ns.pricing = plan
	if p.Settlement != nil {
		if ns.authority == nil {
			return errors.New("external settlement requires external_auth")
		}
		if err := ns.loadWallet(*p.Settlement); err != nil {
			return err
		}
	}
	// Verify the exact ABI at load, not after a provider has already answered.
	// Reject quotes which cannot be represented in the wallet's integer unit.
	var ceiling [5]int64
	for _, m := range obj(ns.cfg["models"]) {
		b, err := bounds(engine, m, object{})
		if err != nil || b.Verdict != "hold" {
			return cmp.Or(err, errors.New("price_books require bounded context and max_output"))
		}
		for i, n := range b.Tokens {
			ceiling[i] = max(ceiling[i], n)
		}
	}
	for _, r := range plan.routes {
		if _, err := r.quote(engine, ceiling); err != nil {
			return fmt.Errorf("price_books: %w", err)
		}
	}
	return nil
}

func (r *routeBooks) quote(engine *core.Core, u [5]int64) (amounts, error) {
	if r == nil {
		return nil, errors.New("no price for route")
	}
	if slices.Min(u[:]) < 0 {
		return nil, errors.New("invalid metered usage")
	}
	a := amounts{}
	var result struct {
		Amounts []*int64 `json:"amounts"`
	}
	if err := engine.RunJSON("price_books", object{"usage": u, "books": r.books}, &result); err != nil || len(result.Amounts) != len(r.names) {
		return nil, errors.New("invalid or overflowing price_books result")
	}
	for i, n := range r.names {
		v := result.Amounts[i]
		if v == nil || *v < 0 {
			return nil, errors.New("invalid book amount")
		}
		a[n] = bookAmount{Unit: r.units[i], Value: *v}
	}
	return a, nil
}

// Immutable at commit; the actual delivery acknowledgement lives separately.
type pricingRecord struct {
	Policy     string            `json:"policy,omitempty"`
	Version    string            `json:"pricing_version"`
	Amounts    amounts           `json:"amounts"`
	Account    string            `json:"account,omitempty"`
	Attributes map[string]string `json:"attributes,omitempty"`
	Book       string            `json:"book,omitempty"`
	Reserved   *bookAmount       `json:"reserved,omitempty"`
	Review     string            `json:"review,omitempty"`
	Cancelled  string            `json:"cancelled,omitempty"`
}

type priceWrite struct {
	snapshot, payload json.RawMessage
	operation         string
}

func (s *Server) price(c *call, rec *store.Record) (*priceWrite, error) {
	if c.ns.pricing == nil {
		return nil, nil
	}
	if rec.Route != c.route || rec.RequestID != c.requestID || rec.User != c.who.userID {
		return nil, errors.New("price identity mismatch")
	}
	plan := c.ns.pricing
	values, err := plan.routes[c.route].quote(s.Core, bucketCounts(rec.Metered.Tokens))
	if err != nil {
		return nil, err
	}
	p := pricingRecord{Version: plan.version, Amounts: values}
	if c.principal != nil {
		p.Account, p.Attributes = c.principal.Account, c.principal.Attributes
	}
	w := new(priceWrite)
	if client := c.ns.wallet; client != nil {
		h := c.intent
		if h == nil || h.ID != rec.RequestID || h.User != rec.User || h.Account != p.Account || h.Model != rec.Route || h.Version != p.Version || rec.Balance != nil || len(rec.Windows) > 0 {
			return nil, errors.New("missing or conflicting settlement intent")
		}
		answer := object{"stream_end": c.streamEnd, "projection_rejected": c.projectionRejected,
			"estimated": len(rec.EstimatedParts) > 0, "tokens": bucketCounts(rec.Metered.Tokens)}
		if client.postpaid {
			if h.Book != "" || h.Amounts != nil {
				return nil, errors.New("unexpected postpaid reservation")
			}
			p.Policy = "postpaid"
			// Validate actual usage against the deployment contract, never
			// against an estimate of the request or the caller's balance.
			if b, err := bounds(s.Core, obj(c.ns.cfg["models"])[rec.Model], object{}); err == nil && b.Verdict == "hold" {
				answer["ceiling"] = b.Tokens
			}
		} else {
			reserved, ok := h.Amounts[h.Book]
			paid, priced := values[h.Book]
			if !ok || !priced || reserved.Unit != paid.Unit {
				return nil, errors.New("reservation book mismatch")
			}
			p.Book, p.Reserved = h.Book, &reserved
			answer["ceiling"], answer["hold"] = c.bound, object{"held": reserved.Value, "amount": paid.Value}
		}
		var why string
		if w.operation, why = s.settle(c, answer); w.operation == "cancel" {
			p.Cancelled = why
		} else {
			p.Review = why
		}
		final := *h
		final.Amounts = values
		final.Tokens = &rec.Metered.Tokens
		w.payload, err = json.Marshal(final)
		if err != nil {
			return nil, err
		}
	}
	w.snapshot, err = json.Marshal(p)
	return w, err
}

func bucketCounts(t store.Tokens) [5]int64 {
	return [5]int64{t.Input, t.CacheRead, t.CacheWrite, t.Output, t.Reasoning}
}
