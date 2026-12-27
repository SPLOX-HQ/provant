package mock

import (
	"encoding/json"
	"io"
	"net/http"
	"net/url"
	"strconv"
	"sync"
	"time"
)

// Billing is a fake of the two billing APIs the exporters call, for tests only: Stripe Billing
// Meters (POST /v1/billing/meter_events, form-encoded, deduplicated by identifier) and Metronome
// (POST /v1/ingest, a JSON array, deduplicated by transaction_id). It checks the bearer key, can
// fail the next calls with a status, and keeps what it accepted.
type Billing struct {
	Key string // the bearer key it accepts
	// Latency is how long each call takes before it is answered (a provider's round trip).
	Latency time.Duration

	flyMu          sync.Mutex
	flying, mostIn int64
	failID         map[string]int // identifier -> status to answer (-1: drop the connection)

	mu         sync.Mutex
	failNext   int
	failStatus int
	stripe     map[string]url.Values          // identifier -> the event
	metronome  map[string]map[string]any      // transaction_id -> the event
	batches    []int                          // events per ingest call
	calls      map[string]int                 // by API
	dups       int                            // events sent again (deduplicated)
	conflicts  int                            // Stripe events sent again with another value
	order      []string                       // identifiers / transaction ids in first-seen order
	byCustomer map[string]map[string][]string // api -> customer -> ids
}

// Fail makes the next n calls answer status (429 answers with Retry-After: 0).
func (b *Billing) Fail(n, status int) {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.failNext, b.failStatus = n, status
}

func (b *Billing) init() {
	if b.stripe == nil {
		b.stripe, b.metronome = map[string]url.Values{}, map[string]map[string]any{}
		b.calls, b.byCustomer = map[string]int{}, map[string]map[string][]string{"stripe": {}, "metronome": {}}
	}
}

// FailID makes every Stripe call for identifier id answer status (-1: the connection is dropped
// without an answer) until FailID(id, 0).
func (b *Billing) FailID(id string, status int) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.failID == nil {
		b.failID = map[string]int{}
	}
	if status == 0 {
		delete(b.failID, id)
		return
	}
	b.failID[id] = status
}

// MaxInFlight is the most calls the mock was answering at once.
func (b *Billing) MaxInFlight() int64 {
	b.flyMu.Lock()
	defer b.flyMu.Unlock()
	return b.mostIn
}

// fly counts a call in (+1) or out (-1).
func (b *Billing) fly(d int64) {
	b.flyMu.Lock()
	defer b.flyMu.Unlock()
	b.flying += d
	b.mostIn = max(b.mostIn, b.flying)
}

func (b *Billing) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	b.fly(1)
	defer b.fly(-1)
	if b.Latency > 0 {
		time.Sleep(b.Latency)
	}
	b.mu.Lock()
	defer b.mu.Unlock()
	b.init()
	if r.Header.Get("Authorization") != "Bearer "+b.Key {
		w.WriteHeader(401)
		io.WriteString(w, `{"error":{"message":"invalid api key"}}`)
		return
	}
	if b.failNext > 0 {
		b.failNext--
		if b.failStatus == 429 {
			w.Header().Set("Retry-After", "0")
		}
		w.WriteHeader(b.failStatus)
		io.WriteString(w, `{"error":{"message":"mock failure"}}`)
		return
	}
	switch r.URL.Path {
	case "/v1/billing/meter_events":
		b.calls["stripe"]++
		r.ParseForm()
		id := r.PostForm.Get("identifier")
		if st := b.failID[id]; st == -1 {
			if hj, ok := w.(http.Hijacker); ok {
				if c, _, err := hj.Hijack(); err == nil {
					c.Close()
					return
				}
			}
		} else if st != 0 {
			if st == 429 {
				w.Header().Set("Retry-After", "0")
			}
			w.WriteHeader(st)
			io.WriteString(w, `{"error":{"message":"mock failure for this identifier"}}`)
			return
		}
		v := r.PostForm.Get("payload[value]")
		if _, err := strconv.ParseInt(v, 10, 64); err != nil || id == "" || r.PostForm.Get("event_name") == "" {
			w.WriteHeader(400)
			io.WriteString(w, `{"error":{"message":"value must be a whole number"}}`)
			return
		}
		if prev, seen := b.stripe[id]; seen {
			b.dups++
			if prev.Get("payload[value]") != v {
				b.conflicts++
			}
		} else {
			b.stripe[id] = r.PostForm
			b.order = append(b.order, id)
			c := r.PostForm.Get("payload[stripe_customer_id]")
			b.byCustomer["stripe"][c] = append(b.byCustomer["stripe"][c], id)
		}
		writeJSON(w, map[string]any{"object": "billing.meter_event", "identifier": id})
	case "/v1/ingest":
		b.calls["metronome"]++
		var evs []map[string]any
		if json.NewDecoder(r.Body).Decode(&evs) != nil || len(evs) == 0 || len(evs) > 100 {
			w.WriteHeader(400)
			return
		}
		b.batches = append(b.batches, len(evs))
		for _, e := range evs {
			id, _ := e["transaction_id"].(string)
			if _, seen := b.metronome[id]; seen {
				b.dups++
				continue
			}
			b.metronome[id] = e
			b.order = append(b.order, id)
			c, _ := e["customer_id"].(string)
			b.byCustomer["metronome"][c] = append(b.byCustomer["metronome"][c], id)
		}
		w.WriteHeader(200)
	default:
		w.WriteHeader(404)
	}
}

// Conflicts counts Stripe events sent again under an identifier with a value other than the first
// (Stripe keeps the first: such a resend would lose or invent units).
func (b *Billing) Conflicts() int {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.conflicts
}

// Stripe is the accepted meter events by identifier.
func (b *Billing) Stripe() map[string]url.Values {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.init()
	out := map[string]url.Values{}
	for k, v := range b.stripe {
		out[k] = v
	}
	return out
}

// Metronome is the accepted ingest events by transaction_id.
func (b *Billing) Metronome() map[string]map[string]any {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.init()
	out := map[string]map[string]any{}
	for k, v := range b.metronome {
		out[k] = v
	}
	return out
}

// Ids are the event ids an API accepted for a customer, in arrival order.
func (b *Billing) Ids(api, customer string) []string {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.init()
	return append([]string{}, b.byCustomer[api][customer]...)
}

// Stats are the calls per API, the deduplicated resends and the Metronome batch sizes.
func (b *Billing) Stats() (calls map[string]int, dups int, batches []int) {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.init()
	calls = map[string]int{}
	for k, v := range b.calls {
		calls[k] = v
	}
	return calls, b.dups, append([]int{}, b.batches...)
}
