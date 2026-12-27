// Package gateway is provant's HTTP glue around the proved core: an OpenAI-compatible
// /v1/chat/completions that asks the core to admit, route, translate and charge each request, the
// admin API, webhooks and the configuration. It makes no routing or money decision of its own.
package gateway

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"log/slog"
	"net/http"
	"os"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	"github.com/SPLOX-HQ/provant/internal/cloudauth"
	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/identity"
	"github.com/SPLOX-HQ/provant/internal/metrics"
	"github.com/SPLOX-HQ/provant/internal/outbound"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// Classifier is a decision model the router may ask.
type Classifier struct {
	URL          string            `json:"url"`
	Key          string            `json:"key"`
	Model        string            `json:"model"`
	Instructions string            `json:"instructions"`
	Descriptions map[string]string `json:"descriptions"`
}

// WebhookConfig is where events go and how they are signed.
type WebhookConfig struct {
	URL           string          `json:"url"`
	Secret        string          `json:"secret"`
	SecretFile    string          `json:"secret_file"`
	UsageRecorded bool            `json:"usage_recorded"`
	BalanceLow    json.RawMessage `json:"balance_low"`
}

// File is provant's configuration file.
type File struct {
	Hooks              json.RawMessage       `json:"hooks,omitempty"`
	ExternalAuth       *identity.Config      `json:"external_auth,omitempty"`
	IdentityScope      []string              `json:"identity_scope,omitempty"`
	History            *HistoryConfig        `json:"history,omitempty"`
	App                string                `json:"app"`
	Listen             string                `json:"listen"`
	Secret             string                `json:"secret"`
	SecretFile         string                `json:"secret_file"`
	Secrets            map[string]string     `json:"secrets"`
	Classifiers        map[string]Classifier `json:"classifiers"`
	VirtualKeyRouteKey string                `json:"virtual_key_route_key"`
	DefaultUser        string                `json:"default_user"`
	Config             json.RawMessage       `json:"config"`
	Billing            json.RawMessage       `json:"billing"`
	Webhooks           WebhookConfig         `json:"webhooks"`
	// HealthTTLSeconds is how long a deployment's attempt outcomes are kept in the shared health
	// table (default 300).
	HealthTTLSeconds int64 `json:"health_ttl_seconds"`
	// HealthCacheMs is how long a replica keeps the health table it read (default 1000; 0: read
	// at every admission). PROVANT_HEALTH_CACHE_MS overrides it. Read at start.
	HealthCacheMs *int `json:"health_cache_ms"`
	// AWS and Vertex auth by provider (see providers.go).
	Cloud map[string]CloudAuth `json:"cloud"`
	// AdminTokens are the admin API's tokens, each with an id and scopes (security.go).
	AdminTokens []AdminTokenConfig `json:"admin_tokens"`
	// Limits are the gateway's own limits: body and header size, timeouts, streams, rates.
	Limits Limits `json:"limits"`
	// TLS serves HTTPS itself (cert and key files, PEM); without it, run behind a TLS proxy.
	TLS TLSConfig `json:"tls"`
}

// TLSConfig is the optional built-in TLS (see docs/SECURITY.md).
type TLSConfig struct {
	CertFile string `json:"cert_file"`
	KeyFile  string `json:"key_file"`
}

// state is one loaded, checked configuration.
type state struct {
	authority   *identity.Client
	pricing     *pricePlan
	wallet      *walletClient
	history     historyPolicy
	pinned      map[string]bool // deployments requiring the policy-aware core command
	file        *File
	cfg         map[string]any // the core config, parsed
	billing     map[string]any // the billing section of the file (plans, prices, static rows)
	stateSecret string
	hookSecret  string
	// h is the core's handle of the config and the whole billing section (the file's and every
	// database row), checked once by `load`; rev is the database's billing revision it was read at.
	h   *core.Handle
	rev int64
	// tokens are the admin tokens (hashes only), limits the gateway's own limits, both read again
	// at every reload.
	tokens []adminToken
	limits Limits
	routes map[string]bool
	// appKeys are the SHA-256 hashes of the config's app keys (the core config's "keys").
	keyNames map[string]string // each app key's name in the file (env:NAME, file:PATH, or the key)
	appKeys  [][32]byte
	// unknownPlans are the database's users on a plan the file lacks (user -> plan), left out of
	// the handle's billing section and refused with 403 plan_unknown (plans.go).
	unknownPlans map[string]string
	// edgeConfig is what the core is given for the public edge (edge.go): the hooks, and the texts
	// no client may read.
	edgeConfig map[string]any
}

// with is the same state with another handle (and its users on unknown plans).
func (ns *state) with(h *core.Handle, rev int64, unknown map[string]string) *state {
	n := *ns
	n.h, n.rev, n.unknownPlans = h, rev, unknown
	return &n
}

// Server is the gateway. It keeps no per-user state in memory: counters, balances, marks and
// deployment health are rows of the database, so several replicas can share one Postgres.
type Server struct {
	Core       *core.Core
	Store      *store.Store
	Now        func() time.Time
	AdminToken string
	ConfigPath string
	Client     *http.Client

	mu sync.RWMutex
	st *state
	// billMu orders loads and swaps: reloads, admin changes and refreshes after another replica's.
	billMu sync.Mutex
	outbox *Outbox
	auth   *cloudAuth
	guard  *guard
	// latency is this process's latest success per deployment (proxy.go).
	latency latencies
	health  healthCache
	// ledger is the group-commit writer of charges (Postgres; nil on SQLite): groupcommit.go.
	ledger *ledgerWriter
	// stop ends the health listener.
	stop             func()
	wake, walletDone chan struct{}
	// draining is set when the process stops (drain.go): /readyz answers 503.
	draining atomic.Bool
	// cutting is set when it closes the connections still open after that: their clients did not leave.
	cutting atomic.Bool
	// busy counts the requests in a handler (drain.go).
	busy busy

	tokenSources map[string]*cloudauth.TokenSource
	// started is when the server started (the `created` of /v1/models).
	started int64
	// exporters are the billing exporters (export.go), by name.
	expMu     sync.Mutex
	exporters map[string]*Exporter
	// refusedRev is a billing revision the core refused (-1: none), with its error: requests do
	// not load it again; the next revision or a reload does (plans.go).
	refusedMu  sync.Mutex
	refusedRev int64
	refusedErr string
}

func (ns *state) healthTTL() int64 {
	if ns.file.HealthTTLSeconds > 0 {
		return ns.file.HealthTTLSeconds
	}
	return 300
}

// New loads and checks the configuration and returns a server; a bad configuration is an error
// carrying the core's invalid_config / invalid_billing answer.
func New(configPath string, st *store.Store, adminToken string, now func() time.Time) (*Server, error) {
	if now == nil {
		now = time.Now
	}
	s := &Server{Store: st, Now: now, AdminToken: adminToken, ConfigPath: configPath,
		Client: outbound.Client(0), guard: newGuard(), refusedRev: -1}
	s.auth = newCloudAuth(s)
	s.started = now().Unix()
	if _, err := StreamContentCap(); err != nil {
		return nil, err
	}
	ns, err := s.load(configPath)
	if err != nil {
		metrics.HandleLoads.WithLabelValues("start", "refused").Inc()
		return nil, err
	}
	metrics.HandleLoads.WithLabelValues("start", "ok").Inc()
	metrics.BuildInfo.WithLabelValues(s.Core.Mode(), st.Dialect).Set(1)
	s.st = ns
	notePlans(nil, ns.unknownPlans)
	s.outbox = NewOutbox(st, func() (string, string) {
		cur := s.state()
		return cur.file.Webhooks.URL, cur.hookSecret
	})
	s.health.ttl = healthCacheTTL(ns.file.HealthCacheMs)
	ctx, stop := context.WithCancel(context.Background())
	s.stop = stop
	go s.housekeeping(ctx)
	if ns.wallet != nil {
		s.wake = make(chan struct{}, 1)
		s.walletDone = make(chan struct{})
		go s.walletLoop(ctx)
	}
	if st.Dialect == "postgres" {
		s.ledger = newLedgerWriter(st)
		s.health.shared = true
		if s.health.ttl > 0 {
			go st.ListenHealth(ctx, s.health.clear, func(up bool) {
				s.health.clear()
				s.health.listening.Store(up)
			})
		}
	}
	return s, nil
}

// Close stops the exporters, the ledger writer (after it committed what it holds) and the webhook
// outbox (after the deliveries in flight, bounded wait; undelivered events stay in the outbox).
func (s *Server) Close() {
	s.StopExporters()
	if s.stop != nil {
		s.stop()
	}
	if s.walletDone != nil {
		<-s.walletDone
		s.state().wallet.client.CloseIdleConnections()
	}
	if s.ledger != nil {
		s.ledger.close()
	}
	s.outbox.Close(10 * time.Second)
	s.billMu.Lock()
	defer s.billMu.Unlock()
	if ns := s.state(); ns != nil && ns.h != nil {
		ns.h.Retire()
	}
}

// Outbox is the webhook deliverer (tests read its counters).
func (s *Server) Outbox() *Outbox { return s.outbox }

func (s *Server) state() *state {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.st
}

// Reload loads the file again (one core `load`); a bad file keeps the old configuration and its
// handle and returns the error. The old handle is unloaded once no request holds it.
func (s *Server) Reload() error {
	s.billMu.Lock()
	defer s.billMu.Unlock()
	ns, err := s.load(s.ConfigPath)
	if err == nil {
		old := s.state()
		if (ns.wallet == nil) != (old.wallet == nil) || (ns.authority == nil) != (old.authority == nil) || ns.wallet != nil && ns.wallet.destination != old.wallet.destination {
			ns.h.Retire()
			err = errors.New("identity mode, settlement policy or destination change requires draining and restarting the server")
		}
	}
	if err != nil {
		metrics.Reloads.WithLabelValues("refused").Inc()
		metrics.HandleLoads.WithLabelValues("reload", "refused").Inc()
		return err
	}
	metrics.Reloads.WithLabelValues("ok").Inc()
	metrics.HandleLoads.WithLabelValues("reload", "ok").Inc()
	s.setRefused(-1, nil)
	s.swap(ns)
	return nil
}

// swap puts ns in place and retires the handle it replaces: requests that hold it finish on it,
// and the last one unloads it.
func (s *Server) swap(ns *state) {
	s.mu.Lock()
	old := s.st
	s.st = ns
	s.mu.Unlock()
	var was map[string]string
	if old != nil {
		was = old.unknownPlans
	}
	notePlans(was, ns.unknownPlans)
	if old != nil && old.h != nil && old.h != ns.h {
		old.h.Retire()
	}
}

// setRefused remembers a billing revision the core refused (-1: none).
func (s *Server) setRefused(rev int64, err error) {
	s.refusedMu.Lock()
	defer s.refusedMu.Unlock()
	s.refusedRev, s.refusedErr = rev, ""
	if err != nil {
		s.refusedErr = err.Error()
	}
	v := 0.0
	if rev >= 0 {
		v = 1
	}
	metrics.BillingRevRefused.Set(v)
}

// refused is whether rev is the billing revision the core refused.
func (s *Server) refused(rev int64) bool {
	s.refusedMu.Lock()
	defer s.refusedMu.Unlock()
	return rev == s.refusedRev
}

// acquire is the state a request runs on, its handle held until release: the current one, loaded
// again first when another replica (or this one) changed the database's billing rows since
// (unless the core refused that revision already: it is not loaded again per request).
func (s *Server) acquire(ctx context.Context) (*state, error) {
	for i := 0; ; i++ {
		ns := s.state()
		if !ns.h.Acquire() {
			continue // unloaded just now: a newer state is in place
		}
		if i == 0 {
			rev, err := s.Store.BillingRev(ctx)
			if err != nil {
				ns.h.Release()
				return nil, err
			}
			if rev != ns.rev && !s.refused(rev) {
				ns.h.Release()
				s.refresh(ctx)
				continue
			}
		}
		return ns, nil
	}
}

func (ns *state) release() { ns.h.Release() }

// refresh loads the billing section again from the database's rows when its revision moved.
func (s *Server) refresh(ctx context.Context) {
	s.billMu.Lock()
	defer s.billMu.Unlock()
	ns := s.state()
	rev, err := s.Store.BillingRev(ctx)
	if err != nil || rev == ns.rev || s.refused(rev) {
		return
	}
	h, rev, unknown, err := s.loadHandle(ctx, ns, nil)
	if err != nil {
		s.refuseRev(rev, err)
		return
	}
	metrics.HandleLoads.WithLabelValues("refresh", "ok").Inc()
	s.setRefused(-1, nil)
	s.swap(ns.with(h, rev, unknown))
}

// refuseRev records a billing revision the core refused: logged once, not loaded again until the
// revision moves or the file is reloaded; the previous handle is kept.
func (s *Server) refuseRev(rev int64, err error) {
	metrics.HandleLoads.WithLabelValues("refresh", "refused").Inc()
	s.setRefused(rev, err)
	slog.Error("billing revision refused, the previous configuration stays in use until the revision moves again or a reload", "rev", rev, "err", err)
}

// loadHandle checks the config and the whole billing section (with ov applied) once, through the
// core's `load`: the handle, the billing revision read before the rows, and the users left out
// for a plan the file lacks.
func (s *Server) loadHandle(ctx context.Context, ns *state, ov *override) (*core.Handle, int64, map[string]string, error) {
	rev, err := s.Store.BillingRev(ctx)
	if err != nil {
		return nil, 0, nil, err
	}
	all, unknown, err := s.billingAll(ctx, ns, ov)
	if err != nil {
		return nil, 0, nil, err
	}
	h, err := s.Core.Load(ns.file.Config, all, ns.edgeConfig)
	if err != nil {
		if le, ok := err.(*core.LoadError); ok {
			return nil, rev, nil, ns.refusal(le)
		}
		return nil, rev, nil, &ConfigError{Kind: "core", Msg: err.Error()}
	}
	return h, rev, unknown, nil
}

// errNotFound is a change whose row does not exist.
var errNotFound = errors.New("not found")

// changeBilling makes one admin change of the database's billing rows: the billing section with
// the change (ov) is loaded first (one `load`; a refused section is the error, nothing is
// written), then write stores it, the revision moves, and the new handle replaces the old one.
func (s *Server) changeBilling(ctx context.Context, ov *override, write func() error) error {
	s.billMu.Lock()
	defer s.billMu.Unlock()
	ns := s.state()
	h, rev, unknown, err := s.loadHandle(ctx, ns, ov)
	if err != nil {
		metrics.HandleLoads.WithLabelValues("admin", "refused").Inc()
		return err
	}
	metrics.HandleLoads.WithLabelValues("admin", "ok").Inc()
	if err := write(); err != nil {
		h.Retire()
		return err
	}
	newRev, err := s.Store.BumpBillingRev(ctx)
	if err != nil {
		h.Retire()
		return err
	}
	if newRev == rev+1 {
		s.swap(ns.with(h, newRev, unknown))
		return nil
	}
	// Another replica changed rows in between: this handle may miss them.
	h.Retire()
	h2, rev2, unknown2, err := s.loadHandle(ctx, ns, nil)
	if err != nil {
		s.refuseRev(rev2, err)
		return nil
	}
	s.swap(ns.with(h2, rev2, unknown2))
	return nil
}

// ConfigError is a configuration refused: by the core, with its path and problem, or before it.
type ConfigError struct {
	Kind          string // invalid_config | invalid_billing | file | core
	Path, Problem string // of the core's refusal
	Msg           string // of any other
}

func (e *ConfigError) Error() string {
	if e.Problem != "" {
		return e.Kind + ": " + e.Path + ": " + e.Problem
	}
	return e.Kind + ": " + e.Msg
}

// refusal is the core's refusal of a section as an operator reads it: the problem in words, and an
// app key by its name in the file, never by its value.
func (ns *state) refusal(le *core.LoadError) *ConfigError {
	if le.Kind == "usage_error" {
		var why string
		json.Unmarshal(le.Answer, &why)
		return &ConfigError{Kind: "invalid_config", Msg: why}
	}
	var a struct{ Path, Problem string }
	json.Unmarshal(le.Answer, &a)
	for key, name := range ns.keyNames {
		a.Path = strings.ReplaceAll(a.Path, key, keyLabel(name))
		a.Problem = strings.ReplaceAll(a.Problem, key, keyLabel(name))
	}
	return &ConfigError{Kind: le.Kind, Path: a.Path, Problem: problemWords(a.Problem)}
}

func readSecretFile(path string) (string, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	return strings.TrimSpace(string(b)), nil
}

func (s *Server) load(path string) (*state, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return nil, &ConfigError{Kind: "file", Msg: err.Error()}
	}
	var f File
	if err := json.Unmarshal(b, &f); err != nil {
		return nil, &ConfigError{Kind: "file", Msg: "not JSON: " + err.Error()}
	}
	wrong, unknown := checkSections(f.Config, f.Billing)
	for _, p := range append(unknownFields(b), unknown...) {
		slog.Warn("config file: unknown field", "path", p, "file", path)
	}
	if s.Core == nil {
		// PROVANT_CORE: lib (default) or exec; the binary of exec: PROVANT_CORE_BIN, else "app".
		c, err := core.FromEnv(f.App)
		if err != nil {
			return nil, &ConfigError{Kind: "core", Msg: err.Error()}
		}
		s.Core = c
	}
	ns := &state{file: &f}
	if err := json.Unmarshal(f.Config, &ns.cfg); err != nil || ns.cfg == nil {
		return nil, &ConfigError{Kind: "file", Msg: "config must be an object"}
	}
	if len(f.Billing) == 0 {
		return nil, &ConfigError{Kind: "file", Msg: "billing section missing"}
	}
	if err := json.Unmarshal(f.Billing, &ns.billing); err != nil || ns.billing == nil {
		return nil, &ConfigError{Kind: "file", Msg: "billing must be an object"}
	}
	if len(wrong) > 0 {
		return nil, &ConfigError{Kind: "file", Msg: strings.Join(wrong, "; ")}
	}
	for _, raw := range arr(ns.cfg["deployments"]) {
		d := obj(raw)
		if _, present := d["provider_policy"]; present {
			if ns.pinned == nil {
				ns.pinned = make(map[string]bool)
			}
			ns.pinned[str(d["provider"])+"/"+str(d["name"])] = true
		}
	}
	if len(ns.pinned) != 0 && (!replayJSON(b) || len(unknown) != 0) {
		return nil, &ConfigError{Kind: "file", Msg: "ambiguous or unknown field in configuration with provider_policy"}
	}
	if err := ns.checkNativeKeys(); err != nil {
		return nil, &ConfigError{Kind: "file", Msg: err.Error()}
	}
	ns.stateSecret = f.Secret
	if f.SecretFile != "" {
		if ns.stateSecret, err = readSecretFile(f.SecretFile); err != nil {
			return nil, &ConfigError{Kind: "file", Msg: "secret_file: " + err.Error()}
		}
	}
	if v := os.Getenv("PROVANT_STATE_SECRET"); v != "" {
		ns.stateSecret = v
	}
	if ns.stateSecret == "" {
		return nil, &ConfigError{Kind: "file", Msg: "a state secret is required (secret, secret_file or PROVANT_STATE_SECRET)"}
	}
	ns.hookSecret = f.Webhooks.Secret
	if f.Webhooks.SecretFile != "" {
		if ns.hookSecret, err = readSecretFile(f.Webhooks.SecretFile); err != nil {
			return nil, &ConfigError{Kind: "file", Msg: "webhooks.secret_file: " + err.Error()}
		}
	}
	if v := os.Getenv("PROVANT_WEBHOOK_SECRET"); v != "" {
		ns.hookSecret = v
	}
	if f.Webhooks.URL != "" && ns.hookSecret == "" {
		return nil, &ConfigError{Kind: "file", Msg: "webhooks.url needs a secret"}
	}
	// App keys named by reference ("env:NAME", "file:PATH"), and published example keys refused
	// (appkeys.go).
	if ns.keyNames, err = resolveAppKeys(&f, ns.cfg); err != nil {
		return nil, &ConfigError{Kind: "file", Msg: err.Error()}
	}
	if err := checkExampleKeys(&f, ns.cfg, path); err != nil {
		return nil, &ConfigError{Kind: "file", Msg: err.Error()}
	}
	if f.VirtualKeyRouteKey == "" {
		return nil, &ConfigError{Kind: "file", Msg: "virtual_key_route_key is required (the config key virtual keys route with)"}
	}
	if len(f.Webhooks.BalanceLow) > 0 {
		if r, ok := core.ParseAmount(f.Webhooks.BalanceLow); !ok || strings.HasPrefix(string(r.Num), "-") {
			return nil, &ConfigError{Kind: "file", Msg: "webhooks.balance_low must be a non-negative number or {num, den}"}
		}
	}
	ns.limits = f.Limits.withDefaults()
	if ns.tokens, err = loadTokens(&f, s.AdminToken); err != nil {
		return nil, &ConfigError{Kind: "file", Msg: err.Error()}
	}
	if ks, ok := ns.cfg["keys"].(map[string]any); ok {
		for k := range ks {
			ns.appKeys = append(ns.appKeys, sha256.Sum256([]byte(k)))
		}
	}
	ns.routes = map[string]bool{}
	if rs, ok := ns.cfg["routes"].(map[string]any); ok {
		for k := range rs {
			ns.routes[k] = true
		}
	}
	if err := ns.loadHistory(); err != nil {
		return nil, &ConfigError{Kind: "file", Msg: err.Error()}
	}
	if (f.TLS.CertFile == "") != (f.TLS.KeyFile == "") {
		return nil, &ConfigError{Kind: "file", Msg: "tls needs both cert_file and key_file"}
	}
	if err := ns.loadPrices(b, s.Core); err != nil {
		return nil, &ConfigError{Kind: "invalid_billing", Msg: err.Error()}
	}
	if err := checkHooks(&f, b); err != nil {
		return nil, &ConfigError{Kind: "file", Msg: err.Error()}
	}
	ns.edgeConfig = s.edgeSection(ns)
	h, rev, left, err := s.loadHandle(context.Background(), ns, nil)
	if err != nil {
		return nil, err
	}
	return ns.with(h, rev, left), nil
}

// ---------------------------------------------------------------- the billing section

func copyMap(m any) map[string]any {
	out := map[string]any{}
	if mm, ok := m.(map[string]any); ok {
		for k, v := range mm {
			out[k] = v
		}
	}
	return out
}

func (ns *state) baseBilling() map[string]any {
	b := copyMap(ns.billing)
	delete(b, "price_books")
	delete(b, "pricing_version")
	delete(b, "settlement")
	b["users"] = copyMap(ns.billing["users"])
	b["accounts"] = copyMap(ns.billing["accounts"])
	b["keys"] = copyMap(ns.billing["keys"])
	return b
}

func docMap(raw json.RawMessage) map[string]any {
	var m map[string]any
	json.Unmarshal(raw, &m)
	if m == nil {
		m = map[string]any{}
	}
	return m
}

// KeyHash is the name a virtual key has in the billing section: its secret is never stored.
func KeyHash(secret string) string {
	h := sha256.Sum256([]byte(secret))
	return "sha256:" + hex.EncodeToString(h[:])
}

func keyDoc(k store.Key) map[string]any {
	d := map[string]any{"user": k.User}
	if k.Routes != nil {
		d["routes"] = k.Routes
	}
	return d
}

// override replaces one row of the billing rows (kind users/accounts/keys) for a check. A key
// change names the key's new state instead (key; its id replaces the stored key of that id).
type override struct {
	kind, id string
	doc      map[string]any // nil: delete
	key      *store.Key
}

// billingAll is the whole billing section: the file's plans, prices and rows, plus every row of
// the database (a database row replaces a file row of the same id). Revoked keys are left out;
// a key with limits of its own adds its limit user (keys.go). A database user on a plan the file
// lacks is left out with its keys, and named in the answer (user -> plan): this replica refuses
// it with 403 plan_unknown (plans.go). The row an admin change writes (ov) is never left out: the
// core refuses a change to a plan this replica lacks.
func (s *Server) billingAll(ctx context.Context, ns *state, ov *override) (map[string]any, map[string]string, error) {
	b := ns.baseBilling()
	dbUsers := []string{}
	for _, kind := range []string{"users", "accounts"} {
		docs, err := s.Store.ListDocs(ctx, kind)
		if err != nil {
			return nil, nil, err
		}
		m := b[kind].(map[string]any)
		for _, d := range docs {
			m[d.ID] = docMap(d.Doc)
			if kind == "users" {
				dbUsers = append(dbUsers, d.ID)
			}
		}
	}
	keys, err := s.Store.ListKeys(ctx, "")
	if err != nil {
		return nil, nil, err
	}
	if ov != nil && ov.key != nil {
		kept := keys[:0]
		for _, k := range keys {
			if k.ID != ov.key.ID {
				kept = append(kept, k)
			}
		}
		keys = append(kept, *ov.key)
	} else if ov != nil {
		m := b[ov.kind].(map[string]any)
		if ov.doc == nil {
			delete(m, ov.id)
		} else {
			m[ov.id] = ov.doc
		}
	}
	users, plans := b["users"].(map[string]any), copyMap(b["plans"])
	var unknown map[string]string
	for _, id := range dbUsers {
		if ov != nil && ov.key == nil && ov.kind == "users" && ov.id == id {
			continue
		}
		u, _ := users[id].(map[string]any)
		if p, _ := u["plan"].(string); p != "" && plans[p] == nil {
			if unknown == nil {
				unknown = map[string]string{}
			}
			unknown[id] = p
			delete(users, id)
		}
	}
	km := b["keys"].(map[string]any)
	for h, kd := range km { // the file's keys of a user left out
		if d, ok := kd.(map[string]any); ok {
			if u, _ := d["user"].(string); unknown[u] != "" {
				delete(km, h)
			}
		}
	}
	kept := keys[:0:0]
	for _, k := range keys {
		if unknown[k.User] != "" {
			continue
		}
		kept = append(kept, k)
		if k.RevokedAt == nil {
			km[k.Hash] = keyDoc(k)
		}
	}
	addKeyLimitUsers(b, kept)
	if ns.wallet != nil && (len(users) != 0 || len(obj(b["accounts"])) != 0 || len(km) != 0 || len(dbUsers) != 0 || len(keys) != 0) {
		return nil, nil, errors.New("external settlement requires a dedicated store without local accounts, users or virtual keys")
	}
	return b, unknown, nil
}

// who is a request's user as the database and the file know it.
type who struct {
	ref       map[string]any // {"id": s} | {"key": s}
	userID    string         // "" when a key is unknown
	user      map[string]any // the user's row (nil: not configured)
	accountID string
	account   map[string]any
}

// userRow finds a user's row: the database first, then the file.
func (s *Server) userRow(ctx context.Context, ns *state, id string) (map[string]any, error) {
	d, err := s.Store.GetDoc(ctx, "users", id)
	if err != nil {
		return nil, err
	}
	if d != nil {
		return docMap(d.Doc), nil
	}
	if u, ok := copyMap(ns.billing["users"])[id].(map[string]any); ok {
		return u, nil
	}
	return nil, nil
}

func (s *Server) accountRow(ctx context.Context, ns *state, id string) (map[string]any, error) {
	d, err := s.Store.GetDoc(ctx, "accounts", id)
	if err != nil {
		return nil, err
	}
	if d != nil {
		return docMap(d.Doc), nil
	}
	if a, ok := copyMap(ns.billing["accounts"])[id].(map[string]any); ok {
		return a, nil
	}
	return nil, nil
}

// resolve finds the user of a request.
func (s *Server) resolve(ctx context.Context, ns *state, keyHash string, key *store.Key, userID string) (*who, *store.Key, error) {
	w := &who{}
	if keyHash != "" {
		w.ref = map[string]any{"key": keyHash}
		if key != nil {
			w.userID = key.User
		} else if fk, ok := copyMap(ns.billing["keys"])[keyHash].(map[string]any); ok {
			w.userID, _ = fk["user"].(string)
		}
	} else {
		w.ref = map[string]any{"id": userID}
		w.userID = userID
	}
	if w.userID == "" {
		return w, key, nil
	}
	u, err := s.userRow(ctx, ns, w.userID)
	if err != nil {
		return nil, nil, err
	}
	w.user = u
	if u != nil {
		if a, ok := u["account"].(string); ok && a != "" {
			w.accountID = a
			if w.account, err = s.accountRow(ctx, ns, a); err != nil {
				return nil, nil, err
			}
		}
	}
	return w, key, nil
}

// balanceOwner is the balance a user's requests are paid from: its account's when it has one
// (as the core's charge record names it).
func (w *who) balanceOwner() *store.Owner {
	if w.accountID != "" {
		return &store.Owner{Scope: "account", ID: w.accountID}
	}
	if w.userID != "" {
		return &store.Owner{Scope: "user", ID: w.userID}
	}
	return nil
}

// routeMux is a ServeMux that keeps the patterns it serves ("METHOD /path"): openapi.yaml is
// checked against them in both directions.
type routeMux struct {
	*http.ServeMux
	patterns []string
}

func (m *routeMux) handle(pattern string, h http.HandlerFunc) {
	m.HandleFunc(pattern, h)
	m.patterns = append(m.patterns, pattern)
}

// mux is every route of the gateway. Any other method and path answers a JSON 404 unknown_path in
// the error shape.
func (s *Server) mux() *routeMux {
	mux := &routeMux{ServeMux: http.NewServeMux()}
	mux.handle("POST /v1/chat/completions", s.shaped(s.chat))
	mux.handle("POST /v1/responses", s.shaped(s.responses))
	mux.handle("POST /v1/embeddings", s.shaped(s.embeddings))
	mux.handle("GET /v1/models", s.shaped(s.models))
	mux.handle("GET /v1/models/{id}", s.shaped(s.model))
	mux.HandleFunc("/", s.shaped(s.notFound))
	mux.handle("GET /healthz", func(w http.ResponseWriter, r *http.Request) { w.Write([]byte("ok\n")) })
	mux.handle("GET /readyz", s.readyz)
	mux.handle("GET /metrics", s.metricsAuthed)
	s.adminRoutes(mux)
	return mux
}

// Handler is every route of the gateway.
func (s *Server) Handler() http.Handler {
	return s.track(s.limitBody(s.mux()))
}

// Routes is every route the gateway serves, as "METHOD /path" patterns.
func (s *Server) Routes() []string {
	return s.mux().patterns
}

func writeJSON(w http.ResponseWriter, status int, v any) {
	w.Header().Set("content-type", "application/json")
	w.WriteHeader(status)
	json.NewEncoder(w).Encode(v)
}

// jsonErr answers an error made by provant (errshape.go): typ is its class (provant's own names, or
// the core's), and its code too.
func jsonErr(w http.ResponseWriter, status int, typ, msg string) {
	code := typ
	if typ == "gateway" {
		code = ""
	}
	writeJSON(w, status, errBody(typ, code, msg, "", nil))
}

// internalErr answers a failure inside the gateway (the core, a marshal, the configuration): 500
// with a generic message, the error itself only in the log, with the request id.
func (s *Server) internalErr(w http.ResponseWriter, requestID, what string, err error) {
	slog.Error(what, "request_id", requestID, "err", err)
	writeJSON(w, 500, errBody("gateway", "internal_error", "The gateway could not answer this request.", "", nil))
}

// secret reads a provider key by its reference (a file path in the config's "secrets").
func (s *Server) secret(ns *state, ref string) string {
	path, ok := ns.file.Secrets[ref]
	if !ok {
		slog.Warn("secret has no file configured", "secret_ref", ref)
		return ""
	}
	v, err := readSecretFile(path)
	if err != nil {
		slog.Warn("secret file unreadable", "secret_ref", ref, "err", errors.Unwrap(err))
	}
	return v
}

// Listen is the configured listen address (default :8096).
func (s *Server) Listen() string {
	if l := s.state().file.Listen; l != "" {
		return l
	}
	return ":8096"
}

// TLSFiles are the config's tls cert and key files ("" when it has none).
func (s *Server) TLSFiles() (string, string) {
	t := s.state().file.TLS
	return t.CertFile, t.KeyFile
}
