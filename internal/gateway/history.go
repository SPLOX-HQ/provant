package gateway

import (
	"bytes"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"math"
	"net/http"
	"strings"

	"github.com/SPLOX-HQ/provant/internal/store"
)

// HistoryConfig is the config file's optional "history" section: saved conversations. Only the
// listed routes save them.
type HistoryConfig struct {
	Routes     []string `json:"routes"`
	KeyFile    string   `json:"key_file"`
	TTL        int64    `json:"ttl_seconds"`
	ChatReplay string   `json:"chat_replay,omitempty"` // off (empty), private, or reasoning
}

type historyPolicy struct {
	routes map[string]bool
	cipher *store.TurnCipher
	macKey []byte
}

func (ns *state) loadHistory() error {
	f := ns.file.History
	if f == nil {
		return nil
	}
	if len(f.Routes) == 0 || f.TTL <= 0 || f.TTL > math.MaxInt64/2 {
		return errors.New("history requires routes and a positive ttl_seconds")
	}
	switch f.ChatReplay {
	case "", replayPrivate, replayReasoning:
	default:
		return errors.New("history.chat_replay must be private or reasoning, or omitted")
	}
	routes := map[string]bool{}
	for _, r := range f.Routes {
		if r == "" || routes[r] || !ns.routes[r] {
			return errors.New("history.routes contains an unknown or duplicate route")
		}
		routes[r] = true
	}
	text, err := readSecretFile(f.KeyFile)
	key, bad := base64.StdEncoding.Strict().DecodeString(text)
	if err != nil || bad != nil || len(key) != 32 || base64.StdEncoding.EncodeToString(key) != text || text == ns.stateSecret || string(key) == ns.stateSecret {
		return errors.New("history.key_file requires a dedicated base64 encoded 32-byte key")
	}
	cipher, err := store.NewTurnCipher(key)
	if err != nil {
		return err
	}
	mac := hmac.New(sha256.New, key)
	mac.Write([]byte("provant/history/identity/v1"))
	ns.history = historyPolicy{routes, cipher, mac.Sum(nil)}
	return nil
}

func (h historyPolicy) digest(domain string, fields ...any) string {
	m := hmac.New(sha256.New, h.macKey)
	m.Write([]byte(domain))
	if json.NewEncoder(m).Encode(fields) != nil {
		return ""
	}
	return hex.EncodeToString(m.Sum(nil))
}

type object = map[string]any

func obj(v any) object { m, _ := v.(object); return m }

func arr(v any) []any { a, _ := v.([]any); return a }

func str(v any) string { s, _ := v.(string); return s }

func readObject(data string) object {
	var m object
	d := json.NewDecoder(strings.NewReader(data))
	d.UseNumber()
	if d.Decode(&m) != nil {
		return nil
	}
	return m
}

// segment is one saved turn: the input its request added and the answer as the core gave it, never
// a form translated for a provider.
type segment struct {
	Input      json.RawMessage `json:"input"`
	Answer     object          `json:"answer"`
	Conditions json.RawMessage `json:"conditions"`
	Source     string          `json:"source"`
	// In full-transcript replay, Answer is exactly the public message (one
	// reasoning alias); keep the core's ordered JSON separately, still encrypted.
	Block json.RawMessage `json:"block,omitempty"`
}

// historyCall is a request of a kept conversation. The core decides (core/Impl/Edge/Keep.lean) which
// requests are accepted, what is sent of the stored turns, and which targets may answer.
type historyCall struct {
	// replay is the full-transcript protocol (private or reasoning), not the delta protocol (empty).
	// It has its own store namespace; a replay ID must never work as a delta parent.
	replay, caller string
	row            store.Turn
	delta          segment
	thread         json.RawMessage // what the core reads of the stored turns to accept a target
	account        string
	bound          json.RawMessage // the target's deployment, as this conversation has it
}

// historyInput has the core accept the request and name the turn it goes on from. raw is its body.
func (s *Server) historyInput(w http.ResponseWriter, r *http.Request, c *call, raw []byte) bool {
	h := c.ns.history
	replays, users := r.Header.Values(replayHeader), r.Header.Values("X-User-Id")
	in := map[string]any{"kind": c.kind, "parents": r.Header.Values("X-Provant-Parent"), "replays": replays}
	if h.routes[c.route] {
		in["kept"], in["request"], in["replay"] = true, c.req, c.ns.file.History.ChatReplay
		in["credentials"], in["users"] = len(r.Header.Values("Authorization")), len(users)
		in["clear"] = len(replays) != 0 && replayJSON(raw)
	} else {
		in["request"] = object{"previous_response_id": c.req["previous_response_id"]}
	}
	var a struct {
		Taken *struct {
			Kept                 bool
			Head, Parent, Replay string
		}
	}
	if err := c.ns.h.RunJSON("keep_h", in, &a); err != nil {
		s.internalErr(w, c.requestID, "reading the conversation failed", err)
		return false
	}
	if a.Taken == nil {
		historyError(w)
		return false
	}
	if !a.Taken.Kept {
		return true
	}
	delete(c.req, "previous_response_id")
	delete(c.req, "store")
	c.history = &historyCall{replay: a.Taken.Replay}
	if c.history.replay != "" {
		// Bind the client identifiers *before* virtual-key substitution as well as
		// the authenticated user and the actual wire identity at restore time.
		c.history.caller = h.digest("chat-caller/v1", users, c.req["user"], c.req["safety_identifier"])
	}
	if a.Taken.Head != "" {
		var b [24]byte
		rand.Read(b[:])
		c.history.row = store.Turn{ID: a.Taken.Head + hex.EncodeToString(b[:]), Parent: a.Taken.Parent, ExpiresAt: c.now + c.ns.file.History.TTL}
	}
	return true
}

func historyError(w http.ResponseWriter) {
	jsonErr(w, 400, "invalid_request", "invalid input or unavailable conversation")
}

// restore has the core write the messages of a kept conversation: the stored turns, then the client's.
func (s *Server) restore(w http.ResponseWriter, r *http.Request, c *call) bool {
	h := c.history
	ns := c.ns
	if h == nil {
		return true
	}
	if c.readErr != nil {
		historyError(w)
		return false
	}
	if h.row.ID == "" {
		return true
	}
	if h.replay != "" {
		if c.who.userID == "" {
			historyError(w)
			return false
		}
		h.row.Scope = ns.history.digest("chat-replay/v1", c.routeKey, c.historyScope(), c.who.userID,
			c.who.accountID, c.route, c.kind, h.replay, h.caller, c.req["user"], c.req["safety_identifier"])
		if h.row.Parent != "" {
			w.Header().Set(replayStatus, "miss")
		}
	} else {
		h.row.Scope = ns.history.digest("owner", c.routeKey, c.historyScope(), c.who.userID, c.route, c.kind)
	}
	h.row.RequestID = c.requestID
	turns := []json.RawMessage{}
	if h.row.Parent != "" {
		allowed, ok := s.routeAccess(w, ns, c.who, c.routeKey, c.route, c.now)
		if !ok {
			return false
		}
		if !allowed {
			historyError(w)
			return false
		}
		rows, err := s.Store.LoadTurns(r.Context(), ns.history.cipher, h.row.Scope, h.row.Parent, c.now)
		if err != nil {
			historyError(w)
			return false
		}
		for _, row := range rows {
			turns = append(turns, row.Data)
			h.row.ExpiresAt = min(h.row.ExpiresAt, row.ExpiresAt)
		}
	}
	var a struct {
		Status                    string
		Messages                  []json.RawMessage
		Input, Conditions, Thread json.RawMessage
	}
	if err := ns.h.RunJSON("resume_h", map[string]any{"kind": c.kind, "replay": h.replay, "parent": h.row.Parent,
		"turns": turns, "request": c.req, "instructions": c.raw["instructions"]}, &a); err != nil {
		s.internalErr(w, c.requestID, "continuing the conversation failed", err)
		return false
	}
	if h.replay != "" {
		w.Header().Set(replayStatus, a.Status)
	}
	if a.Messages == nil {
		historyError(w)
		return false
	}
	// Not decoded: a map would lose the order and the repeats of the arguments in a stored block.
	c.req["messages"] = a.Messages
	h.delta.Input, h.delta.Conditions, h.thread = a.Input, a.Conditions, a.Thread
	return true
}

// identify names the account t is called with and the source of its answers. It fixes the credential
// the request is sent with, so that a rotation between translation and sending cannot deliver a
// request translated for one account to another.
func (c *call) identify(t *target) (account, source string, ok bool) {
	ns := c.ns
	provider := obj(obj(ns.cfg["providers"])[t.Provider])
	if t.Key == "" || provider["key"] != t.Key {
		return "", "", false
	}
	key, err := readFileBytes(ns.file.Secrets[t.Key])
	if err != nil || len(bytes.TrimSpace(key)) == 0 {
		return "", "", false
	}
	for _, d := range arr(ns.cfg["deployments"]) {
		dep := obj(d)
		if dep["provider"] != t.Provider || t.Provider+"/"+str(dep["name"]) != t.Deployment {
			continue
		}
		if dep["model"] != t.Model {
			return "", "", false
		}
		t.credential = key
		// The operator's scope can narrow, never replace, authenticated identity.
		// The wire model name and issuer are checked separately by the core.
		account = ns.history.digest("account/v1", t.Provider, provider, ns.file.Cloud[t.Provider], key, dep["account_scope"], t.Model)
		return account, ns.history.digest("tool-source/v1", account, t.Deployment, dep["issuer"]), true
	}
	return "", "", false
}

// bindTarget has the core bind the deployment of t to this conversation, which may not go on there.
func (s *Server) bindTarget(w http.ResponseWriter, c *call, t *target) bool {
	h := c.history
	if h == nil || h.row.ID == "" {
		return true
	}
	account, source, ok := c.identify(t)
	if !ok {
		historyError(w)
		return false
	}
	var a struct{ Bound json.RawMessage }
	if err := c.ns.h.RunJSON("bind_h", map[string]any{"deployment": t.Deployment, "account": account, "source": source,
		"thread": h.thread}, &a); err != nil {
		s.internalErr(w, c.requestID, "binding the conversation failed", err)
		return false
	}
	if a.Bound == nil {
		historyError(w)
		return false
	}
	h.account, h.bound = account, a.Bound
	// A failed attempt's closing state must not follow a fallback.
	h.delta.Block, h.delta.Answer, h.row.Data = nil, nil, nil
	h.delta.Source = source
	return true
}

// keep names the conversation to the core, which gives the client's answer and what is stored of it.
func (h *historyCall) keep() map[string]any {
	return map[string]any{"id": h.row.ID, "account": h.account, "replay": h.replay != "", "aloud": h.replay == replayReasoning}
}

// save takes what the core gave to store of the answer.
func (h *historyCall) save(t *savedTurn) {
	if t != nil {
		h.delta.Answer, h.delta.Block = t.Answer, t.Block
		h.row.Data, _ = json.Marshal(h.delta)
	}
}

func (c *call) completedTurn() *store.Turn {
	if c.history != nil && c.history.row.Data != nil && (c.streamEnd == "" || c.streamEnd == "clean") {
		return &c.history.row
	}
	return nil
}
