package gateway

import (
	"context"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"errors"
	"net/http"
	"strings"
	"time"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/store"
)

// Virtual keys (sk-u-…) belong to an end user. Besides its routes a key may have a name (unique
// among the user's live keys), an expiry, and limits of its own: window limits, rpm and tpm, of
// the same kinds, units and windows as a user's.
//
// A key's limits are the core's: they are the limits of a "limit user" `key:<id>` the gateway
// adds to the billing section it hands the core (plan: a copy of the key's user's plan without
// that plan's limits, not prepaid). A request through such a key is admitted by the core's admit
// for the user and again for the limit user; its charge is charged by the core for both, and
// both charges are ledger_step'ed in one transaction (the limit user's record in key_ledger, its
// counters beside the user's). Go adds and compares nothing.

const keyUserPrefix = "key:"

func keyLimitUser(id string) string { return keyUserPrefix + id }

// keyRefusal is why a stored key may not be used at now ("" when it may): the one check for a
// revoked and an expired key, made where a request's key is resolved (chatOn, /v1/models).
func keyRefusal(k *store.Key, now int64) (code, msg string) {
	switch {
	case k == nil:
		return "", ""
	case k.RevokedAt != nil:
		return "key_revoked", "this API key was revoked"
	case k.ExpiresAt != nil && now >= *k.ExpiresAt:
		return "key_expired", "this API key expired at " + time.Unix(*k.ExpiresAt, 0).UTC().Format(time.RFC3339)
	}
	return "", ""
}

func writeKeyRefusal(w http.ResponseWriter, code, msg string) {
	writeJSON(w, 401, map[string]any{"error": map[string]any{"message": msg, "type": "authentication_error",
		"code": code, "param": nil, "provant": map[string]any{"origin": "gateway"}}})
}

// addKeyLimitUsers adds the limit user of every live key with limits of its own, and the plans
// they are on, to a billing section.
func addKeyLimitUsers(b map[string]any, keys []store.Key) {
	users := b["users"].(map[string]any)
	plans := copyMap(b["plans"])
	added := false
	for _, k := range keys {
		if k.RevokedAt != nil || !k.HasLimits() {
			continue
		}
		plan, _ := b["default_plan"].(string)
		if u, ok := users[k.User].(map[string]any); ok {
			if p, ok := u["plan"].(string); ok && p != "" {
				plan = p
			}
		}
		base, ok := plans[plan].(map[string]any)
		if !ok {
			continue // the key's user has no plan: the core refuses its requests anyway
		}
		lp := keyUserPrefix + plan
		if _, done := plans[lp]; !done {
			cp := copyMap(base)
			delete(cp, "limits")
			delete(cp, "rpm")
			delete(cp, "tpm")
			cp["prepaid"] = false
			plans[lp] = cp
		}
		u := map[string]any{"plan": lp}
		if len(k.Limits) > 0 && string(k.Limits) != "null" {
			var ls any
			json.Unmarshal(k.Limits, &ls)
			u["limits"] = ls
		}
		if k.RPM != nil {
			u["rpm"] = *k.RPM
		}
		if k.TPM != nil {
			u["tpm"] = *k.TPM
		}
		users[keyLimitUser(k.ID)] = u
		added = true
	}
	if added {
		b["plans"] = plans
	}
}

// keyAdmit is the core's admit for the limit user of the request's key: nil when the key has no
// limits of its own or admit admitted; else the core's refusal, already written to w (a store
// failure is written too: 503 store_unavailable).
func (s *Server) keyAdmit(ctx context.Context, w http.ResponseWriter, c *call, q map[string]any) (refused bool, err error) {
	if c.key == nil || !c.key.HasLimits() {
		return false, nil
	}
	ku := &who{ref: map[string]any{"id": keyLimitUser(c.key.ID)}, userID: keyLimitUser(c.key.ID)}
	cs, err := s.countersOf(ctx, ku, c.now)
	if err != nil {
		s.dbErr(w, err)
		return true, nil
	}
	counters := []map[string]any{}
	for _, x := range cs {
		counters = append(counters, map[string]any{"scope": x.Window.Scope, "limit": x.Window.Limit,
			"start": x.Window.Start, "spent": x.Spent})
	}
	requests, tokens, err := s.Store.RecentKey(ctx, c.key.ID, c.now-60)
	if err != nil {
		s.dbErr(w, err)
		return true, nil
	}
	var a admitAnswer
	if err := c.ns.h.RunJSON(c.admitCmd(), map[string]any{"route_query": q, "user": ku.ref,
		"counters": counters, "balance": nil, "requests": requests, "tokens": tokens}, &a); err != nil {
		return false, err
	}
	if a.Refused == nil {
		return false, nil
	}
	s.replyRefusal(w, c, a.Refused, true)
	return true, nil
}

// keyCharge is the core's charge of a request for its key's limit user (nil: the key has no
// limits of its own).
func (s *Server) keyCharge(c *call, in map[string]any) (json.RawMessage, error) {
	if c.key == nil || !c.key.HasLimits() {
		return nil, nil
	}
	kin := map[string]any{}
	for k, v := range in {
		kin[k] = v
	}
	kin["user"] = map[string]any{"id": keyLimitUser(c.key.ID)}
	out, err := c.ns.h.Run("charge_h", kin)
	if err != nil {
		return nil, err
	}
	var a struct {
		Charged     json.RawMessage `json:"charged"`
		ChargeError json.RawMessage `json:"charge_error"`
	}
	json.Unmarshal([]byte(out), &a)
	if a.Charged == nil {
		return nil, errors.New("key charge_error " + string(a.ChargeError))
	}
	return a.Charged, nil
}

// ---------------------------------------------------------------- admin operations

// keyView is a key as the admin API shows it: never its secret nor its hash.
func keyView(k *store.Key) map[string]any {
	m := map[string]any{"id": k.ID, "user": k.User, "name": k.Name, "prefix": k.Prefix, "created_at": k.CreatedAt,
		"expires_at": nil, "limits": nil, "rpm": k.RPM, "tpm": k.TPM, "last_used_at": k.LastUsedAt,
		"revoked_at": k.RevokedAt, "routes": k.Routes}
	if k.ExpiresAt != nil {
		m["expires_at"] = time.Unix(*k.ExpiresAt, 0).UTC().Format(time.RFC3339)
	}
	if len(k.Limits) > 0 {
		m["limits"] = k.Limits
	}
	status := "active"
	if code, _ := keyRefusal(k, time.Now().Unix()); code != "" {
		status = strings.TrimPrefix(code, "key_")
	}
	m["status"] = status
	return m
}

var errKeyRevoked = adminError("key is revoked")

// applyKeyFields sets the fields a create or update body names: name, expires_at, limits, rpm,
// tpm, routes (null clears a field).
func applyKeyFields(engine *core.Core, k *store.Key, body map[string]any) error {
	if v, ok := body["name"]; ok {
		switch x := v.(type) {
		case nil:
			k.Name = nil
		case string:
			x = strings.TrimSpace(x)
			if ok, err := fits(engine, "key_name", x); err != nil {
				return err
			} else if !ok {
				return adminError("name must be 1 to 100 characters of UTF-8 without control characters")
			}
			k.Name = &x
		default:
			return adminError("name must be a string or null")
		}
	}
	if v, ok := body["expires_at"]; ok {
		switch x := v.(type) {
		case nil:
			k.ExpiresAt = nil
		case string:
			t, err := time.Parse(time.RFC3339, x)
			if err != nil {
				return adminError("expires_at must be an RFC 3339 time")
			}
			u := t.Unix()
			k.ExpiresAt = &u
		default:
			return adminError("expires_at must be an RFC 3339 string or null")
		}
	}
	if v, ok := body["limits"]; ok {
		switch x := v.(type) {
		case nil:
			k.Limits = nil
		case []any:
			b, _ := json.Marshal(x)
			k.Limits = b
		default:
			return adminError("limits must be an array of limits (as a user's) or null")
		}
	}
	for _, f := range []struct {
		name string
		dst  **int64
	}{{"rpm", &k.RPM}, {"tpm", &k.TPM}} {
		v, ok := body[f.name]
		if !ok {
			continue
		}
		if v == nil {
			*f.dst = nil
			continue
		}
		n, ok := v.(json.Number)
		i, err := n.Int64()
		if !ok || err != nil || i < 0 {
			return adminError(f.name + " must be a non-negative integer or null")
		}
		*f.dst = &i
	}
	if v, ok := body["routes"]; ok {
		switch x := v.(type) {
		case nil:
			k.Routes = nil
		case []any:
			k.Routes = []string{}
			for _, r := range x {
				rs, ok := r.(string)
				if !ok {
					return adminError("routes must be strings")
				}
				k.Routes = append(k.Routes, rs)
			}
		default:
			return adminError("routes must be an array or null")
		}
	}
	return nil
}

func newSecret() (secret, hash, prefix string) {
	var sb [24]byte
	rand.Read(sb[:])
	secret = "sk-u-" + hex.EncodeToString(sb[:])
	return secret, KeyHash(secret), secret[:9]
}

func writeKeyErr(w http.ResponseWriter, err error, notFound string) {
	var ae adminError
	switch {
	case errors.Is(err, store.ErrDuplicateName):
		writeJSON(w, 409, map[string]any{"error": map[string]any{"type": "conflict", "code": "key_name_taken",
			"message": "this user already has a live key of that name"}})
	case errors.As(err, &ae):
		writeJSON(w, 400, map[string]any{"error": map[string]any{"type": "invalid_request", "code": "invalid_key_field",
			"message": err.Error()}})
	default:
		writeChangeErr(w, err, notFound)
	}
}

func (s *Server) createKey(w http.ResponseWriter, r *http.Request) {
	ctx := r.Context()
	body, err := readBody(r)
	if err != nil {
		jsonErr(w, 400, "invalid_request", err.Error())
		return
	}
	user, _ := body["user"].(string)
	if user == "" || strings.HasPrefix(user, keyUserPrefix) {
		jsonErr(w, 400, "invalid_request", "user is required (and may not start with \"key:\")")
		return
	}
	secret, hash, prefix := newSecret()
	var ib [6]byte
	rand.Read(ib[:])
	k := store.Key{ID: "key_" + hex.EncodeToString(ib[:]), Hash: hash, User: user, Prefix: prefix, CreatedAt: s.Now().Unix()}
	if err := applyKeyFields(s.Core, &k, body); err != nil {
		writeKeyErr(w, err, "")
		return
	}
	if err := s.changeBilling(ctx, &override{kind: "keys", key: &k}, func() error {
		return s.Store.PutKey(ctx, k)
	}); err != nil {
		writeKeyErr(w, err, "")
		return
	}
	v := keyView(&k)
	v["key"] = secret
	v["note"] = "the key is shown only once"
	writeJSON(w, 201, v)
}

func (s *Server) listKeys(w http.ResponseWriter, r *http.Request) {
	ks, err := s.Store.ListKeys(r.Context(), r.URL.Query().Get("user"))
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	data := []any{}
	for i := range ks {
		data = append(data, keyView(&ks[i]))
	}
	writeJSON(w, 200, map[string]any{"data": data})
}

func (s *Server) getKey(w http.ResponseWriter, r *http.Request) {
	k, err := s.Store.KeyByID(r.Context(), r.PathValue("id"))
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return
	}
	if k == nil {
		jsonErr(w, 404, "not_found", "key not found")
		return
	}
	writeJSON(w, 200, keyView(k))
}

// changeKey reads a key, lets change modify it, has the core check the billing section with it
// and stores it.
func (s *Server) changeKey(w http.ResponseWriter, r *http.Request, change func(*store.Key) error) (*store.Key, bool) {
	ctx := r.Context()
	k, err := s.Store.KeyByID(ctx, r.PathValue("id"))
	if err != nil {
		s.internalErr(w, "", "admin request failed", err)
		return nil, false
	}
	if k == nil {
		jsonErr(w, 404, "not_found", "key not found")
		return nil, false
	}
	if err := change(k); err != nil {
		if errors.Is(err, errKeyRevoked) {
			jsonErr(w, 409, "key_revoked", "the key is revoked")
			return nil, false
		}
		writeKeyErr(w, err, "key not found")
		return nil, false
	}
	if err := s.changeBilling(ctx, &override{kind: "keys", key: k}, func() error {
		ok, err := s.Store.UpdateKey(ctx, *k)
		if err == nil && !ok {
			err = errNotFound
		}
		return err
	}); err != nil {
		writeKeyErr(w, err, "key not found")
		return nil, false
	}
	return k, true
}

func (s *Server) updateKey(w http.ResponseWriter, r *http.Request) {
	body, err := readBody(r)
	if err != nil {
		jsonErr(w, 400, "invalid_request", err.Error())
		return
	}
	if k, ok := s.changeKey(w, r, func(k *store.Key) error {
		if k.RevokedAt != nil {
			return errKeyRevoked
		}
		return applyKeyFields(s.Core, k, body)
	}); ok {
		writeJSON(w, 200, keyView(k))
	}
}

// deleteKey revokes a key: it fails with 401 key_revoked from the next request on; the row stays
// (its name, usage and audit stay readable) and its name is free again.
func (s *Server) deleteKey(w http.ResponseWriter, r *http.Request) {
	if k, ok := s.changeKey(w, r, func(k *store.Key) error {
		if k.RevokedAt == nil {
			now := s.Now().Unix()
			k.RevokedAt = &now
		}
		return nil
	}); ok {
		writeJSON(w, 200, map[string]any{"deleted": k.ID, "revoked": true, "key": keyView(k)})
	}
}

// rotateKey gives a key a new secret: same id, user, name, expiry, limits and routes; the old
// secret fails from the next request on.
func (s *Server) rotateKey(w http.ResponseWriter, r *http.Request) {
	var secret string
	if k, ok := s.changeKey(w, r, func(k *store.Key) error {
		if k.RevokedAt != nil {
			return errKeyRevoked
		}
		secret, k.Hash, k.Prefix = newSecret()
		return nil
	}); ok {
		v := keyView(k)
		v["key"] = secret
		v["note"] = "the new key is shown only once; the previous one no longer works"
		writeJSON(w, 200, v)
	}
}
