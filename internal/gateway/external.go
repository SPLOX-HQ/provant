package gateway

import (
	"cmp"
	"context"
	"encoding/json"
	"errors"
	"net/http"

	"github.com/SPLOX-HQ/provant/internal/core"
	"github.com/SPLOX-HQ/provant/internal/identity"
)

func (ns *state) loadIdentity(engine *core.Core) error {
	if !ns.appKey(ns.file.VirtualKeyRouteKey) {
		return errors.New("external_auth requires a configured internal route key")
	}
	var err error
	ns.authority, err = identity.New(*ns.file.ExternalAuth, engine)
	if err != nil {
		return err
	}
	if ok, err := fits(engine, "label", ns.file.IdentityScope...); err != nil || !ok {
		return cmp.Or(err, errors.New("invalid identity_scope"))
	}
	seen := map[string]bool{}
	for _, key := range ns.file.IdentityScope {
		if seen[key] {
			return errors.New("invalid identity_scope")
		}
		seen[key] = true
	}
	return nil
}

// principal is who the authority says the caller is, as the core reads its answer.
type principal struct {
	User, Account string
	Attributes    map[string]string
}

// Financial identity is never read out of a request label. The original
// credential leaves this process only on the dedicated authorization request.
func (s *Server) authorize(ctx context.Context, w http.ResponseWriter, c *call, r *http.Request, raw []byte, auth *clientAuth) bool {
	if c.ns.authority == nil {
		return true
	}
	if !s.arrives(w, c, r, raw) {
		return false
	}
	status, answer := c.ns.authority.Authorize(ctx, auth.bearer, c.requestID, c.route, c.kind)
	var a struct {
		principal
		Labels  [][2]string
		Scope   []string
		Refused *coreReply
	}
	if err := s.Core.RunJSON("principal", object{"model": c.route, "status": status, "answer": answer,
		"issuer": c.ns.file.ExternalAuth.Issuer, "scope": c.ns.file.IdentityScope}, &a); err != nil {
		s.internalErr(w, c.requestID, "reading the authorization failed", err)
		return false
	}
	if a.Refused != nil {
		writeReply(w, a.Refused)
		return false
	}
	c.principal, c.labels = &a.principal, a.Labels
	// The history and idempotency scope survives a token rotation and is never
	// derived from an unverified caller label. Operators can narrow it further.
	data, _ := json.Marshal(a.Scope)
	c.scope = "external:" + KeyHash(string(data))
	return true
}

func (c *call) historyScope() string {
	if c.principal != nil {
		return c.scope
	}
	return c.keyHash
}
