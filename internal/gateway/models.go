package gateway

import (
	"encoding/json"
	"net/http"
	"sort"
	"strconv"
	"strings"
)

// models answers GET /v1/models: the routes the caller may use, in the OpenAI list format. A route
// is listed unless the core's router fails it with 401/403/404 (the app key's routes, an unknown
// route) or the core's admit for the caller refuses it for an allow-list (the virtual key's
// routes, the plan's routes: route_not_in_key, route_not_in_plan). Limits and balances do not
// hide a route.
func (s *Server) models(w http.ResponseWriter, r *http.Request) {
	if data, ok := s.allowedModels(w, r); ok {
		writeJSON(w, 200, map[string]any{"object": "list", "data": data})
	}
}

// model answers GET /v1/models/{id}: the model object of a route the caller's allow-list permits
// (the same filter as the list's), else 404 model_not_found.
func (s *Server) model(w http.ResponseWriter, r *http.Request) {
	data, ok := s.allowedModels(w, r)
	if !ok {
		return
	}
	id := r.PathValue("id")
	for _, m := range data {
		if m["id"] == id {
			writeJSON(w, 200, m)
			return
		}
	}
	writeJSON(w, 404, errBody("not_found", "model_not_found", "The model "+strconv.Quote(cleanPath(id))+" does not exist or you do not have access to it.", "model", nil))
}

// allowedModels is the model objects of the routes the caller may use: those the router (the app
// key's routes) and admit (the virtual key's and the plan's routes) do not refuse. false when it
// answered the client instead (authentication, a boundary check, the store).
func (s *Server) allowedModels(w http.ResponseWriter, r *http.Request) ([]map[string]any, bool) {
	ctx := r.Context()
	ns, err := s.acquire(ctx)
	if err != nil {
		s.dbErr(w, err)
		return nil, false
	}
	defer ns.release()
	auth, _ := s.authClient(ctx, w, ns, r)
	if auth == nil {
		return nil, false
	}
	if ns.authority != nil {
		jsonErr(w, 404, "unknown_path", "Model discovery is handled by the identity service.")
		return nil, false
	}
	// The boundary checks of every client endpoint (validate.go), before the user is resolved.
	bad, err := s.checkFields(r, nil, nil)
	if err != nil {
		s.internalErr(w, "", "request fields not checked", err)
		return nil, false
	}
	if bad != nil {
		bad.write(w)
		return nil, false
	}
	routeKey, userID := auth.bearer, ""
	if auth.keyHash != "" {
		routeKey = ns.file.VirtualKeyRouteKey
	} else if userID = r.Header.Get("X-User-Id"); userID == "" {
		userID = ns.file.DefaultUser
	}
	who, _, err := s.resolve(ctx, ns, auth.keyHash, auth.key, userID)
	if err != nil {
		s.dbErr(w, err)
		return nil, false
	}
	if plan, ok := ns.unknownPlans[who.userID]; ok {
		planUnknown(w, 403, who.userID, plan)
		return nil, false
	}
	var names []string
	if rs, ok := ns.cfg["routes"].(map[string]any); ok {
		for k := range rs {
			names = append(names, k)
		}
	}
	sort.Strings(names)
	now := s.Now().Unix()
	data := []map[string]any{}
	for _, n := range names {
		allowed, ok := s.routeAccess(w, ns, who, routeKey, n, now)
		if !ok {
			return nil, false
		}
		if !allowed {
			continue
		}
		data = append(data, map[string]any{"id": n, "object": "model", "created": s.started, "owned_by": "provant"})
	}
	return data, true
}

// routeAccess checks the caller's allow-lists before any private content is loaded.
func (s *Server) routeAccess(w http.ResponseWriter, ns *state, who *who, routeKey, n string, now int64) (bool, bool) {
	q := map[string]any{"secret": ns.stateSecret, "key": routeKey, "attempts": []any{}, "health": []any{},
		"now": now, "random": 0, "request": map[string]any{"model": n, "max_tokens": 1,
			"messages": []any{map[string]any{"role": "user", "content": "models"}}}}
	// The router first: the app key's routes, an unknown route (fail 401/403/404).
	rt, err := ns.h.Run("route_h", q)
	if err != nil {
		s.internalErr(w, "", "models: routing failed", err)
		return false, false
	}
	if strings.HasPrefix(rt, "fail 401") || strings.HasPrefix(rt, "fail 403") || strings.HasPrefix(rt, "fail 404") {
		return false, true
	}
	var a admitAnswer
	if err := ns.h.RunJSON("admit_h", map[string]any{"route_query": q, "user": who.ref, "counters": []any{},
		"balance": nil, "requests": 0, "tokens": 0}, &a); err != nil {
		s.internalErr(w, "", "models: admission failed", err)
		return false, false
	}
	if a.Refused != nil {
		var rc struct {
			Code string `json:"code"`
		}
		json.Unmarshal(a.Refused.Reason, &rc)
		if rc.Code == "route_not_in_key" || rc.Code == "route_not_in_plan" {
			return false, true
		}
	} else if a.Admitted != nil && a.Admitted.Decision.Fail != nil {
		if st := a.Admitted.Decision.Fail.Status; st == 401 || st == 403 || st == 404 {
			return false, true
		}
	} else if a.Admitted == nil {
		return false, true
	}
	return true, true
}
