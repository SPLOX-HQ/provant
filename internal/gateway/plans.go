package gateway

import (
	"log/slog"
	"maps"
	"net/http"
	"sort"
	"strconv"

	"github.com/SPLOX-HQ/provant/internal/metrics"
)

// Users on a plan this replica's configuration lacks. Plans are in the config file, users in the
// database: during a rolling config change one replica may have a plan the other lacks, and a plan
// may be removed from the file while users still have it. billingAll leaves the database rows of
// such users out of the billing section, so the core loads everything else (freezes, limits, keys,
// the other users) and the replica serves on it; those users are refused with 403 plan_unknown
// naming the plan (never admitted under default_plan) until the plan is in the file again or the
// user is moved to another plan. The load happens once per billing revision; a revision the core
// refuses for another reason is remembered (refusedRev) and not loaded again until the revision
// moves or the file is reloaded.

// planUnknown answers a request of a user whose plan this replica's configuration lacks.
func planUnknown(w http.ResponseWriter, status int, user, plan string) {
	writeJSON(w, status, map[string]any{"error": map[string]any{
		"message": "user " + strconv.Quote(user) + " is on plan " + strconv.Quote(plan) +
			", which this gateway's configuration does not define; add the plan to its config file or move the user to another plan",
		"type": "permission_error", "param": nil, "code": "plan_unknown",
		"provant": map[string]any{"origin": "gateway", "plan": plan}}})
}

// notePlans reports a change of the users on unknown plans: an ERROR naming them (once per
// change, not per request) and the gauge.
func notePlans(old, cur map[string]string) {
	metrics.PlanUnknownUsers.Set(float64(len(cur)))
	if maps.Equal(old, cur) {
		return
	}
	if len(cur) == 0 {
		slog.Info("every user's plan is in the configuration again")
		return
	}
	users := make([]string, 0, len(cur))
	for u := range cur {
		users = append(users, u)
	}
	sort.Strings(users)
	plans := map[string]bool{}
	for _, p := range cur {
		plans[p] = true
	}
	names := make([]string, 0, len(plans))
	for p := range plans {
		names = append(names, p)
	}
	sort.Strings(names)
	shown := users
	if len(shown) > 20 {
		shown = shown[:20]
	}
	slog.Error("users on plans this configuration lacks are refused with 403 plan_unknown (add the plans to the config file, or move the users)",
		"plans", names, "users", len(users), "first_users", shown)
}

// planStatus is the billing status (billing_status): the revision the handle was loaded at, a
// revision the core refused (kept until the revision moves), and the users on unknown plans.
func (s *Server) planStatus(w http.ResponseWriter, r *http.Request) {
	ns := s.state()
	users := make([]string, 0, len(ns.unknownPlans))
	for u := range ns.unknownPlans {
		users = append(users, u)
	}
	sort.Strings(users)
	list := make([]any, 0, len(users))
	for _, u := range users {
		list = append(list, map[string]any{"user": u, "plan": ns.unknownPlans[u]})
	}
	out := map[string]any{"revision": ns.rev, "plan_unknown": list, "refused_revision": nil}
	s.refusedMu.Lock()
	if s.refusedRev >= 0 {
		out["refused_revision"] = map[string]any{"revision": s.refusedRev, "error": s.refusedErr}
	}
	s.refusedMu.Unlock()
	writeJSON(w, 200, out)
}
