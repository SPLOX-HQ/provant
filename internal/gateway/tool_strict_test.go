package gateway_test

import "testing"

// Both HTTP dialects, including pass-through requests the core cannot translate.
func TestFunctionStrict(t *testing.T) {
	e := setupWith(t, "testdata/dialects.json")
	up := capturing(e)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "tools", "plan": "pro"}, 201)
	params := map[string]any{"type": "object", "properties": map[string]any{}, "additionalProperties": false}
	chat := []any{map[string]any{"type": "function", "function": map[string]any{
		"name": "f", "description": "lookup", "parameters": params, "strict": true}}}
	flat := []any{map[string]any{"type": "function", "name": "f", "description": "lookup", "parameters": params, "strict": true}}
	for _, c := range []struct {
		route string
		want  []any
	}{{"chat", chat}, {"responses", flat}} {
		pc := paramCase{route: c.route, want: map[string]any{"tools": c.want}}
		e.checkParam(t, up, pc, "/v1/chat/completions", chatBody(c.route, "hi", map[string]any{"user": "tools", "tools": chat}))
		e.checkParam(t, up, pc, "/v1/responses", respBody(c.route, "hi", map[string]any{"user": "tools", "tools": flat}))
	}
	e.checkParam(t, up, paramCase{route: "ollama", refused: "tools[0].function.strict"}, "/v1/chat/completions",
		chatBody("ollama", "hi", map[string]any{"user": "tools", "tools": chat}))
	calls, rows := up.count(), e.ledgerRows()
	for _, v := range []any{"true", 1, nil} {
		body := respBody("responses", "hi", map[string]any{"user": "tools", "tools": []any{
			map[string]any{"type": "web_search"}, map[string]any{"type": "function", "name": "f", "strict": v}}})
		r := e.do("POST", "/v1/responses", body, map[string]string{"Authorization": "Bearer " + appKey})
		er, _ := r.Body["error"].(map[string]any)
		if r.Status != 400 || er["param"] != "tools[1].strict" || up.count() != calls || e.ledgerRows() != rows {
			t.Fatalf("bad flag %v: want 400 without upstream call or charge, got %d: %s", v, r.Status, r.Raw)
		}
	}
}
