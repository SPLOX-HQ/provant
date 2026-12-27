package gateway_test

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"

	"github.com/getkin/kin-openapi/openapi3"

	"github.com/SPLOX-HQ/provant/internal/store"
)

// The admin API's OpenAPI document: valid OpenAPI 3.1, every registered admin route in it, and
// openapi.yaml in the repository equal to what the server generates.
func TestOpenAPI(t *testing.T) {
	e := setup(t)
	r := e.mustAdmin("GET", "/v1/admin/openapi.json", nil, 200)
	loader := openapi3.NewLoader()
	doc, err := loader.LoadFromData([]byte(r.Raw))
	if err != nil {
		t.Fatalf("load: %v", err)
	}
	if !doc.IsOpenAPI31OrLater() || doc.OpenAPI != "3.1.0" {
		t.Fatalf("openapi %q", doc.OpenAPI)
	}
	if err := doc.Validate(context.Background()); err != nil {
		t.Fatalf("validate: %v", err)
	}
	// Every admin route the server registers (adminapi.go) is an operation of the document.
	src, _ := os.ReadFile("adminapi.go")
	n := 0
	for _, op := range e.srv.AdminRoutes() {
		n++
		item := doc.Paths.Find(op[1])
		if item == nil || item.GetOperation(op[0]) == nil {
			t.Errorf("route %s %s is not in the document", op[0], op[1])
		}
	}
	if n < 20 || !bytes.Contains(src, []byte("mux.handle(op.Method+\" \"+op.Path, s.shaped(s.admin(op")) {
		t.Fatalf("routes %d", n)
	}
	// openapi.yaml in the repository is the same document.
	y, err := os.ReadFile("../../openapi.yaml")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(y, e.srv.OpenAPIYAML()) {
		t.Fatal("openapi.yaml is stale: regenerate with `provant openapi > openapi.yaml`")
	}
	ydoc, err := loader.LoadFromData(y)
	if err != nil || ydoc.Validate(context.Background()) != nil {
		t.Fatalf("openapi.yaml does not load: %v", err)
	}
	if len(ydoc.Paths.Map()) != len(doc.Paths.Map()) {
		t.Fatalf("yaml has %d paths, json %d", len(ydoc.Paths.Map()), len(doc.Paths.Map()))
	}
	// The client endpoints, their headers and error codes, and the webhook and billing admin ops.
	for _, p := range []string{"/v1/chat/completions", "/v1/responses", "/v1/embeddings", "/v1/models"} {
		item := doc.Paths.Find(p)
		if item == nil {
			t.Errorf("client endpoint %s is not in the document", p)
			continue
		}
		// Every client endpoint answers the boundary checks' 400.
		for _, op := range item.Operations() {
			if r := op.Responses.Value("400"); r == nil || r.Value == nil || !strings.Contains(*r.Value.Description, "invalid_user") {
				t.Errorf("client endpoint %s has no 400 invalid_user", p)
			}
		}
	}
	for _, w := range []string{"Idempotency-Key", "X-Request-Id", "X-User-Id", "idempotency_key_reused", "error.provant.original_request_id",
		"invalid_label", "invalid_user", "invalid_request_id", "invalid_idempotency_key", "invalid_api_key", "plan_unknown",
		"list_dead_webhooks", "retry_dead_webhook", "billing_status"} {
		if !bytes.Contains(y, []byte(w)) {
			t.Errorf("openapi.yaml does not mention %s", w)
		}
	}
	t.Logf("PASS OpenAPI %s valid, %d paths, %d admin routes all present, openapi.yaml identical", doc.OpenAPI, len(doc.Paths.Map()), n)
}

func auditRows(t *testing.T, st *store.Store) []store.AuditRow {
	rows, err := st.AuditList(context.Background(), 1000, 0)
	if err != nil {
		t.Fatal(err)
	}
	return rows
}

// Every REST mutation writes one audit row with the admin token's id; reads write none.
func TestAuditREST(t *testing.T) {
	e := setup(t)
	n0 := len(auditRows(t, e.st))
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "aud1", "plan": "free"}, 201)
	e.mustAdmin("PATCH", "/v1/admin/users/aud1", map[string]any{"frozen": true}, 200)
	e.mustAdmin("POST", "/v1/admin/balances/user:aud1/credit", map[string]any{"op_id": "a-1", "amount": 3}, 200)
	k := e.mustAdmin("POST", "/v1/admin/keys", map[string]any{"user": "aud1"}, 201)
	e.mustAdmin("DELETE", "/v1/admin/keys/"+k.Body["id"].(string), nil, 200)
	// Reads and failures write nothing.
	e.mustAdmin("GET", "/v1/admin/users/aud1", nil, 200)
	e.mustAdmin("GET", "/v1/admin/users", nil, 200)
	e.mustAdmin("GET", "/v1/admin/audit", nil, 200)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "aud1", "plan": "free"}, 409)
	rows := auditRows(t, e.st)
	if len(rows)-n0 != 5 {
		t.Fatalf("audit rows %d, want 5: %+v", len(rows)-n0, rows)
	}
	want := []string{"delete_key", "create_key", "credit_balance", "update_user", "create_user"}
	for i, op := range want {
		if rows[i].Operation != op || !strings.HasPrefix(rows[i].Actor, "admin:") {
			t.Fatalf("row %d: %+v", i, rows[i])
		}
	}
	if strings.Contains(string(rows[1].After), k.Body["key"].(string)) {
		t.Fatal("a key's secret reached the audit log")
	}
	var before, after map[string]any
	json.Unmarshal(rows[3].Before, &before)
	json.Unmarshal(rows[3].After, &after)
	frozen := regexp.MustCompile(`"frozen":\s*true`)
	if !frozen.Match(rows[3].After) || frozen.Match(rows[3].Before) {
		t.Fatalf("update_user before %s after %s", rows[3].Before, rows[3].After)
	}
	// GET /v1/admin/audit lists them newest first.
	l := e.mustAdmin("GET", "/v1/admin/audit?limit=2", nil, 200)
	for _, q := range []string{"limit=0", "limit=1001", "limit=x", "before=0", "before=x"} {
		e.mustAdmin("GET", "/v1/admin/audit?"+q, nil, 400)
	}
	data := l.Body["data"].([]any)
	if len(data) != 2 || data[0].(map[string]any)["operation"] != "delete_key" {
		t.Fatalf("audit list %s", l.Raw)
	}
	t.Logf("PASS 5 REST mutations -> 5 audit rows (actor %s), reads and a 409 -> none", rows[0].Actor)
}

// The MCP server over streamable HTTP: 401 without the admin bearer; tools listed; a call.
func TestMCPHTTP(t *testing.T) {
	e := setup(t)
	call := func(auth bool, body string) (int, map[string]any) {
		req, _ := http.NewRequest("POST", e.gw.URL+"/v1/admin/mcp", strings.NewReader(body))
		req.Header.Set("content-type", "application/json")
		req.Header.Set("accept", "application/json, text/event-stream")
		if auth {
			req.Header.Set("Authorization", "Bearer "+adminToken)
		}
		r, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		defer r.Body.Close()
		b, _ := io.ReadAll(r.Body)
		var m map[string]any
		json.Unmarshal(b, &m)
		return r.StatusCode, m
	}
	if st, _ := call(false, `{"jsonrpc":"2.0","id":1,"method":"tools/list"}`); st != 401 {
		t.Fatalf("without bearer: %d", st)
	}
	st, m := call(true, `{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"t","version":"1"}}}`)
	if st != 200 || m["result"] == nil {
		t.Fatalf("initialize: %d %v", st, m)
	}
	st, m = call(true, `{"jsonrpc":"2.0","id":2,"method":"tools/list"}`)
	tools := m["result"].(map[string]any)["tools"].([]any)
	if st != 200 || len(tools) < 20 {
		t.Fatalf("tools/list: %d %d", st, len(tools))
	}
	st, m = call(true, `{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{"name":"create_user","arguments":{"body":{"id":"mcph","plan":"free"}}}}`)
	res := m["result"].(map[string]any)
	if st != 200 || res["isError"] != false {
		t.Fatalf("create_user over HTTP: %v", m)
	}
	rows := auditRows(t, e.st)
	if len(rows) == 0 || rows[0].Actor != "mcp" || rows[0].Operation != "create_user" {
		t.Fatalf("audit %+v", rows)
	}
	t.Logf("PASS MCP over HTTP: 401 without bearer, %d tools, create_user audited as mcp", len(tools))
}

// `provant mcp` over stdio: list the tools, call a read tool and a mutating tool, check the
// database and the audit log.
func TestMCPStdio(t *testing.T) {
	e := setup(t)
	bin := filepath.Join(t.TempDir(), "provant")
	if out, err := exec.Command("go", "build", "-o", bin, "github.com/SPLOX-HQ/provant/cmd/provant").CombinedOutput(); err != nil {
		t.Fatalf("build: %v %s", err, out)
	}
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "mcpu", "plan": "free"}, 201)
	cmd := exec.Command(bin, "mcp", e.cfg)
	cmd.Env = append(os.Environ(), "PROVANT_DB="+e.dbURL, "PROVANT_ADMIN_TOKEN="+adminToken)
	in, _ := cmd.StdinPipe()
	outp, _ := cmd.StdoutPipe()
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	defer func() { in.Close(); cmd.Wait() }()
	rd := bufio.NewReader(outp)
	id := 0
	rpc := func(method string, params any) map[string]any {
		id++
		b, _ := json.Marshal(map[string]any{"jsonrpc": "2.0", "id": id, "method": method, "params": params})
		in.Write(append(b, '\n'))
		line, err := rd.ReadBytes('\n')
		if err != nil {
			t.Fatalf("%s: %v (stderr %s)", method, err, stderr.String())
		}
		var m map[string]any
		json.Unmarshal(line, &m)
		if m["error"] != nil {
			t.Fatalf("%s: %v", method, m["error"])
		}
		return m["result"].(map[string]any)
	}
	init := rpc("initialize", map[string]any{"protocolVersion": "2025-06-18", "capabilities": map[string]any{},
		"clientInfo": map[string]any{"name": "test", "version": "1"}})
	if init["serverInfo"].(map[string]any)["name"] != "provant-admin" {
		t.Fatalf("initialize %v", init)
	}
	in.Write([]byte(`{"jsonrpc":"2.0","method":"notifications/initialized"}` + "\n"))
	tools := rpc("tools/list", map[string]any{})["tools"].([]any)
	byName := map[string]map[string]any{}
	for _, x := range tools {
		m := x.(map[string]any)
		byName[m["name"].(string)] = m
	}
	usage, upd := byName["get_user_usage"], byName["update_user"]
	if usage == nil || upd == nil {
		t.Fatalf("tools %v", byName)
	}
	if usage["annotations"].(map[string]any)["readOnlyHint"] != true || !strings.Contains(usage["description"].(string), "read-only") {
		t.Fatalf("read tool %v", usage)
	}
	if upd["annotations"].(map[string]any)["readOnlyHint"] != false || !strings.Contains(upd["description"].(string), "MUTATING") {
		t.Fatalf("mutating tool %v", upd)
	}
	n0 := len(auditRows(t, e.st))
	r := rpc("tools/call", map[string]any{"name": "get_user_usage", "arguments": map[string]any{"id": "mcpu"}})
	sc, _ := r["structuredContent"].(map[string]any)
	if r["isError"] != false || sc["user"] != "mcpu" || sc["windows"] == nil {
		t.Fatalf("get_user_usage: %v", r)
	}
	if len(auditRows(t, e.st)) != n0 {
		t.Fatal("a read tool wrote an audit row")
	}
	r = rpc("tools/call", map[string]any{"name": "update_user", "arguments": map[string]any{"id": "mcpu",
		"body": map[string]any{"frozen": true}}})
	if r["isError"] != false {
		t.Fatalf("update_user: %v", r)
	}
	d, err := e.st.GetDoc(context.Background(), "users", "mcpu")
	if err != nil || d == nil || !regexp.MustCompile(`"frozen":\s*true`).Match(d.Doc) {
		t.Fatalf("database after update_user: %v %v", d, err)
	}
	rows := auditRows(t, e.st)
	if len(rows) != n0+1 || rows[0].Actor != "mcp" || rows[0].Operation != "update_user" {
		t.Fatalf("audit after update_user: %+v", rows[:1])
	}
	// The frozen user is now refused by the gateway.
	if c := e.chat("mcpu", "default", "hi", nil); c.Status != 403 {
		t.Fatalf("frozen user: %d", c.Status)
	}
	t.Logf("PASS MCP stdio: %d tools; get_user_usage read (no audit row); update_user froze mcpu in the database, audited as mcp", len(tools))
}
