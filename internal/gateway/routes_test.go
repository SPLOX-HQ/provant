package gateway_test

import (
	"context"
	"encoding/json"
	"io"
	"net/http"
	"regexp"
	"strings"
	"testing"

	"github.com/getkin/kin-openapi/openapi3"
)

// TestRoutesDocumented: openapi.yaml lists every route the gateway serves, client, admin and MCP,
// and every route it lists is served.
func TestRoutesDocumented(t *testing.T) {
	e := setup(t)
	doc, err := openapi3.NewLoader().LoadFromFile("../../openapi.yaml")
	if err != nil {
		t.Fatal(err)
	}
	if err := doc.Validate(context.Background()); err != nil {
		t.Fatal(err)
	}
	served := map[string]bool{}
	for _, p := range e.srv.Routes() {
		method, path, _ := strings.Cut(p, " ")
		served[method+" "+path] = true
		item := doc.Paths.Value(path)
		if item == nil || item.GetOperation(method) == nil {
			t.Errorf("served but not documented: %s %s", method, path)
		}
	}
	param := regexp.MustCompile(`\{[a-z_]+\}`)
	n := 0
	for path, item := range doc.Paths.Map() {
		for method := range item.Operations() {
			n++
			if !served[method+" "+path] {
				t.Errorf("documented but not served: %s %s", method, path)
				continue
			}
			// And the server answers it with its own handler, not the unknown-path 404.
			req, _ := http.NewRequest(method, e.gw.URL+param.ReplaceAllString(path, "x"), strings.NewReader("{}"))
			req.Header.Set("Authorization", "Bearer "+adminToken)
			if !strings.HasPrefix(path, "/v1/admin") {
				req.Header.Set("Authorization", "Bearer "+appKey)
			}
			r, err := http.DefaultClient.Do(req)
			if err != nil {
				t.Fatal(err)
			}
			b, _ := io.ReadAll(r.Body)
			r.Body.Close()
			if strings.Contains(string(b), `"unknown_path"`) {
				t.Errorf("documented %s %s answers unknown_path: %s", method, path, b)
			}
		}
	}
	if len(served) < 40 || n != len(served) {
		t.Fatalf("%d routes served, %d documented", len(served), n)
	}
	for _, must := range []string{"POST /v1/chat/completions", "GET /v1/models", "GET /v1/models/{id}", "POST /v1/admin/mcp", "GET /v1/admin/mcp"} {
		if !served[must] {
			t.Fatalf("%s is not served", must)
		}
	}
	if !t.Failed() {
		t.Logf("PASS %d routes: every served route is documented in openapi.yaml, and every documented one is served", n)
	}
}

// TestModelsAndUnknownPaths: GET /v1/models/{id} answers OpenAI's model object for a model the
// caller may use (the list's filter), else 404 model_not_found; every unknown path answers a JSON
// 404 in OpenAI's error shape.
func TestModelsAndUnknownPaths(t *testing.T) {
	e := setupWith(t, "testdata/features.json")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "mo", "plan": "pro"}, 201)
	app := map[string]string{"Authorization": "Bearer " + appKey}
	list := e.do("GET", "/v1/models", nil, app)
	data, _ := list.Body["data"].([]any)
	if list.Status != 200 || len(data) < 2 {
		t.Fatalf("models: %d %s", list.Status, list.Raw)
	}
	for _, m := range data {
		id := m.(map[string]any)["id"].(string)
		r := e.do("GET", "/v1/models/"+id, nil, app)
		if r.Status != 200 || r.Body["id"] != id || r.Body["object"] != "model" || r.Body["owned_by"] == nil || r.Body["created"] == nil {
			t.Fatalf("model %s: %d %s", id, r.Status, r.Raw)
		}
		b, _ := json.Marshal(m)
		if string(b) != strings.TrimSpace(r.Raw) {
			t.Fatalf("model %s: %s, the list's object is %s", id, r.Raw, b)
		}
	}
	// A virtual key limited to one route: only that one is found, as in its list.
	secret, _ := e.vkey(map[string]any{"user": "mo", "name": "one", "routes": []string{"cheap"}})["key"].(string)
	vk := map[string]string{"Authorization": "Bearer " + secret}
	vlist := e.do("GET", "/v1/models", nil, vk)
	if vd, _ := vlist.Body["data"].([]any); len(vd) != 1 {
		t.Fatalf("the key's list: %s", vlist.Raw)
	}
	if r := e.do("GET", "/v1/models/cheap", nil, vk); r.Status != 200 {
		t.Fatalf("the key's model: %d %s", r.Status, r.Raw)
	}
	for _, c := range []struct {
		id  string
		hdr map[string]string
	}{{"default", vk}, {"no-such-model", app}, {"no-such-model", vk}} {
		r := e.do("GET", "/v1/models/"+c.id, nil, c.hdr)
		er := shaped(t, "model "+c.id, []byte(r.Raw))
		if r.Status != 404 || er["code"] != "model_not_found" || er["param"] != "model" || er["type"] != "not_found_error" {
			t.Fatalf("model %s: %d %s", c.id, r.Status, r.Raw)
		}
	}
	if r := e.do("GET", "/v1/models/cheap", nil, map[string]string{"Authorization": "Bearer wrong"}); r.Status != 401 {
		t.Fatalf("model without a valid key: %d %s", r.Status, r.Raw)
	}
	// Unknown paths and methods: JSON 404 unknown_path, OpenAI's shape.
	for _, c := range []struct{ method, path string }{
		{"POST", "/v1/completions"}, {"GET", "/v1/chat/completions"}, {"GET", "/v1/nope"}, {"DELETE", "/v1/models"},
		{"GET", "/"}, {"PUT", "/v1/admin/nope"}, {"GET", "/v1/models/a/b"}} {
		req, _ := http.NewRequest(c.method, e.gw.URL+c.path, strings.NewReader("{}"))
		req.Header.Set("Authorization", "Bearer "+appKey)
		r, err := http.DefaultClient.Do(req)
		if err != nil {
			t.Fatal(err)
		}
		b, _ := io.ReadAll(r.Body)
		r.Body.Close()
		what := c.method + " " + c.path
		er := shaped(t, what, b)
		if r.StatusCode != 404 || !strings.HasPrefix(r.Header.Get("content-type"), "application/json") || er["code"] != "unknown_path" || er["type"] != "not_found_error" {
			t.Fatalf("%s: %d %s %s", what, r.StatusCode, r.Header.Get("content-type"), b)
		}
	}
	t.Log("PASS GET /v1/models/{id}: every listed model answers its list object; a model outside the key's routes or unknown answers 404 model_not_found; unknown paths and methods answer JSON 404 unknown_path in OpenAI's shape")
}
