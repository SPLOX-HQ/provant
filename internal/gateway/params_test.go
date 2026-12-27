package gateway_test

import (
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"reflect"
	"strings"
	"sync"
	"testing"
)

// Request members per dialect: the client's members reach the core unchanged, and the core passes
// each one through, translates it into the dialect's own field, or refuses it by name (400
// unsupported_for_target in the gateway's error schema, no upstream call, no ledger row).
// testdata/dialects.json: one route per dialect, each of one target -- chat (OpenAI chat),
// anthropic (an Anthropic model without thinking), thinking (one with it), gemini, responses (an
// OpenAI Responses target), cohere, ollama, converse (Bedrock Converse, SigV4 with a mock key) --
// and two routes whose targets differ in dialect, in both orders (chat-then-anth, anth-then-chat).

// upCapture records the last request the mock received (path and body) and answers it as the mock.
type upCapture struct {
	mu   sync.Mutex
	path string
	body map[string]any
	n    int
}

func capturing(e *env) *upCapture {
	c := &upCapture{}
	h := http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, _ := io.ReadAll(r.Body)
		c.mu.Lock()
		c.path, c.n = r.URL.Path, c.n+1
		c.body = nil
		json.Unmarshal(b, &c.body)
		c.mu.Unlock()
		r.Body = io.NopCloser(bytes.NewReader(b))
		e.up.ServeHTTP(w, r)
	})
	e.override.Store(&h)
	return c
}

// at reads a member of the captured body by its dotted path ("generationConfig.topP").
func (c *upCapture) at(path string) any {
	c.mu.Lock()
	defer c.mu.Unlock()
	var v any = c.body
	for _, k := range strings.Split(path, ".") {
		m, ok := v.(map[string]any)
		if !ok {
			return nil
		}
		v = m[k]
	}
	return v
}

func (c *upCapture) count() int {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.n
}

// paramCase is a request to a route with extra members, and what must come of it: the dialect's
// fields with the client's values (want), or a refusal naming the member (refused).
type paramCase struct {
	route   string
	extra   map[string]any
	want    map[string]any // dotted path in the upstream body -> the value it must hold
	refused string         // the member the 400 names
	stream  bool
}

func jsonEqual(a, b any) bool {
	x, _ := json.Marshal(a)
	y, _ := json.Marshal(b)
	var p, q any
	json.Unmarshal(x, &p)
	json.Unmarshal(y, &q)
	return reflect.DeepEqual(p, q)
}

func (e *env) checkParam(t *testing.T, up *upCapture, c paramCase, path string, body map[string]any) map[string]any {
	t.Helper()
	calls, rows := up.count(), e.ledgerRows()
	r := e.do("POST", path, body, map[string]string{"Authorization": "Bearer " + appKey})
	what := path + " " + c.route + " " + asJSON(c.extra)
	if c.refused != "" {
		er, _ := r.Body["error"].(map[string]any)
		if r.Status != 400 || er["type"] != "invalid_request_error" || er["code"] != "unsupported_for_target" || er["param"] != c.refused {
			t.Fatalf("%s: want 400 invalid_request_error unsupported_for_target param %s, got %d %s", what, c.refused, r.Status, r.Raw)
		}
		if up.count() != calls || e.ledgerRows() != rows {
			t.Fatalf("%s: refused, but %d upstream calls and %d ledger rows", what, up.count()-calls, e.ledgerRows()-rows)
		}
		t.Logf("PASS %s: 400 unsupported_for_target param %s, no upstream call, no ledger row", what, c.refused)
		return r.Body
	}
	if r.Status != 200 || up.count() != calls+1 {
		t.Fatalf("%s: want 200 and one upstream call, got %d (%d calls) %s", what, r.Status, up.count()-calls, r.Raw)
	}
	for k, v := range c.want {
		if got := up.at(k); !jsonEqual(got, v) {
			t.Fatalf("%s: upstream %s = %v, want %v (body %v)", what, k, got, v, up.body)
		}
	}
	t.Logf("PASS %s: 200, the upstream body has %s", what, asJSON(c.want))
	return r.Body
}

// TestParamsPerDialect: per dialect, members passed or translated arrive with the client's values in
// the dialect's own fields; a member the dialect cannot carry is 400 unsupported_for_target naming
// it; values that ask for nothing pass; n=2 is refused everywhere.
func TestParamsPerDialect(t *testing.T) {
	e := setupWith(t, "testdata/dialects.json")
	up := capturing(e)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "pd", "plan": "pro"}, 201)
	cases := []paramCase{
		// OpenAI chat: the members as sent (response_format, seed, logprobs, n=1)
		{route: "chat", extra: map[string]any{"seed": 7, "response_format": map[string]any{"type": "json_object"},
			"logprobs": true, "top_logprobs": 2, "n": 1, "temperature": 0.3, "top_p": 0.9, "stop": []any{"END"},
			"presence_penalty": 0.5, "frequency_penalty": 0.25},
			want: map[string]any{"seed": 7, "response_format": map[string]any{"type": "json_object"}, "logprobs": true,
				"top_logprobs": 2, "temperature": 0.3, "top_p": 0.9, "stop": []any{"END"}, "presence_penalty": 0.5,
				"frequency_penalty": 0.25}},
		{route: "chat", extra: map[string]any{"best_of": 3}, refused: "best_of"},
		// Anthropic: temperature, top_p and stop as temperature, top_p, stop_sequences
		{route: "anthropic", extra: map[string]any{"temperature": 0.3, "top_p": 0.9, "stop": []any{"END", "STOP"}},
			want: map[string]any{"temperature": 0.3, "top_p": 0.9, "stop_sequences": []any{"END", "STOP"}}},
		{route: "anthropic", extra: map[string]any{"logprobs": true}, refused: "logprobs"},
		{route: "anthropic", extra: map[string]any{"seed": 3}, refused: "seed"},
		{route: "thinking", extra: map[string]any{"temperature": 0.3}, refused: "temperature"},
		// Gemini: generationConfig temperature, topP, stopSequences, seed
		{route: "gemini", extra: map[string]any{"temperature": 0.3, "top_p": 0.9, "stop": []any{"END"}, "seed": 5},
			want: map[string]any{"generationConfig.temperature": 0.3, "generationConfig.topP": 0.9,
				"generationConfig.stopSequences": []any{"END"}, "generationConfig.seed": 5}},
		{route: "gemini", extra: map[string]any{"logprobs": true}, refused: "logprobs"},
		// OpenAI Responses target: response_format as text.format
		{route: "responses", extra: map[string]any{"response_format": map[string]any{"type": "json_object"}, "temperature": 0.2},
			want: map[string]any{"text.format": map[string]any{"type": "json_object"}, "temperature": 0.2}},
		{route: "responses", extra: map[string]any{"logprobs": true}, refused: "logprobs"},
		// Cohere: seed, the penalties, temperature
		{route: "cohere", extra: map[string]any{"seed": 11, "presence_penalty": 0.5, "temperature": 0.4},
			want: map[string]any{"seed": 11, "presence_penalty": 0.5, "temperature": 0.4}},
		{route: "cohere", extra: map[string]any{"logprobs": true}, refused: "logprobs"},
		// Ollama: options.seed, format json
		{route: "ollama", extra: map[string]any{"seed": 13, "response_format": map[string]any{"type": "json_object"}, "temperature": 0.4},
			want: map[string]any{"options.seed": 13, "format": "json", "options.temperature": 0.4}},
		{route: "ollama", extra: map[string]any{"logprobs": true}, refused: "logprobs"},
		// Bedrock Converse: inferenceConfig temperature, topP, stopSequences
		{route: "converse", extra: map[string]any{"temperature": 0.3, "top_p": 0.9, "stop": []any{"END"}},
			want: map[string]any{"inferenceConfig.temperature": 0.3, "inferenceConfig.topP": 0.9,
				"inferenceConfig.stopSequences": []any{"END"}}},
		{route: "converse", extra: map[string]any{"seed": 3}, refused: "seed"},
	}
	for _, route := range []string{"chat", "anthropic", "gemini", "responses", "cohere", "ollama", "converse"} {
		// values that ask for nothing pass; n=2 is refused for every dialect
		cases = append(cases,
			paramCase{route: route, extra: map[string]any{"seed": nil, "n": 1, "logprobs": false, "stop": []any{}}, want: map[string]any{}},
			paramCase{route: route, extra: map[string]any{"n": 2}, refused: "n"})
	}
	for _, c := range cases {
		body := chatBody(c.route, "hello", map[string]any{"user": "pd"})
		for k, v := range c.extra {
			body[k] = v
		}
		e.checkParam(t, up, c, "/v1/chat/completions", body)
	}
	// The provider's logprobs come back in the reply.
	r := e.do("POST", "/v1/chat/completions", chatBody("chat", "hello", map[string]any{"user": "pd", "logprobs": true}),
		map[string]string{"Authorization": "Bearer " + appKey})
	ch, _ := r.Body["choices"].([]any)
	if r.Status != 200 || len(ch) != 1 || ch[0].(map[string]any)["logprobs"] == nil {
		t.Fatalf("logprobs: %d %s", r.Status, r.Raw)
	}
	lp, _ := json.Marshal(ch[0].(map[string]any)["logprobs"])
	if !strings.Contains(string(lp), `"token":"Hello"`) || !strings.Contains(string(lp), "-0.25") {
		t.Fatalf("logprobs not the provider's: %s", lp)
	}
	t.Logf("PASS the provider's logprobs come back in the reply: %s", lp)
	// reasoning.summary is accepted and not sent to a chat target; a reasoning option the target
	// cannot carry is refused by name.
	rb := respBody("chat", "hello", map[string]any{"user": "pd", "reasoning": map[string]any{"summary": "auto"}})
	before := e.ledgerRows()
	e.checkParam(t, up, paramCase{route: "chat", extra: map[string]any{"reasoning": rb["reasoning"]},
		want: map[string]any{"messages": []any{map[string]any{"role": "user", "content": "hello"}}, "reasoning": nil, "reasoning_effort": "low"}}, "/v1/responses", rb)
	if e.ledgerRows() != before+1 {
		t.Fatal("expected exactly one charge for a successful summary request")
	}
	rb["reasoning"] = map[string]any{"unknown_option": "auto"}
	e.checkParam(t, up, paramCase{route: "chat", extra: map[string]any{"reasoning": rb["reasoning"]},
		refused: "reasoning.unknown_option"}, "/v1/responses", rb)
	schema := map[string]any{"type": "json_schema", "name": "x", "schema": map[string]any{"type": "object"}, "strict": true}
	rb = respBody("chat", "hello", map[string]any{"user": "pd", "text": map[string]any{"format": schema}})
	e.checkParam(t, up, paramCase{route: "chat", extra: map[string]any{"text.format": schema},
		want: map[string]any{"response_format.type": "json_schema", "response_format.json_schema.name": "x",
			"response_format.json_schema.schema": map[string]any{"type": "object"}}}, "/v1/responses", rb)
}

// TestParamsMixedRoute: a route whose targets differ in dialect answers what the core answers for
// the target the router chose, in both orders: a member that target cannot carry is a 400
// unsupported_for_target naming it (the gateway adds no fallback of its own and drops no member);
// one it can carry reaches it.
func TestParamsMixedRoute(t *testing.T) {
	e := setupWith(t, "testdata/dialects.json")
	up := capturing(e)
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "pd", "plan": "pro"}, 201)
	tool := map[string]any{"type": "function", "function": map[string]any{"name": "f", "parameters": map[string]any{"type": "object"}}}
	named := map[string]any{"type": "function", "function": map[string]any{"name": "f"}}
	for _, c := range []paramCase{
		{route: "chat-then-anth", extra: map[string]any{"logprobs": true}, want: map[string]any{"logprobs": true}},
		{route: "anth-then-chat", extra: map[string]any{"logprobs": true}, refused: "logprobs"},
		{route: "chat-then-anth", extra: map[string]any{"logprobs": true}, want: map[string]any{"logprobs": true}, stream: true},
		{route: "anth-then-chat", extra: map[string]any{"logprobs": true}, refused: "logprobs", stream: true},
		{route: "anth-then-chat", extra: map[string]any{"stop": []any{"END"}}, want: map[string]any{"stop_sequences": []any{"END"}}},
		{route: "chat-then-anth", extra: map[string]any{"stop": []any{"END"}}, want: map[string]any{"stop": []any{"END"}}},
		// the core has a rule of its own for each of these; the code is the same
		{route: "responses", extra: map[string]any{"stop": []any{"END"}}, refused: "stop"},
		{route: "cohere", extra: map[string]any{"tools": []any{tool}, "tool_choice": named}, refused: "tool_choice"},
		{route: "ollama", extra: map[string]any{"tools": []any{tool}, "tool_choice": "required"}, refused: "tool_choice"},
	} {
		body := chatBody(c.route, "hello", map[string]any{"user": "pd"})
		for k, v := range c.extra {
			body[k] = v
		}
		if c.stream {
			body["stream"] = true
		}
		e.checkParam(t, up, c, "/v1/chat/completions", body)
	}
}

func asJSON(v any) string {
	b, _ := json.Marshal(v)
	return string(b)
}
