package gateway

import (
	"encoding/json"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// The public edge is asked here as the gateway asks it: the core's commands on a loaded
// configuration, and the host's sealers.

const edgeFile = `{"version":1,"providers":{
 "r":{"module":"responses/openai","url":"https://private.host/v1","key":"k"},
 "c":{"module":"chat/reasoning_content/always","url":"https://chat.invalid/v1","key":"k"}},
"models":{"m":{"capabilities":{"tools":true,"vision":false,"reasoning":true,"context":100000,"max_output":1000},
 "price":{"in":1,"out":3,"cache_read":1,"cache_write":1},"efforts":{"high":"high"}}},
"deployments":[{"model":"m","provider":"r","name":"one","issuer":"i","reasoning_history":"native"},
 {"model":"m","provider":"c","name":"two","issuer":"i"},{"model":"m","provider":"r","name":"three","issuer":"i"}],
"routes":{"public":{"strategy":{"deployment":"r/one"}},"other":{"strategy":{"deployment":"c/two"}}},
"health":{"allowed_fails":3,"cooldown_seconds":30},"keys":{"k":{"routes":["public"]}}}`

func edgeLoad(t *testing.T, hooks string, external bool, edit func(cfg object)) (*core.Handle, error) {
	t.Helper()
	c, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	cfg := readObject(edgeFile)
	if edit != nil {
		edit(cfg)
	}
	raw, _ := json.Marshal(cfg)
	edge := object{"external": external, "secrets": []string{"test-credential"}, "places": []string{"private.host"}}
	if hooks != "" {
		edge["hooks"] = json.RawMessage(hooks)
	}
	h, err := c.Load(raw, nil, edge)
	if err == nil {
		t.Cleanup(h.Retire)
	}
	return h, err
}

func edgeHandle(t *testing.T, hooks string, external bool) *core.Handle {
	t.Helper()
	h, err := edgeLoad(t, hooks, external, nil)
	if err != nil {
		t.Fatal(err)
	}
	return h
}

func edgeCall(route, request string, native bool) object {
	return object{"kind": "responses", "route": route, "request_id": request, "id": "resp_" + request, "native": native}
}

func TestEdgeHooksRefused(t *testing.T) {
	for _, bad := range []string{
		`null`, `[]`, `{"routes":{"missing":{}}}`, `{"routes":{"public":{"routes":{}}}}`,
		`{"on_response":{},"on_response":{}}`, `{"on_Response":{}}`, `{"on_error":null}`,
		`{"on_error":[{"when":{"origin":"gateway"},"respond":{"status":418,"body":{"x":1}}}]}`,
		`{"on_error":[{"when":{"origin":"provider"},"respond":{"status":200,"body":{"x":1}}}]}`,
		`{"on_error":[{"when":{"origin":"provider","status":[422,422]},"respond":{"status":403,"body":{"x":1}}}]}`,
		`{"on_error":[{"when":{"origin":"provider"},"respond":{"status":503,"body":{"x":{"secret":"test-credential"}}}}]}`,
		`{"on_error":[{"when":{"origin":"provider"},"respond":{"status":503,"body":{"private.host":"x"}}}]}`,
		`{"on_error":[{"when":{"origin":"provider"},"respond":{"status":503,"body":{"x":"https://private.invalid"}}}]}`,
		`{"on_error":[{"when":{"origin":"provider"},"respond":{"status":503,"body":{"x":"ok"},"script":"run"}}]}`,
		`{"on_request":{"set":{"safety_identifier":"forged"}}}`,
		`{"on_request":{"set":{"temperature":[],"prompt_cache_key":"x"}}}`,
		`{"on_request":{"set":{"prompt_cache_key":{"from":"grant"}}}}`,
		`{"on_request":{"add":{"seed":1},"delete":["seed"]}}`,
		`{"on_response":{"delete":["output"]}}`, `{"on_response":{"delete_headers":["Content-Type"]}}`,
		`{"on_response":{"allow":[]}}`, `{"on_response":{"model":"deployment"}}`,
		`{"on_stream_event":{"delete":["delta"]}}`, `{"on_stream_event":{"strip_framing":false}}`,
		`{"on_stream_event":{"item_ids":"request"}}`, `{"on_stream_event":{"allow_events":["event\ninvalid"]}}`,
	} {
		if _, err := edgeLoad(t, bad, true, nil); err == nil {
			t.Errorf("accepted %s", bad)
		}
	}
	for _, k := range strings.Fields("model provider user payer settlement attributes tools tool_choice messages input authorization api_key max_tokens stream n store include signature provant previous_response_id reasoning encrypted_content") {
		if _, err := edgeLoad(t, `{"on_request":{"delete":["`+k+`"]}}`, true, nil); err == nil {
			t.Errorf("writable field: %s", k)
		}
	}
	if _, err := edgeLoad(t, `{"on_request":{"set":{"prompt_cache_key":{"from":"account"}}}}`, false, nil); err == nil {
		t.Error("untrusted identity source")
	}
}

func TestEdgeNativeSettings(t *testing.T) {
	first := func(cfg object) object { return obj(arr(cfg["deployments"])[0]) }
	for key, value := range (object{"foreign_reasoning": "as_text", "model_rule": "any", "account_bound": false,
		"request_tail": true, "issuer": ""}) {
		if _, err := edgeLoad(t, "", false, func(cfg object) { first(cfg)[key] = value }); err == nil {
			t.Errorf("accepted incompatible setting %s", key)
		}
	}
	if _, err := edgeLoad(t, "", false, func(cfg object) { first(cfg)["provider"] = "c" }); err == nil {
		t.Error("accepted a provider of another protocol")
	}
	ns := &state{file: &File{Secrets: map[string]string{"k": "/key"}}, cfg: readObject(edgeFile)}
	if err := ns.checkNativeKeys(); err != nil {
		t.Fatal(err)
	}
	delete(ns.file.Secrets, "k")
	if ns.checkNativeKeys() == nil {
		t.Error("accepted a missing credential binding")
	}
}

// sent is what the core has the gateway send, the sealed values opened by by.
func sent(t *testing.T, h *core.Handle, in object, by *sealer) (path string, body object, status string) {
	t.Helper()
	out, err := h.Run("send_h", in)
	if err != nil {
		t.Fatal(err)
	}
	if strings.HasPrefix(out, `{"open":`) {
		var a struct{ Open []sealedValue }
		if err := json.Unmarshal([]byte(out), &a); err != nil {
			t.Fatal(err)
		}
		in = maps.Clone(in)
		in["opened"] = (&call{}).open(&target{native: by}, a.Open)
		if out, err = h.Run("send_h", in); err != nil {
			t.Fatal(err)
		}
	}
	head, text, _ := strings.Cut(out, "\n")
	if strings.HasPrefix(head, "/") {
		return head, readObject(text), ""
	}
	return "", readObject(text), head
}

func TestEdgeRequestEdits(t *testing.T) {
	h := edgeHandle(t, `{"on_request":{"set":{"temperature":0.7},"add":{"seed":2,"top_p":0.9},"delete":["metadata"]},
		"routes":{"public":{"on_request":{"set":{"temperature":0.25,"prompt_cache_key":{"from":"attributes.chat","fallback":"account"},"safety_identifier":{"from":"user"}}}}}}`, true)
	who := object{"user": "member", "account": "org", "attributes": object{"chat": "trusted"}}
	raw := readObject(`{"model":"public","Prompt_Cache_Key":"forged","metadata":{"chat":"forged"},"input":[{"type":"function_call","arguments":"{\"user\":1}","call_id":"match","name":"f"}],"max_output_tokens":9,"provider":{"only":["fixed"]}}`)
	in := object{"call": edgeCall("public", "q", false), "deployment": "r/three", "way": "pass", "request": raw, "streamed": false, "who": who}
	for _, key := range []string{"trusted", "org"} {
		path, out, _ := sent(t, h, in, nil)
		text, _ := json.Marshal(out)
		if path == "" || out["safety_identifier"] != "member" || out["prompt_cache_key"] != key || out["temperature"] != json.Number("0.25") ||
			out["top_p"] != json.Number("0.9") || out["model"] != "three" || out["provider"] != nil || strings.Contains(string(text), "forged") {
			t.Fatalf("wrong projection: %s", text)
		}
		if !reflect.DeepEqual(out["input"], raw["input"]) || out["max_output_tokens"] != json.Number("9") {
			t.Error("changed the client's own request")
		}
		who["attributes"] = object{}
	}
	delete(in, "who")
	if path, _, status := sent(t, h, in, nil); path != "" || status != "500" {
		t.Fatal("missing required source")
	}
	chat := object{"model": "other", "messages": []any{object{"role": "user", "content": "x"}}, "max_tokens": 5}
	path, out, _ := sent(t, h, object{"call": edgeCall("other", "q", false), "deployment": "c/two", "way": "translate", "request": chat, "streamed": false}, nil)
	if path == "" || out["temperature"] != json.Number("0.7") || out["seed"] != json.Number("2") || out["safety_identifier"] != nil {
		t.Error("cross-route edits")
	}
}

func TestEdgeRequestSlots(t *testing.T) {
	h := edgeHandle(t, `{"on_request":{"set":{"temperature":0.4,"parallel_tool_calls":false,"reasoning_effort":"high","verbosity":"low","seed":3}}}`, false)
	raw := readObject(`{"model":"public","input":"x","reasoning":{"summary":"auto"},"text":{"format":{"type":"json_object"}}}`)
	_, m, _ := sent(t, h, object{"call": edgeCall("public", "q", false), "deployment": "r/three", "way": "pass", "request": raw, "streamed": false}, nil)
	if m["reasoning_effort"] != nil || m["verbosity"] != nil || m["seed"] != nil || obj(m["reasoning"])["effort"] != "high" ||
		obj(m["reasoning"])["summary"] != "auto" || obj(m["text"])["verbosity"] != "low" || obj(obj(m["text"])["format"])["type"] != "json_object" {
		t.Fatal("wrong options on the Responses wire", m)
	}
	chat := object{"model": "other", "messages": []any{object{"role": "user", "content": "x"}}, "max_tokens": 5}
	_, m, _ = sent(t, h, object{"call": edgeCall("other", "q", false), "deployment": "c/two", "way": "translate", "request": chat, "streamed": false}, nil)
	if m["seed"] != json.Number("3") || m["reasoning_effort"] != "high" || m["verbosity"] != "low" || m["parallel_tool_calls"] != false {
		t.Fatal("translated chat request lost policy", m)
	}
}

// shownAnswer is a passed-on answer as the client reads it.
func shownAnswer(t *testing.T, h *core.Handle, call object, deployment, body string, by *sealer) (string, wholeAnswer) {
	t.Helper()
	var a wholeAnswer
	if err := h.RunJSON("answer_h", object{"call": call, "deployment": deployment, "request": object{}, "state": "",
		"status": 200, "body": body, "passes": true}, &a); err != nil {
		t.Fatal(err)
	}
	return sealedText(t, a.Body, by), a
}

func sealedText(t *testing.T, ps []piece, by *sealer) string {
	t.Helper()
	var b strings.Builder
	if err := (&call{}).send(&b, &target{native: by}, ps); err != nil {
		t.Fatal(err)
	}
	return b.String()
}

// streamed is what a client reads of a provider's whole stream, and how it ended.
func streamed(t *testing.T, h *core.Handle, call object, deployment, text string, by *sealer) (string, edgeStep) {
	t.Helper()
	cs, _, err := h.StartStream(object{"deployment": deployment, "request": object{"model": call["route"], "stream": true,
		"messages": []any{object{"role": "user", "content": "x"}}}, "state": "", "request_id": "q", "time": 1,
		"edge": object{"call": call, "passes": true, "line_cap": 1 << 20}})
	if err != nil {
		t.Fatal(err)
	}
	defer cs.Close()
	var out string
	var st edgeStep
	for _, line := range []map[string]any{{"bytes": []byte(text)}, {"end": "clean"}, {"settled": "booked"}} {
		got, err := edgeLine(cs, line)
		if err != nil {
			t.Fatal(err)
		}
		out += sealedText(t, got.Out, by)
		if st.Over == "" && st.Lost == nil {
			st = got
		}
	}
	return out, st
}

func TestEdgeProjection(t *testing.T) {
	h := edgeHandle(t, `{"on_response":{"allow":["shared","global","provider"],"allow_usage":["input_tokens"],"delete_headers":["X-Provant-Deployment"]},
		"on_stream_event":{"strip_framing":true,"delete":["shared"]},"routes":{"public":{"on_response":{"allow":["shared","local","provider"],"id":"request"}}}}`, true)
	call := edgeCall("public", "abc", false)
	call["guarded"] = true
	const raw = `{"provider":"secret","model":"secret","global":1,"local":1,"shared":true,"id":"origin","usage":{"input_tokens":9007199254740993,"internal":2}}`
	got, a := shownAnswer(t, h, call, "r/three", raw, nil)
	want := object{"id": "resp_abc", "model": "public", "shared": true, "usage": object{"input_tokens": json.Number("9007199254740993")}}
	if !reflect.DeepEqual(readObject(got), want) || !reflect.DeepEqual(a.Hide, []string{"X-Provant-Deployment"}) {
		t.Fatal(got, a.Hide)
	}
	const delta = "event: response.output_text.delta\ndata: {\"type\":\"response.output_text.delta\",\"delta\":\"hi\"}\n\n"
	said := strings.TrimSuffix(raw, "}") + `,"status":"completed","output":[{"type":"message","role":"assistant","content":[{"type":"output_text","text":"hi"}]}]}`
	closing := ": upstream secret\r\nid: origin\r\nevent: response.completed\r\ndata: {\"type\":\"response.completed\",\r\ndata: \"response\":" + said + "}\r\n\r\n"
	out, st := streamed(t, h, call, "r/three", ": private\n\n"+delta+closing, nil)
	if st.Over != "clean" || strings.Contains(out, "secret") || strings.Contains(out, "origin") || strings.Contains(out, "private") ||
		strings.Contains(out, "shared") || !strings.Contains(out, "resp_abc") || !strings.Contains(out, `"hi"`) || strings.Count(out, "response.completed") != 2 {
		t.Fatal(out, st)
	}
	for _, bad := range []string{"data: not json\n\n", "data: {} {}\n\n", "event: response.completed\ndata: {\"type\":\"response.created\"}\n\n"} {
		if out, st := streamed(t, h, call, "r/three", delta+bad+closing, nil); st.Over != "cut" || strings.Contains(out, "resp_abc") {
			t.Error("a malformed event passed through:", out)
		}
		if out, st := streamed(t, h, call, "r/three", bad+delta+closing, nil); st.Lost == nil || out != "" {
			t.Error("a stream that began with a malformed event was shown:", out)
		}
	}
}

// Who made an answer is read by a caller authorized outside the gateway only sealed, and comes back
// to the core as it was.
func TestEdgeMaker(t *testing.T) {
	h, err := edgeLoad(t, "", true, func(cfg object) {
		d := obj(arr(cfg["deployments"])[1])
		d["issuer"], d["name"] = "maker", "their-model"
		obj(cfg["routes"])["other"] = object{"strategy": object{"deployment": "c/their-model"}}
	})
	if err != nil {
		t.Fatal(err)
	}
	c, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	hello := object{"role": "user", "content": "hello"}
	var a wholeAnswer
	if err := h.RunJSON("answer_h", object{"call": object{"kind": "chat", "route": "other", "request_id": "one", "guarded": true},
		"deployment": "c/their-model", "request": object{"model": "other", "messages": []any{hello}}, "state": "state-secret", "status": 200,
		"body": `{"id":"x","model":"their-model","choices":[{"index":0,"message":{"role":"assistant","content":"hi","reasoning_content":"thought"},"finish_reason":"stop"}],"usage":{"prompt_tokens":1,"completion_tokens":1,"total_tokens":2}}`}, &a); err != nil {
		t.Fatal(err)
	}
	text, plain := "", map[string]string{}
	for _, p := range a.Body {
		if p.key != "" {
			p.text = "sealed-" + p.aad
			plain[p.text] = p.plain
		}
		text += p.text
	}
	if strings.Contains(text, "maker") || strings.Contains(text, "their-model") || !strings.Contains(text, "thought") ||
		!strings.Contains(plain["sealed-seal"], `"issuer":"maker"`) || plain["sealed-route"] == "" {
		t.Fatal(text, plain)
	}
	msg := obj(obj(arr(readObject(text)["choices"])[0])["message"])
	type answer struct {
		Open    []sealedValue
		Refused *coreReply
		Raw     object
	}
	read := func(open bool) (r answer) {
		in := object{"request": object{"model": "other", "messages": []any{hello, msg, hello}}, "responses": false, "guarded": true}
		if open {
			in["opened"] = []any{plain["sealed-route"], plain["sealed-seal"]}
		}
		if err := c.RunJSON("read", in, &r); err != nil {
			t.Fatal(err)
		}
		return r
	}
	if r := read(false); len(r.Open) != 2 || r.Open[0][1] != "route" || r.Open[1][1] != "seal" {
		t.Fatal(r.Open)
	}
	part := func(m any) object { return obj(arr(obj(obj(m)["provant"])["parts"])[0]) }
	seal := part(arr(read(true).Raw["messages"])[1])["seal"]
	if !reflect.DeepEqual(seal, map[string]any(readObject(plain["sealed-seal"]))) {
		t.Fatal(seal)
	}
	if part(msg)["seal"] = seal; read(false).Refused == nil {
		t.Fatal("a seal in the clear was accepted")
	}
}

func testSealer(name string) *sealer { return newSealer([]byte((name + strings.Repeat(".", 32))[:32])) }

func TestEdgeNativeSeal(t *testing.T) {
	h := edgeHandle(t, `{"on_response":{"item_ids":"request","allow_items":["type"]}}`, false)
	by := testSealer("one")
	const raw = `{"output":[{"type":"reasoning","id":"rs_remote","summary":[],"extra":"private","status":"completed","encrypted_content":"original"}]}`
	got, _ := shownAnswer(t, h, edgeCall("public", "a", true), "r/one", raw, by)
	if strings.Contains(got, "rs_remote") || strings.Contains(got, "private") || strings.Contains(got, "original") {
		t.Fatal("original leaked", got)
	}
	item := obj(arr(readObject(got)["output"])[0])
	back := func(x object, by *sealer) []any {
		_, body, status := sent(t, h, object{"call": edgeCall("public", "b", true), "deployment": "r/one", "way": "native", "streamed": false,
			"request": object{"model": "public", "input": []any{x, object{"role": "user", "content": "ok"}}}}, by)
		if status != "" || body["store"] != false {
			t.Fatal("refused", status, body)
		}
		return arr(body["input"])
	}
	if in := back(item, by); len(in) != 2 || !reflect.DeepEqual(in[0], arr(readObject(raw)["output"])[0]) {
		t.Fatal("lost the private item or its id", in)
	}
	bare := maps.Clone(item)
	delete(bare, "status") // a client may leave out what only an answer has
	if in := back(bare, by); len(in) != 2 || obj(in[0])["status"] != "completed" {
		t.Fatal("an omitted status lost the original", in)
	}
	for _, k := range []string{"id", "summary", "status", "extra", "encrypted_content"} {
		x := maps.Clone(item)
		x[k] = "edited"
		if in := back(x, by); len(in) != 1 {
			t.Errorf("accepted changed %s", k)
		}
	}
	if in := back(item, testSealer("two")); len(in) != 1 {
		t.Error("another caller's seal opened")
	}
	if in := back(obj(arr(readObject(raw)["output"])[0]), by); len(in) != 1 {
		t.Error("accepted a bare item")
	}
}

func TestEdgeApprovalHandles(t *testing.T) {
	h := edgeHandle(t, `{"on_response":{"item_ids":"request","allow_items":["id"]}}`, false)
	by := testSealer("one")
	const raw = `{"id":"approval_private","type":"mcp_approval_request","name":"f","server_label":"tools","arguments":"{\"x\":1}","extra":"filtered"}`
	call := edgeCall("public", "turn1", true)
	frame, _ := streamed(t, h, call, "r/one", "data: {\"type\":\"response.output_item.added\",\"item\":"+raw+",\"item_id\":\"approval_private\"}\n\n"+
		"data: {\"type\":\"response.output_text.delta\",\"delta\":\"x\"}\n\ndata: {\"type\":\"response.completed\",\"response\":{\"output\":["+raw+"]}}\n\n", by)
	first, _, _ := strings.Cut(frame, "\n\n")
	added := readObject(strings.TrimPrefix(first, "data: "))
	approval := obj(added["item"])
	alias := str(approval["id"])
	if strings.Contains(frame, "approval_private") || !strings.HasPrefix(alias, "apv_pv1_") || added["item_id"] != alias ||
		approval["server_label"] != "tools" || approval["extra"] != nil || approval["arguments"] != `{"x":1}` {
		t.Fatal("approval shape", frame)
	}
	answer, _ := shownAnswer(t, h, call, "r/one", `{"output":[`+raw+`,{"type":"mcp_call","id":"mc_backend","approval_request_id":"approval_private"}]}`, by)
	out := arr(readObject(answer)["output"])
	if len(out) != 2 || obj(out[0])["id"] != alias || obj(out[1])["approval_request_id"] != alias || strings.Contains(answer, "approval_private") {
		t.Fatal("reference mismatch", answer)
	}
	next := func(by *sealer, input ...any) (object, string) {
		_, body, status := sent(t, h, object{"call": edgeCall("public", "turn2", true), "deployment": "r/one", "way": "native", "streamed": false,
			"request": object{"model": "public", "input": input}}, by)
		return body, status
	}
	reply := object{"type": "mcp_approval_response", "approval_request_id": alias, "approve": false}
	body, status := next(by, approval, reply)
	input := arr(body["input"])
	if status != "" || len(input) != 2 || obj(input[0])["id"] != "approval_private" || obj(input[1])["approval_request_id"] != "approval_private" || obj(input[1])["approve"] != false {
		t.Fatal("wrong reference", status, body)
	}
	for _, id := range []string{"approval_private", alias + "x", alias[:len(alias)-4], "provant:native-v1:other", ""} {
		if _, status := next(by, object{"type": "mcp_approval_response", "approval_request_id": id, "approve": true}); status != "400" {
			t.Fatal("accepted foreign approval", id)
		}
	}
	if _, status := next(testSealer("two"), reply); status != "400" {
		t.Fatal("cross-caller reference")
	}
}

// A seal is bound to the caller, the destination and the provider key it was made for.
func TestNativeBinding(t *testing.T) {
	file := filepath.Join(t.TempDir(), "key")
	if err := os.WriteFile(file, []byte("fixture-one"), 0600); err != nil {
		t.Fatal(err)
	}
	provider := object{"module": "responses/openai", "url": "https://one.invalid", "key": "k"}
	dep := object{"provider": "a", "name": "one", "issuer": "original", "model": "model", "reasoning_history": "native"}
	c := &call{ns: &state{file: &File{Secrets: map[string]string{"k": file}}, stateSecret: "local-test",
		cfg: object{"providers": object{"a": provider}, "deployments": []any{dep}}},
		raw: object{}, route: "r", routeKey: "app", who: &who{userID: "u", accountID: "org"}}
	pin := func() *sealer {
		tg := &target{Key: "k", Provider: "a", Deployment: "a/" + str(dep["name"]), Model: str(dep["model"])}
		if err := c.pinNative(tg); err != nil {
			t.Fatal(err)
		}
		return tg.native
	}
	first := pin()
	text := first.seal("bound", "value", false)
	opens := func(by *sealer) bool { v, ok := by.open("bound", text); return ok && v == "value" }
	if !opens(pin()) || first.seal("bound", "value", true) != pin().seal("bound", "value", true) {
		t.Fatal("the same call has another key")
	}
	if _, ok := first.open("else", text); ok {
		t.Fatal("opened for something else")
	}
	for name, field := range map[string]*string{"user": &c.who.userID, "account": &c.who.accountID, "key": &c.keyHash,
		"app": &c.routeKey, "route": &c.route, "secret": &c.ns.stateSecret} {
		before := *field
		*field = "changed"
		if opens(pin()) {
			t.Errorf("crossed %s", name)
		}
		*field = before
	}
	for _, key := range []string{"model", "name", "issuer", "account_scope", "url"} {
		fields := dep
		if key == "url" {
			fields = provider
		}
		before, ok := fields[key]
		fields[key] = "changed"
		if opens(pin()) {
			t.Errorf("crossed %s", key)
		}
		if fields[key] = before; !ok {
			delete(fields, key)
		}
	}
	if err := os.WriteFile(file, []byte("fixture-two"), 0600); err != nil {
		t.Fatal(err)
	}
	if opens(pin()) || !opens(first) {
		t.Fatal("rotation not pinned to attempt")
	}
}
