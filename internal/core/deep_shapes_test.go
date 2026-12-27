//go:build cgo

package core_test

import (
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// The core's slots (lib mode). The inputs below need more stack than a cgo thread's 8 MiB: a
// streamed answer's charge from about 700 chunks on (Spec.Utf8.go recurses once per byte of the
// raw stream), JSON inside a tool call's arguments string (Spec.Read.* once per nesting level,
// array element and string character) and a request with about 131,000 messages (Spec.indexed once
// per element). They run on a slot's stack of PROVANT_CORE_STACK_MB of address space.
// TestStackSafety runs each of them in a child process beside its other cases.

// chargeStream is testdata/charge_stream.json: a load input and a streamed answer's charge_h input.
type chargeStream struct {
	load   string
	charge map[string]json.RawMessage
}

func readChargeStream(t testing.TB) chargeStream {
	b, err := os.ReadFile("testdata/charge_stream.json")
	if err != nil {
		t.Fatal(err)
	}
	var f struct {
		Load   json.RawMessage            `json:"load"`
		Charge map[string]json.RawMessage `json:"charge"`
	}
	if err := json.Unmarshal(b, &f); err != nil {
		t.Fatal(err)
	}
	return chargeStream{string(f.Load), f.Charge}
}

// streamText is a raw upstream stream of n content chunks ("tok ") with its usage at the end:
// the anthropic dialect (deployment mockanth/claude-big) or the chat dialect (mockoai/gpt-small).
func streamText(dialect string, n int) string {
	var b strings.Builder
	if dialect == "anthropic" {
		b.WriteString("event: message_start\ndata: {\"message\":{\"content\":[],\"id\":\"msg_mock\",\"model\":\"claude-big\",\"role\":\"assistant\",\"stop_reason\":null,\"stop_sequence\":null,\"type\":\"message\",\"usage\":{\"input_tokens\":1000,\"output_tokens\":1}},\"type\":\"message_start\"}\n\n")
		b.WriteString("event: content_block_start\ndata: {\"content_block\":{\"text\":\"\",\"type\":\"text\"},\"index\":0,\"type\":\"content_block_start\"}\n\n")
		for i := 0; i < n; i++ {
			b.WriteString("event: content_block_delta\ndata: {\"delta\":{\"text\":\"tok \",\"type\":\"text_delta\"},\"index\":0,\"type\":\"content_block_delta\"}\n\n")
		}
		b.WriteString("event: content_block_stop\ndata: {\"index\":0,\"type\":\"content_block_stop\"}\n\n")
		fmt.Fprintf(&b, "event: message_delta\ndata: {\"delta\":{\"stop_reason\":\"end_turn\",\"stop_sequence\":null},\"type\":\"message_delta\",\"usage\":{\"output_tokens\":%d}}\n\n", n)
		b.WriteString("event: message_stop\ndata: {\"type\":\"message_stop\"}\n\n")
		return b.String()
	}
	head := `{"id":"chatcmpl-mock","object":"chat.completion.chunk","created":1,"model":"gpt-small","choices":[{"index":0,"delta":`
	b.WriteString("data: " + head + `{"role":"assistant","content":""},"finish_reason":null}]}` + "\n\n")
	for i := 0; i < n; i++ {
		b.WriteString("data: " + head + `{"content":"tok "},"finish_reason":null}]}` + "\n\n")
	}
	b.WriteString("data: " + head + `{},"finish_reason":"stop"}]}` + "\n\n")
	fmt.Fprintf(&b, "data: {\"id\":\"chatcmpl-mock\",\"object\":\"chat.completion.chunk\",\"created\":1,\"model\":\"gpt-small\",\"choices\":[],\"usage\":{\"prompt_tokens\":1000,\"completion_tokens\":%d,\"total_tokens\":%d}}\n\n", n, 1000+n)
	b.WriteString("data: [DONE]\n\n")
	return b.String()
}

// chargeInput is charge_stream.json's charge_h input (without its handle) with a stream of n chunks.
func chargeInput(cs chargeStream, dialect string, n int) ([]byte, error) {
	in := map[string]json.RawMessage{}
	for k, v := range cs.charge {
		in[k] = v
	}
	text, _ := json.Marshal([]string{streamText(dialect, n)})
	in["stream"] = text
	if dialect == "chat" {
		in["deployment"] = json.RawMessage(`"mockoai/gpt-small"`)
		in["route"] = json.RawMessage(`"cheap"`)
	}
	return json.Marshal(in)
}

// chatRoutedSeed is the corpus's first chat_routed input: a config, a deployment and a request.
func chatRoutedSeed(t testing.TB) map[string]json.RawMessage {
	for _, c := range loadCorpus(t).Calls {
		if c.Cmd != "chat_routed" {
			continue
		}
		var m map[string]json.RawMessage
		if json.Unmarshal([]byte(c.Input), &m) == nil && m["config"] != nil && m["request"] != nil {
			return m
		}
	}
	t.Fatal("no chat_routed input in the corpus")
	return nil
}

// chatRoutedWith is chat_routed to deployment (both dialects read tool-call arguments as JSON)
// with messages.
func chatRoutedWith(seed map[string]json.RawMessage, deployment string, messages []any) ([]byte, error) {
	in := map[string]any{}
	for k, v := range seed {
		in[k] = v
	}
	in["deployment"] = deployment
	in["request"] = map[string]any{"model": "default", "max_tokens": 100, "messages": messages}
	return json.Marshal(in)
}

// toolCallMessages is a conversation whose assistant message calls a tool with arguments.
func toolCallMessages(arguments string) []any {
	return []any{
		map[string]any{"role": "user", "content": "write the file"},
		map[string]any{"role": "assistant", "content": nil, "tool_calls": []any{map[string]any{
			"id": "call_1", "type": "function", "function": map[string]any{"name": "write", "arguments": arguments}}}},
		map[string]any{"role": "tool", "tool_call_id": "call_1", "content": "done"},
	}
}

// argumentShapes are tool-call argument strings that make the core's JSON reader recurse deep.
var argumentShapes = []struct {
	name string
	size int
	text func() string
}{
	{"arrays nested 50,000 deep", 50_000, func() string { return `{"a":` + strings.Repeat("[", 50_000) + strings.Repeat("]", 50_000) + "}" }},
	{"objects nested 50,000 deep", 50_000, func() string { return strings.Repeat(`{"a":`, 50_000) + "1" + strings.Repeat("}", 50_000) }},
	{"one string of 90 KB", 90_000, func() string { return `{"a":"` + strings.Repeat("x", 90_000) + `"}` }},
	{"an array of 200,000 elements", 200_000, func() string { return `{"a":[` + strings.Repeat("0,", 199_999) + "0]}" }},
}

// deepShapes are the cases of the inputs above, appended to TestStackSafety's.
func deepShapes(t testing.TB) []stackCase {
	cs := readChargeStream(t)
	seed := chatRoutedSeed(t)
	var out []stackCase
	for _, n := range []int{700, 1000, 4000, 20000} {
		for _, d := range []string{"chat", "anthropic"} {
			n, d := n, d
			out = append(out, stackCase{cmd: "charge_h", load: cs.load, size: n,
				shape: fmt.Sprintf("stream of %d chunks (%s dialect)", n, d),
				build: func() ([]byte, error) { return chargeInput(cs, d, n) }})
		}
	}
	for _, a := range argumentShapes {
		for _, dep := range []string{"mockoai/gpt-small", "mockanth/claude-big"} {
			a, dep := a, dep
			out = append(out, stackCase{cmd: "chat_routed", size: a.size, shape: "tool_calls[].function.arguments to " + dep + ": " + a.name,
				build: func() ([]byte, error) { return chatRoutedWith(seed, dep, toolCallMessages(a.text())) }})
		}
	}
	// A stream session fed a stream of 20,000 chunks (in 32 KiB pieces, as the gateway reads
	// them), then its report, then the charge of that report with the client's request.
	for _, d := range []string{"chat", "anthropic"} {
		d := d
		out = append(out, stackCase{cmd: "stream_report", size: 20000,
			shape: fmt.Sprintf("report and charge after a stream of 20000 chunks (%s dialect)", d),
			build: func() ([]byte, error) { return json.Marshal(map[string]any{"dialect": d, "n": 20000}) }})
	}
	for _, n := range []int{131_000, 400_000} {
		n := n
		out = append(out, stackCase{cmd: "chat_routed", size: n, shape: fmt.Sprintf("%d messages", n),
			build: func() ([]byte, error) {
				ms := make([]any, n)
				for i := range ms {
					ms[i] = map[string]any{"role": "user", "content": "hi"}
				}
				return chatRoutedWith(seed, "mockoai/gpt-small", ms)
			}})
	}
	return out
}

// streamReportRun is a stream_report case: a routed stream session fed n chunks of a dialect (in
// 32 KiB pieces), its report asked at the end, and the charge of that report with the client's
// request (charge with "request" and "report"): the charge's answer.
func streamReportRun(lib *core.Core, cs chargeStream, spec []byte) (string, error) {
	var p struct {
		Dialect string `json:"dialect"`
		N       int    `json:"n"`
	}
	if err := json.Unmarshal(spec, &p); err != nil {
		return "", err
	}
	var load struct {
		Config  json.RawMessage `json:"config"`
		Billing json.RawMessage `json:"billing"`
	}
	if err := json.Unmarshal([]byte(cs.load), &load); err != nil {
		return "", err
	}
	dep, route := "mockanth/claude-big", "default"
	if p.Dialect == "chat" {
		dep, route = "mockoai/gpt-small", "cheap"
	}
	req := map[string]any{"model": route, "stream": true, "max_tokens": 100000,
		"messages": []any{map[string]any{"role": "user", "content": "count"}}}
	first, _ := json.Marshal(map[string]any{"config": load.Config, "deployment": dep, "request": req, "state": ""})
	s, err := lib.StartStream()
	if err != nil {
		return "", err
	}
	defer s.Close()
	if _, err := s.StepRaw(first); err != nil {
		return "", err
	}
	text := streamText(p.Dialect, p.N)
	for i := 0; i < len(text); i += 32 << 10 {
		line, _ := json.Marshal(map[string]any{"bytes": []byte(text[i:min(i+32<<10, len(text))])})
		if _, err := s.StepRaw(line); err != nil {
			return "", err
		}
	}
	if _, err := s.StepRaw([]byte(`{"end":"clean"}`)); err != nil {
		return "", err
	}
	rep, err := s.Report()
	if err != nil {
		return "", err
	}
	in, _ := json.Marshal(map[string]any{"config": load.Config, "billing": load.Billing, "user": cs.charge["user"],
		"route": route, "deployment": dep, "request": req, "report": rep, "request_id": "stack", "time": cs.charge["time"]})
	return lib.Call("charge", in)
}
