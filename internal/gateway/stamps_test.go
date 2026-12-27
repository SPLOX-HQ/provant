package gateway_test

import (
	"bufio"
	"encoding/json"
	"fmt"
	"strings"
	"testing"
)

// The reply stamps: the gateway gives the core its own request id and the time it received the
// request, so every reply the core writes has the id chatcmpl-<X-Request-Id> (for a Responses client
// resp_<X-Request-Id>, and the item ids made from it), and created (or created_at) is that unix
// second, on every chunk and every Responses event of a stream; no two requests share an id. A
// Responses target's pass-through answer keeps the provider's own id. Usage to the client has
// OpenAI's meaning: cache reads and writes in prompt_tokens (cached_tokens the reads), reasoning in
// completion_tokens (reasoning_tokens), total = prompt + completion; the ledger's token columns are
// the provider's.

// stampsOf posts a request and answers the ids and created values its answer carries: of the
// body, or of every chunk and event of a stream (with the usage objects seen).
func (e *env) stampsOf(path string, body map[string]any) (rid string, ids, created []string, usage []map[string]any) {
	e.t.Helper()
	hr := e.post(path, body, map[string]string{"Authorization": "Bearer " + appKey})
	defer hr.Body.Close()
	rid = hr.Header.Get("X-Request-Id")
	if hr.StatusCode != 200 {
		e.t.Fatalf("%s %v: %d", path, body["model"], hr.StatusCode)
	}
	var objs []map[string]any
	if body["stream"] == true {
		sc := bufio.NewScanner(hr.Body)
		sc.Buffer(make([]byte, 1<<20), 1<<24)
		for sc.Scan() {
			d, ok := strings.CutPrefix(sc.Text(), "data: ")
			var o map[string]any
			if ok && json.Unmarshal([]byte(d), &o) == nil {
				objs = append(objs, o)
			}
		}
	} else {
		var o map[string]any
		json.NewDecoder(hr.Body).Decode(&o)
		objs = append(objs, o)
	}
	for _, o := range objs {
		if r, ok := o["response"].(map[string]any); ok { // a Responses event carrying the response
			o = r
		}
		if id, ok := o["id"].(string); ok {
			ids = append(ids, id)
		}
		for _, k := range []string{"created", "created_at"} {
			if v, ok := o[k].(float64); ok {
				created = append(created, fmt.Sprint(int64(v)))
			}
		}
		if it, ok := o["item"].(map[string]any); ok { // output_item.added / done
			if id, ok := it["id"].(string); ok {
				ids = append(ids, "item:"+id)
			}
		}
		if out, ok := o["output"].([]any); ok {
			for _, x := range out {
				if id, ok := x.(map[string]any)["id"].(string); ok {
					ids = append(ids, "item:"+id)
				}
			}
		}
		if u, ok := o["usage"].(map[string]any); ok {
			usage = append(usage, u)
		}
	}
	return rid, ids, created, usage
}

// TestReplyStamps: chatcmpl-<id> / resp_<id> and created = the gateway's clock, for Anthropic,
// Gemini and OpenAI-chat targets, chat and Responses clients, stream and non-stream; no two requests
// share an id; a Responses target passed through keeps the provider's id.
func TestReplyStamps(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "st", "plan": "pro"}, 201)
	seen := map[string]string{}
	for _, route := range []string{"oai", "anth", "gem"} {
		for _, path := range []string{"/v1/chat/completions", "/v1/responses"} {
			for _, stream := range []bool{false, true} {
				e.clock.Add(7) // a new second for each request: created must be this one
				now := fmt.Sprint(e.clock.Load())
				var body map[string]any
				if path == "/v1/responses" {
					body = respBody(route, "hello", map[string]any{"user": "st", "stream": stream})
				} else {
					body = chatBody(route, "hello", map[string]any{"user": "st", "stream": stream})
				}
				rid, ids, created, _ := e.stampsOf(path, body)
				what := fmt.Sprintf("%s %s stream=%v", route, path, stream)
				want := "chatcmpl-" + rid
				if path == "/v1/responses" {
					want = "resp_" + rid
				}
				if rid == "" || len(ids) == 0 || len(created) == 0 {
					t.Fatalf("%s: request id %q, ids %v, created %v", what, rid, ids, created)
				}
				for _, id := range ids {
					if id != want && !(strings.HasPrefix(id, "item:"+want+"_")) {
						t.Fatalf("%s: id %q, want %q (or items %s_<n>): all %v", what, id, want, want, ids)
					}
				}
				for _, c := range created {
					if c != now {
						t.Fatalf("%s: created %s, want the gateway's clock %s", what, c, now)
					}
				}
				if prev, dup := seen[want]; dup {
					t.Fatalf("%s: id %s already given to %s", what, want, prev)
				}
				seen[want] = what
				t.Logf("PASS %s: %d ids all %s (items %s_<n>), created %s = the gateway's clock on all %d", what, len(ids), want, want, now, len(created))
			}
		}
	}
	for _, stream := range []bool{false, true} {
		_, ids, _, _ := e.stampsOf("/v1/responses", respBody("resp", "hello", map[string]any{"user": "st", "stream": stream}))
		if len(ids) == 0 || ids[0] != "resp_mock" {
			t.Fatalf("pass-through stream=%v: ids %v, want the provider's resp_mock", stream, ids)
		}
		t.Logf("PASS a Responses target passed through (stream=%v) keeps the provider's id %s", stream, ids[0])
	}
}

// TestUsageOpenAIMeaning: Anthropic with cache reads and writes: prompt_tokens includes both,
// cached_tokens = the reads; Gemini with thoughts: completion_tokens includes them,
// reasoning_tokens = the thoughts; total = prompt + completion; in non-stream replies, stream usage
// chunks and Responses answers. The ledger's token columns stay the provider's.
func TestUsageOpenAIMeaning(t *testing.T) {
	e := setupWith(t, "testdata/streams.json")
	e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": "uo", "plan": "pro"}, 201)
	num := func(m map[string]any, path string) int64 {
		var v any = m
		for _, k := range strings.Split(path, ".") {
			mm, _ := v.(map[string]any)
			v = mm[k]
		}
		f, _ := v.(float64)
		return int64(f)
	}
	type want struct{ prompt, completion, cached, reasoning int64 }
	for _, c := range []struct {
		route, text string
		w           want
		ledger      string // input/cache_read/cache_write/output/reasoning
	}{
		{"anth", "hello cache:300/40", want{1340, 50, 300, 0}, "1000/300/40/50/0"},
		{"gem", "hello thoughts:30", want{1000, 80, 0, 30}, "1000/0/0/50/30"},
	} {
		for _, path := range []string{"/v1/chat/completions", "/v1/responses"} {
			for _, stream := range []bool{false, true} {
				var body map[string]any
				if path == "/v1/responses" {
					body = respBody(c.route, c.text, map[string]any{"user": "uo", "stream": stream})
				} else {
					body = chatBody(c.route, c.text, map[string]any{"user": "uo", "stream": stream})
					if stream {
						body["stream_options"] = map[string]any{"include_usage": true}
					}
				}
				rid, _, _, usage := e.stampsOf(path, body)
				what := fmt.Sprintf("%s %s stream=%v", c.route, path, stream)
				if len(usage) != 1 {
					t.Fatalf("%s: %d usage objects, want 1", what, len(usage))
				}
				u := usage[0]
				var got want
				var total int64
				if path == "/v1/responses" {
					got = want{num(u, "input_tokens"), num(u, "output_tokens"), num(u, "input_tokens_details.cached_tokens"),
						num(u, "output_tokens_details.reasoning_tokens")}
				} else {
					got = want{num(u, "prompt_tokens"), num(u, "completion_tokens"), num(u, "prompt_tokens_details.cached_tokens"),
						num(u, "completion_tokens_details.reasoning_tokens")}
				}
				total = num(u, "total_tokens")
				if got != c.w || total != got.prompt+got.completion {
					t.Fatalf("%s: usage %v (total %d), want %+v and total = prompt + completion", what, u, total, c.w)
				}
				rec := e.mustAdmin("GET", "/v1/admin/ledger/"+rid, nil, 200).Body
				tk, _ := rec["metered"].(map[string]any)["tokens"].(map[string]any)
				l := fmt.Sprintf("%v/%v/%v/%v/%v", tk["input"], tk["cache_read"], tk["cache_write"], tk["output"], tk["reasoning"])
				if l != c.ledger {
					t.Fatalf("%s: ledger tokens %s, want the provider's %s", what, l, c.ledger)
				}
				t.Logf("PASS %s: usage %v in OpenAI's meaning; ledger tokens %s (the provider's)", what, u, l)
			}
		}
	}
}
