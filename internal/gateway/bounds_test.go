package gateway

import (
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

func TestExternalBounds(t *testing.T) {
	engine, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	ask := func(in object) callBounds {
		t.Helper()
		b, err := bounds(engine, object{"capabilities": object{"context": 1000000, "max_output": 64000}}, in)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	ceiling := callBounds{"hold", [5]int64{1000000, 1000000, 1000000, 64000, 64000}}
	for _, b := range []string{`{"messages":[{"role":"user","content":"привет"}],"max_tokens":40}`, `{"input":"text","max_output_tokens":40}`, `{"input":[{"role":"user","content":[{"type":"input_text","text":"hi"}]}],"max_output_tokens":40}`} {
		i := int64(len(b)) + 512
		want := [5]int64{i, i, i, 40, 40}
		if got := ask(object{"body": b, "overhead": 512}); got != (callBounds{"hold", want}) {
			t.Fatal(got)
		}
		if ask(object{"body": b}) != ceiling {
			t.Fatal("bounds below the ceiling without a contract")
		}
		if v := ask(object{"body": b, "overhead": 512, "held": want}).Verdict; v != "reuse" {
			t.Fatal(v)
		}
		if v := ask(object{"body": b, "overhead": 513, "held": want}).Verdict; v != "conflict" {
			t.Fatal(v)
		}
	}
	for _, b := range []string{`{"input":"a","previous_response_id":"x"}`, `{"input":"a","max_output_tokens":5,"max_tokens":1}`, `{"input":"a","max_output_tokens":0}`, `{"input":"a","tools":[{"type":"lookup"}]}`, `{"messages":[{"role":"user","content":[{"type":"image_url","url":"url"}]}]}`, `{"input":"hi","n":2}`, `{"input":"hi","usage":{"input_tokens":1}}`} {
		if ask(object{"body": b, "overhead": 512}) != ceiling {
			t.Errorf("reduced unsafe request: %s", b)
		}
	}
	for _, m := range []any{nil, object{}, object{"capabilities": object{"context": 1.5, "max_output": 1}}, object{"capabilities": object{"context": 1, "max_output": 0}}} {
		if b, err := bounds(engine, m, object{}); err != nil || b.Verdict != "missing" {
			t.Error(m, b, err)
		}
	}
}

func TestSettleWithoutVerdict(t *testing.T) {
	engine, err := core.Open("lib", "")
	if err != nil {
		t.Fatal(err)
	}
	s, status := &Server{Core: engine}, 404
	c := &call{ns: &state{wallet: &walletClient{}}, intent: &walletRequest{}, dispatched: true, httpStatus: &status}
	if !s.mayRetry(c) {
		t.Error("refused call cannot go on")
	}
	status = -1 // not a status the core reads
	if verdict, reason := s.settle(c, nil); verdict != "review" || reason == "" || s.mayRetry(c) {
		t.Errorf("no verdict: %q %q", verdict, reason)
	}
}
