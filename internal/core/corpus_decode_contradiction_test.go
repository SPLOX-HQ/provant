//go:build cgo

package core_test

import (
	"strings"
	"testing"
)

// malformedStream is the error the core answers for a stream whose shown deltas contradict its
// closing event.
const malformedStream = "a stream whose events do not add up as they arrive"

// TestCorpusDecodeContradiction runs testdata/corpus_decode_contradiction.json
// (testdata/gen_corpus_decode_contradiction.py). decodeStream (the one-shot reply_routed of a whole
// stream) refuses, with the malformed error, an OpenAI Responses stream whose tool-call argument
// deltas {"a":1} response.completed closes with {"a":2}, and one whose text deltas "Hello" it closes
// as "Goodbye"; the same streams without the contradiction decode. Every call's answer is the case's
// want, in exec and in lib, byte for byte (so exec == lib), and shows the case's property. So do the
// stream sessions of the contradicting tool-call stream, which ends with the malformed error event,
// and of the agreeing one, which completes.
func TestCorpusDecodeContradiction(t *testing.T) {
	c := readCases(t, "testdata/corpus_decode_contradiction.json")
	ex, lib := backends(t)
	refused, decoded := 0, 0
	for _, call := range c.Calls {
		if ok, miss := shows(call.Want, call.Check); !ok {
			t.Fatalf("%s: the wanted answer does not show %q", call.Name, miss)
		}
		if strings.Contains(call.Want, malformedStream) {
			refused++
		} else {
			decoded++
		}
		for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
			if got := answer(k.c, call.Cmd, call.Input); got != call.Want {
				t.Errorf("%s (%s) in %s:\n got: %q\nwant: %q", call.Name, call.Why, k.name, got, call.Want)
			}
		}
	}
	if refused != 2 || decoded != 2 {
		t.Errorf("corpus_decode_contradiction.json: %d contradicting streams refused and %d agreeing ones decoded; want 2 and 2", refused, decoded)
	}
	for _, s := range c.Streams {
		if ok, miss := shows(s.Want, s.Check); !ok {
			t.Fatalf("%s: the wanted answer does not show %q", s.Name, miss)
		}
		for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
			got := ""
			for _, o := range session(k.c, s.Lines) {
				got += strings.TrimPrefix(o, "OUT ")
			}
			if got != s.Want {
				t.Errorf("%s (%s) in %s:\n got: %q\nwant: %q", s.Name, s.Why, k.name, got, s.Want)
			}
		}
	}
	if !t.Failed() {
		t.Logf("PASS %d calls (the tool-call argument contradiction and the text one, both refused with %q; 2 agreeing streams decoded) and %d stream sessions (the agreeing one completes; the contradicting one ends with the malformed error event), in exec and lib",
			len(c.Calls), malformedStream, len(c.Streams))
	}
}
