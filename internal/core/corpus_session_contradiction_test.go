//go:build cgo

package core_test

import (
	"encoding/json"
	"os"
	"strings"
	"testing"
)

// corpusContradiction is testdata/corpus_session_contradiction.json
// (testdata/gen_corpus_session_contradiction.py): stream sessions, each with the answer core/app
// gives, the property it shows, and whether the stream contradicts its close.
type corpusContradiction struct {
	Streams []struct {
		Name        string   `json:"name"`
		Why         string   `json:"why"`
		Lines       []string `json:"lines"`
		Want        string   `json:"want"`
		Check       []string `json:"check"`
		Contradicts bool     `json:"contradicts"`
	} `json:"streams"`
}

// TestCorpusSessionContradiction runs testdata/corpus_session_contradiction.json. A stream session
// (stream_start/stream_step, the path the gateway streams every request through) reads back at its
// closing step what it forwarded: an OpenAI Responses stream whose tool-call argument deltas
// {"a":1} response.completed closes with {"a":2} (fed whole, and one event per feed), and one whose
// text deltas "Hello" it closes as "Goodbye", answer the malformed error event instead of the
// completed event, with no fallback, phase interrupted (SessionReadsBack, SessionContradicts). The
// session completes when the deltas agree with the close but for white space in the JSON ({"a": 1}
// and {"a":1}) and when only reasoning differs (SessionAgrees), and so do sessions of chat,
// Anthropic and Gemini streams. Every answer is the case's want, in exec and in lib, byte for byte
// (so exec == lib), and shows the case's property.
func TestCorpusSessionContradiction(t *testing.T) {
	b, err := os.ReadFile("testdata/corpus_session_contradiction.json")
	if err != nil {
		t.Fatal(err)
	}
	var c corpusContradiction
	if err := json.Unmarshal(b, &c); err != nil {
		t.Fatal(err)
	}
	ex, lib := backends(t)
	refused, agreed := 0, 0
	for _, s := range c.Streams {
		if ok, miss := shows(s.Want, s.Check); !ok {
			t.Fatalf("%s: the wanted answer does not show %q", s.Name, miss)
		}
		if s.Contradicts != strings.Contains(s.Want, malformedStream) {
			t.Fatalf("%s: contradicts is %v, but the answer %s the malformed error", s.Name, s.Contradicts,
				map[bool]string{true: "holds", false: "does not hold"}[!s.Contradicts])
		}
		if s.Contradicts {
			refused++
		} else {
			agreed++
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
	if refused != 3 || agreed != 5 {
		t.Errorf("corpus_session_contradiction.json: %d contradicting sessions end with the malformed error and %d complete; want 3 and 5", refused, agreed)
	}
	if !t.Failed() {
		t.Logf("PASS %d stream sessions in exec and lib: 3 Responses streams that contradict their close (arguments whole and per event, text) end with the malformed error event (%q), no fallback, phase interrupted; 2 that agree (white space in the arguments, reasoning differing) and the chat, Anthropic and Gemini sessions complete",
			len(c.Streams), malformedStream)
	}
}
