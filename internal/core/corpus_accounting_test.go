//go:build cgo

package core_test

import (
	"encoding/json"
	"os"
	"strings"
	"testing"
)

// corpusAccounting is testdata/corpus_accounting.json (testdata/gen_corpus_accounting.py): one case
// per behaviour, each with the answer core/app gives and the property that answer shows ("+text":
// the answer holds it, "-text": it does not).
type corpusAccounting struct {
	Calls []struct {
		Name  string   `json:"name"`
		Why   string   `json:"why"`
		Cmd   string   `json:"cmd"`
		Input string   `json:"input"`
		Want  string   `json:"want"`
		Check []string `json:"check"`
	} `json:"calls"`
	Streams []struct {
		Name  string   `json:"name"`
		Why   string   `json:"why"`
		Lines []string `json:"lines"`
		Want  string   `json:"want"`
		Check []string `json:"check"`
	} `json:"streams"`
}

func readCorpusAccounting(t testing.TB) corpusAccounting {
	return readCases(t, "testdata/corpus_accounting.json")
}

// readCases reads a corpus of named cases (corpus_accounting.json, corpus_decode_contradiction.json):
// calls and stream sessions, each with its wanted answer and the property it shows.
func readCases(t testing.TB, path string) corpusAccounting {
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	var c corpusAccounting
	if err := json.Unmarshal(b, &c); err != nil {
		t.Fatal(err)
	}
	return c
}

// shows is whether answer holds every "+text" of check and none of its "-text".
func shows(answer string, check []string) (bool, string) {
	for _, c := range check {
		switch {
		case strings.HasPrefix(c, "+") && !strings.Contains(answer, c[1:]):
			return false, c
		case strings.HasPrefix(c, "-") && strings.Contains(answer, c[1:]):
			return false, c
		}
	}
	return true, ""
}

// TestCorpusAccounting: every case of corpus_accounting.json answers its want, in exec and in lib,
// byte for byte, and the answer shows the case's property: report lines in each phase (streaming,
// completed, interrupted, failed) mid-stream and after each end; charge with the client's request
// (reported; input, output and both sides estimated; the max_tokens cap; bytes_per_token 2 against
// 4; noAnswer for the provider's error and for a stream that failed before content; a whole body
// without usage); bytes_per_token 0 and den 0 refused at load; members passed, translated and
// refused per module, n 2 refused, values that ask nothing passed; Anthropic cache and Gemini
// thoughts usage in OpenAI's meaning; reply stamps chatcmpl-<id> and resp_<id>.
func TestCorpusAccounting(t *testing.T) {
	c := readCorpusAccounting(t)
	ex, lib := backends(t)
	phases := map[string]bool{}
	for _, call := range c.Calls {
		if ok, miss := shows(call.Want, call.Check); !ok {
			t.Fatalf("%s: the wanted answer does not show %q", call.Name, miss)
		}
		for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
			if got := answer(k.c, call.Cmd, call.Input); got != call.Want {
				t.Errorf("%s (%s) in %s:\n got: %q\nwant: %q", call.Name, call.Why, k.name, got, call.Want)
			}
		}
	}
	for _, s := range c.Streams {
		if ok, miss := shows(s.Want, s.Check); !ok {
			t.Fatalf("%s: the wanted answer does not show %q", s.Name, miss)
		}
		for _, p := range []string{"streaming", "completed", "interrupted", "failed"} {
			if strings.Contains(s.Want, `"phase":"`+p+`"`) {
				phases[p] = true
			}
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
	if len(phases) != 4 {
		t.Errorf("report lines cover the phases %v; want streaming, completed, interrupted and failed", phases)
	}
	if !t.Failed() {
		t.Logf("PASS %d calls and %d stream sessions (report lines in every phase) of corpus_accounting.json answer as wanted, with their property, in exec and lib",
			len(c.Calls), len(c.Streams))
	}
}
