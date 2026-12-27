//go:build cgo

package core_test

import (
	"encoding/json"
	"os"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

type coreT struct {
	name string
	c    *core.Core
}

// corpusConfig is testdata/corpus_config.json (testdata/gen_corpus_config.py): one case per
// behaviour, each with the answer core/app gives, read and checked when it was written.
type corpusConfig struct {
	Calls []struct {
		Name  string `json:"name"`
		Why   string `json:"why"`
		Cmd   string `json:"cmd"`
		Input string `json:"input"`
		Want  string `json:"want"`
		Check string `json:"check"`
	} `json:"calls"`
	Sessions []struct {
		Name  string      `json:"name"`
		Lines [][2]string `json:"lines"`
		Want  []string    `json:"want"`
	} `json:"sessions"`
	Streams []struct {
		Name  string   `json:"name"`
		Lines []string `json:"lines"`
		Want  string   `json:"want"`
	} `json:"streams"`
}

// TestCorpusConfig: every case of corpus_config.json answers its want (which holds the behaviour
// named in its check), in exec and in lib, byte for byte: sorted strategy members read by name, an
// unknown member refused by name, duplicate members refused in load, a missing or bad handle a
// usage_error, convert with den 0 refused, meter_value digits only, charge's usage counts outside
// 0..2^53 usage_invalid (2^53 - 1 charged), 1e99999 in tool-call arguments passed through.
func TestCorpusConfig(t *testing.T) {
	b, err := os.ReadFile("testdata/corpus_config.json")
	if err != nil {
		t.Fatal(err)
	}
	var c corpusConfig
	if err := json.Unmarshal(b, &c); err != nil {
		t.Fatal(err)
	}
	ex, lib := backends(t)
	for _, call := range c.Calls {
		if call.Check != "" && !strings.Contains(call.Want, call.Check) {
			t.Fatalf("%s: the wanted answer does not hold %q", call.Name, call.Check)
		}
		for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
			if got := answer(k.c, call.Cmd, call.Input); got != call.Want {
				t.Errorf("%s (%s) in %s:\n got: %q\nwant: %q", call.Name, call.Why, k.name, got, call.Want)
			}
		}
	}
	for _, s := range c.Sessions {
		for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
			for i, l := range s.Lines {
				if got := answer(k.c, l[0], l[1]); got != s.Want[i] {
					t.Errorf("%s line %d (%s %s) in %s:\n got: %q\nwant: %q", s.Name, i, l[0], l[1], k.name, got, s.Want[i])
				}
			}
		}
	}
	for _, s := range c.Streams {
		for _, k := range []*coreT{{"exec", ex}, {"lib", lib}} {
			outs := session(k.c, s.Lines)
			got := ""
			for _, o := range outs {
				got += strings.TrimPrefix(o, "OUT ")
			}
			if got != s.Want {
				t.Errorf("%s in %s:\n got: %q\nwant: %q", s.Name, k.name, got, s.Want)
			}
		}
	}
	if !t.Failed() {
		t.Logf("PASS %d calls, %d registry sequences and %d stream sessions of corpus_config.json answer as wanted in exec and lib",
			len(c.Calls), len(c.Sessions), len(c.Streams))
	}
}
