//go:build cgo

package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"strings"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// baselineCorpora are the corpora the recorded answers are for, in the file's order.
var baselineCorpora = []string{"corpus.json", "corpus_commands.json", "corpus_config.json", "corpus_accounting.json", "corpus_decode_contradiction.json", "corpus_session_contradiction.json"}

// corpusRuns is every answer to one corpus file: each call, each session line (a call whose input
// is a JSON object, sent as the line {"cmd", "input"} of `app session`, numbered among those), each
// registry sequence of corpus_config.json and each stream session, in order. A usage error is
// written as "ERR usage": its text lists the commands, and builds of the core differ in them.
type corpusRuns struct {
	File         string     `json:"file"`
	Calls        []string   `json:"calls"`
	SessionLines []string   `json:"session_lines"`
	Sessions     [][]string `json:"sessions"`
	Streams      [][]string `json:"streams"`
}

// baselineAnswers is testdata/baseline_answers.json: the recorded answers (exec) to the corpora.
type baselineAnswers struct {
	Corpora []corpusRuns `json:"corpora"`
}

// anyCorpus reads the calls, the registry sequences and the stream sessions of any corpus file
// (corpus.json and corpus_commands.json hold streams as line lists, corpus_config.json as named cases).
type anyCorpus struct {
	Calls []struct {
		Cmd   string `json:"cmd"`
		Input string `json:"input"`
	} `json:"calls"`
	Sessions []struct {
		Lines [][2]string `json:"lines"`
	} `json:"sessions"`
	Streams []json.RawMessage `json:"streams"`
}

func readAnyCorpus(t testing.TB, file string) (c anyCorpus, streams [][]string) {
	b, err := os.ReadFile("testdata/" + file)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(b, &c); err != nil {
		t.Fatal(err)
	}
	for _, raw := range c.Streams {
		var lines []string
		if json.Unmarshal(raw, &lines) != nil {
			var named struct {
				Lines []string `json:"lines"`
			}
			if err := json.Unmarshal(raw, &named); err != nil {
				t.Fatal(err)
			}
			lines = named.Lines
		}
		streams = append(streams, lines)
	}
	return c, streams
}

func normUsage(a string) string {
	if strings.Contains(a, "usage: app ") {
		return "ERR usage"
	}
	return a
}

// sessionLineOf is the line of `app session` for a call, and false when its input is not a JSON
// object (such a call has no session line).
func sessionLineOf(cmd, input string) (string, bool) {
	var x map[string]json.RawMessage
	if json.Unmarshal([]byte(input), &x) != nil || x == nil {
		return "", false
	}
	var buf bytes.Buffer
	if err := json.Compact(&buf, []byte(input)); err != nil {
		return "", false
	}
	return `{"cmd":` + quote(cmd) + `,"input":` + buf.String() + `}`, true
}

// sessionAnswers sends lines to a fresh `app session` of app (exec) or to the library's registry
// (lib): what is written for each line, "OUT " and its text.
func sessionAnswers(t testing.TB, k *core.Core, app string, lines []string) []string {
	var outs []string
	if len(lines) == 0 { // a corpus of stream sessions only (corpus_session_contradiction.json)
		return outs
	}
	if k.Mode() == "lib" {
		for _, l := range lines {
			s, err := k.SessionLine([]byte(l))
			if err != nil {
				outs = append(outs, "ERR "+err.Error())
				continue
			}
			outs = append(outs, normUsage("OUT "+s))
		}
		return outs
	}
	x := exec.Command(app, "session")
	x.Stdin = strings.NewReader(strings.Join(lines, "\n") + "\n")
	got, err := x.Output()
	if err != nil {
		t.Fatalf("%s session: %v", app, err)
	}
	ls := strings.SplitAfter(string(got), "\n")
	if ls[len(ls)-1] == "" {
		ls = ls[:len(ls)-1]
	}
	if len(ls) != len(lines) {
		t.Fatalf("%s session: %d lines answered for %d", app, len(ls), len(lines))
	}
	for _, l := range ls {
		outs = append(outs, normUsage("OUT "+l))
	}
	return outs
}

func runsOf(t testing.TB, k *core.Core, app, file string) corpusRuns {
	c, streams := readAnyCorpus(t, file)
	r := corpusRuns{File: file, Calls: []string{}, SessionLines: []string{}, Sessions: [][]string{}, Streams: [][]string{}}
	var lines []string
	for _, call := range c.Calls {
		r.Calls = append(r.Calls, normUsage(answer(k, call.Cmd, call.Input)))
		if l, ok := sessionLineOf(call.Cmd, call.Input); ok {
			lines = append(lines, l)
		}
	}
	r.SessionLines = sessionAnswers(t, k, app, lines)
	for _, s := range c.Sessions {
		outs := []string{}
		for _, l := range s.Lines {
			outs = append(outs, normUsage(answer(k, l[0], l[1])))
		}
		r.Sessions = append(r.Sessions, outs)
	}
	for _, lines := range streams {
		outs := []string{}
		for _, o := range session(k, lines) {
			outs = append(outs, normUsage(o))
		}
		r.Streams = append(r.Streams, outs)
	}
	return r
}

// runNames lists every run of r with its answer: "<file> call <i>", "<file> session line <i>",
// "<file> session <i>", "<file> stream <i>".
func runNames(r corpusRuns) (names []string, answers map[string]string) {
	answers = map[string]string{}
	add := func(kind string, xs []string) {
		for i, a := range xs {
			n := fmt.Sprintf("%s %s %d", r.File, kind, i)
			names = append(names, n)
			answers[n] = a
		}
	}
	add("call", r.Calls)
	add("session line", r.SessionLines)
	joined := func(xss [][]string) (out []string) {
		for _, xs := range xss {
			out = append(out, strings.Join(xs, "\x00"))
		}
		return out
	}
	add("session", joined(r.Sessions))
	add("stream", joined(r.Streams))
	return names, answers
}

func short(s string) string {
	s = strings.ReplaceAll(s, "\x00", " | ")
	if len(s) > 160 {
		return s[:160] + "..."
	}
	return s
}

// TestCorpusBaseline: every run of the six corpora (each call, each session line, each registry
// sequence and each stream session) answers byte for byte as recorded in
// testdata/baseline_answers.json, through exec and through lib. After a change of the core that is
// meant to change answers, look at every difference, then record them again:
//
//	PROVANT_BASELINE_APP=$PWD/core/app go test -run TestCorpusBaseline ./internal/core/
func TestCorpusBaseline(t *testing.T) {
	if from := os.Getenv("PROVANT_BASELINE_APP"); from != "" {
		k, err := core.Open("exec", from)
		if err != nil {
			t.Fatal(err)
		}
		var p baselineAnswers
		for _, f := range baselineCorpora {
			p.Corpora = append(p.Corpora, runsOf(t, k, from, f))
		}
		b, _ := json.MarshalIndent(p, "", " ")
		if err := os.WriteFile("testdata/baseline_answers.json", append(b, '\n'), 0o644); err != nil {
			t.Fatal(err)
		}
		t.Skip("wrote testdata/baseline_answers.json from " + from)
	}
	b, err := os.ReadFile("testdata/baseline_answers.json")
	if err != nil {
		t.Fatal(err)
	}
	var want baselineAnswers
	if err := json.Unmarshal(b, &want); err != nil {
		t.Fatal(err)
	}
	if len(want.Corpora) != len(baselineCorpora) {
		t.Fatalf("baseline_answers.json holds %d corpora; want %d", len(want.Corpora), len(baselineCorpora))
	}
	ex, lib := backends(t)
	app := appPath(t)
	total := 0
	for _, k := range []*core.Core{ex, lib} {
		total = 0
		for i, f := range baselineCorpora {
			if want.Corpora[i].File != f {
				t.Fatalf("baseline_answers.json corpus %d is %s, want %s", i, want.Corpora[i].File, f)
			}
			wantNames, wantAns := runNames(want.Corpora[i])
			gotNames, gotAns := runNames(runsOf(t, k, app, f))
			if len(gotNames) != len(wantNames) {
				t.Fatalf("%s: %s has %d runs, %d in the recorded answers", k.Mode(), f, len(gotNames), len(wantNames))
			}
			total += len(gotNames)
			for _, n := range wantNames {
				if gotAns[n] != wantAns[n] {
					t.Errorf("%s: %s answers otherwise than recorded\ngot:      %q\nrecorded: %q", k.Mode(), n, short(gotAns[n]), short(wantAns[n]))
				}
			}
		}
	}
	if !t.Failed() {
		t.Logf("PASS %d runs of %s answer as recorded, in exec and lib", total, strings.Join(baselineCorpora, ", "))
	}
}
