//go:build cgo

package core_test

import (
	"encoding/json"
	"strings"
	"testing"
	"time"
)

// TestLongConversationCloses: the end of a stream seals the whole conversation once, with the same
// hash the start took, so it costs no more than the start, for a client of either protocol.
func TestLongConversationCloses(t *testing.T) {
	_, lib := backends(t)
	closed := map[string]int{}
	for i, lines := range loadCorpus(t).Streams {
		var first map[string]any
		if json.Unmarshal([]byte(lines[0]), &first) != nil || first["config"] == nil {
			continue
		}
		client, _ := first["client"].(string)
		request, _ := first["request"].(map[string]any)
		messages, _ := request["messages"].([]any)
		if closed[client] == 3 || len(messages) == 0 {
			continue
		}
		cfg, _ := json.Marshal(first["config"])
		h, err := lib.Load(cfg, nil, nil)
		if err != nil {
			t.Fatal(err)
		}
		delete(first, "config")
		request["messages"] = append([]any{map[string]any{"role": "user", "content": strings.Repeat("The quick brown fox. ", 25_000)},
			map[string]any{"role": "assistant", "content": "Yes."}}, messages...)
		at := time.Now()
		s, out, err := h.StartStream(first)
		opening := time.Since(at)
		if err != nil {
			t.Fatal(err)
		}
		var last time.Duration
		for _, l := range lines[1:] {
			at = time.Now()
			if out, err = s.StepRaw([]byte(l)); err != nil {
				break
			}
			last = max(last, time.Since(at))
		}
		s.Close()
		h.Retire()
		if err != nil || !strings.Contains(out, "stop") && !strings.Contains(out, "response.completed") {
			continue // it ends otherwise: nothing is sealed
		}
		closed[client]++
		t.Logf("stream %d, client %q: opened in %v, its longest step %v", i, client, opening, last)
		if last > 3*opening+50*time.Millisecond {
			t.Errorf("stream %d, client %q: a step of %v on a conversation read in %v", i, client, last, opening)
		}
	}
	if closed["responses"] == 0 || closed[""] == 0 {
		t.Fatalf("no stream of both protocols closed: %v", closed)
	}
}
