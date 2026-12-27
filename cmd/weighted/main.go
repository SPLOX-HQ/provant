// Command weighted checks the weighted choice of a build of the core, through route_h: a route over
// three deployments with weights 1, 1, 1 is asked N times (default 300 000) with random numbers
// spread evenly over [0, 2^32), once with no attempt and once after the third deployment failed with
// rate_limited (a class in the route's "on" list), and the picks are counted per deployment. With
// -check it exits 1 unless the shares are thirds, and halves after the failure, within ±0.5%.
//
//	go run ./cmd/weighted -app core/app -check   # this repository's core (make weighted)
//	go run ./cmd/weighted -app PATH_OF_AN_APP    # another build of the core's app
//
// It talks to `app session` (one JSON command a line), so it runs against any build of the core that
// has the session mode, without linking it.
package main

import (
	"bufio"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"log"
	"os"
	"os/exec"
	"sort"
	"strings"
)

const config = `{"version": 1,
 "providers": {"p": {"module": "chat/none/never", "url": "http://127.0.0.1:9/v1", "key": "mock"}},
 "models": {"m": {"capabilities": {"tools": true, "vision": true, "reasoning": true, "context": 1000000, "max_output": 64000},
                  "efforts": {"low": "low", "medium": "medium", "high": "high"},
                  "price": {"in": 0.1, "out": 0.4, "cache_read": 0.01, "cache_write": 0.1}}},
 "deployments": [{"model": "m", "provider": "p", "name": "d0", "issuer": "issuer-a"},
                 {"model": "m", "provider": "p", "name": "d1", "issuer": "issuer-a"},
                 {"model": "m", "provider": "p", "name": "d2", "issuer": "issuer-a"}],
 "routes": {"w": {"strategy": {"weighted": [{"weight": 1, "then": {"deployment": "p/d0"}},
                                           {"weight": 1, "then": {"deployment": "p/d1"}},
                                           {"weight": 1, "then": {"deployment": "p/d2"}}]},
                  "on": ["rate_limited", "overloaded"]}},
 "health": {"allowed_fails": 3, "cooldown_seconds": 60},
 "keys": {"k": {"routes": ["w"]}}}`

func main() {
	app := flag.String("app", "core/app", "the core's app binary")
	n := flag.Int("n", 300000, "random numbers per scenario")
	want := flag.Bool("check", false, "exit 1 unless the split is thirds, and halves after the failure, within ±0.5%")
	flag.Parse()

	cmd := exec.Command(*app, "session")
	stdin, err := cmd.StdinPipe()
	if err != nil {
		log.Fatal(err)
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		log.Fatal(err)
	}
	cmd.Stderr = os.Stderr
	if err := cmd.Start(); err != nil {
		log.Fatal(err)
	}
	w := bufio.NewWriterSize(stdin, 1<<20)
	r := bufio.NewReaderSize(stdout, 1<<20)
	call := func(name string, input any) string {
		b, _ := json.Marshal(map[string]any{"cmd": name, "input": input})
		w.Write(b)
		w.WriteByte('\n')
		w.Flush()
		line, err := r.ReadString('\n')
		if err != nil && err != io.EOF {
			log.Fatal(err)
		}
		// The session answers each line as a JSON string holding the answer (or the answer itself).
		var s string
		if json.Unmarshal([]byte(line), &s) == nil {
			return s
		}
		return strings.TrimSpace(line)
	}

	var load struct {
		Loaded *struct {
			Handle int64 `json:"handle"`
		} `json:"loaded"`
	}
	out := call("load", map[string]any{"config": json.RawMessage(config), "billing": json.RawMessage(`{"unit": "usd", "plans": {"p": {}}, "users": {}}`)})
	if err := json.Unmarshal([]byte(out), &load); err != nil || load.Loaded == nil {
		log.Fatalf("load: %s", out)
	}
	request := map[string]any{"model": "w", "max_tokens": 10, "messages": []any{map[string]any{"role": "user", "content": "hi"}}}
	scenarios := []struct {
		name     string
		attempts []any
		want     map[string]float64
	}{
		{"no failure", []any{}, map[string]float64{"p/d0": 1.0 / 3, "p/d1": 1.0 / 3, "p/d2": 1.0 / 3}},
		{"p/d2 failed with rate_limited", []any{map[string]any{"deployment": "p/d2", "class": "rate_limited", "message": "429"}},
			map[string]float64{"p/d0": 0.5, "p/d1": 0.5}},
	}
	ok := true
	fmt.Printf("app: %s, %d random numbers per scenario, weights 1, 1, 1\n", *app, *n)
	for _, sc := range scenarios {
		counts := map[string]int{}
		for i := 0; i < *n; i++ {
			random := uint64(i) * (1 << 32) / uint64(*n)
			out := call("route_h", map[string]any{"handle": load.Loaded.Handle, "secret": "s", "key": "k",
				"request": request, "now": 1796086800, "random": random, "attempts": sc.attempts, "health": []any{}})
			counts[pick(out)]++
		}
		fmt.Printf("\n%s:\n| deployment | picks | share | expected |\n|---|---:|---:|---:|\n", sc.name)
		keys := []string{}
		for k := range counts {
			keys = append(keys, k)
		}
		for k := range sc.want {
			if _, in := counts[k]; !in {
				keys = append(keys, k)
			}
		}
		sort.Strings(keys)
		for _, k := range keys {
			share := float64(counts[k]) / float64(*n)
			fmt.Printf("| %s | %d | %.4f%% | %.4f%% |\n", k, counts[k], 100*share, 100*sc.want[k])
			if d := share - sc.want[k]; d > 0.005 || d < -0.005 {
				ok = false
			}
		}
	}
	stdin.Close()
	cmd.Wait()
	if *want && !ok {
		fmt.Println("\nFAIL: a share is more than 0.5% off its expected value")
		os.Exit(1)
	}
}

// pick is the deployment a route answer sends to: the answer is a line "send <deployment> ..."
// or, after a failed attempt, "next <failed deployment> <deployment> ..." (or "fail <status> ..."
// when it sends nowhere, counted under that word and status).
func pick(out string) string {
	f := strings.Fields(out)
	switch {
	case len(f) >= 2 && f[0] == "send":
		return f[1]
	case len(f) >= 3 && f[0] == "next":
		return f[2]
	case len(f) >= 2:
		return "(" + f[0] + " " + f[1] + ")"
	}
	return "(empty)"
}
