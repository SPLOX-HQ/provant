package gateway_test

import (
	"bufio"
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"log/slog"
	"net/http"
	"os"
	"runtime"
	"runtime/debug"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
)

// TestRSSWarmup explains the soak's RSS warm-up with an in-process run: the gateway (in this
// process, the core through the library, the mock upstream, the test database) under a steady
// mix of chat requests (non-stream and stream) for PROVANT_RSS_WARMUP_SECS seconds (skipped when
// unset), with the process's memory sampled every 30 s and split by owner:
//
//   - Go: the runtime's heap in use and from the OS, and Go's resident footprint (Sys less
//     HeapReleased);
//   - Lean: the resident part of mimalloc's arenas (the Lean runtime's allocator, with a heap per
//     OS thread that has called the core);
//   - other anonymous memory: glibc's malloc arenas (one per thread that mallocs, up to 8 per
//     CPU; SQLite's page cache) and OS thread stacks;
//   - threads: OS threads (each cgo-calling one brings its own Lean heap and malloc arena).
//
// It fails only when the RSS slope over the last half of the run exceeds 1 MiB a minute.
func TestRSSWarmup(t *testing.T) {
	secs := envint.Get("PROVANT_RSS_WARMUP_SECS", 0, 1)
	if secs == 0 {
		t.Skip("set PROVANT_RSS_WARMUP_SECS=<seconds> for the in-process memory warm-up run")
	}
	rate := envint.Get("PROVANT_RSS_WARMUP_RATE", 300, 1)
	e := setup(t)
	// 200 users on the pro plan; request logs off (300 lines a second would be the test's output).
	for i := 0; i < 200; i++ {
		e.mustAdmin("POST", "/v1/admin/users", map[string]any{"id": fmt.Sprintf("warm-%03d", i), "plan": "pro"}, 201)
	}
	logTo(t, slog.NewTextHandler(io.Discard, nil))
	type sample struct {
		t                                          int
		rss, anon, goArena, lean, other, heapStack float64
		heapInuse, heapSys, goResident             float64
		threads, goroutines                        int
		requests                                   int64
	}
	var samples []sample
	var requests, failures atomic.Int64
	stop := make(chan struct{})
	var wg sync.WaitGroup
	client := &http.Client{Transport: &http.Transport{MaxIdleConnsPerHost: 256}}
	tick := time.NewTicker(time.Second / time.Duration(rate))
	defer tick.Stop()
	sem := make(chan struct{}, 256)
	wg.Add(1)
	go func() {
		defer wg.Done()
		for i := 0; ; i++ {
			select {
			case <-stop:
				return
			case <-tick.C:
			}
			sem <- struct{}{}
			wg.Add(1)
			go func(i int) {
				defer wg.Done()
				defer func() { <-sem }()
				stream := i%4 == 0
				extra := map[string]any{"user": fmt.Sprintf("warm-%03d", i%200)}
				if stream {
					extra["stream"] = true
				}
				b, _ := json.Marshal(chatBody([]string{"cheap", "default"}[i%2], fmt.Sprintf("tokens:%d hello %d", 100+i%900, i), extra))
				req, _ := http.NewRequest("POST", e.gw.URL+"/v1/chat/completions", bytes.NewReader(b))
				req.Header.Set("Authorization", "Bearer "+appKey)
				req.Header.Set("content-type", "application/json")
				resp, err := client.Do(req)
				if err != nil {
					failures.Add(1)
					return
				}
				io.Copy(io.Discard, resp.Body)
				resp.Body.Close()
				if resp.StatusCode != 200 && resp.StatusCode != 402 { // 402: a pro limit reached
					failures.Add(1)
				}
				requests.Add(1)
			}(i)
		}
	}()
	start := time.Now()
	take := func() {
		var m runtime.MemStats
		runtime.ReadMemStats(&m)
		sm := smaps()
		const mib = 1 << 20
		s := sample{t: int(time.Since(start).Seconds()), rss: status("VmRSS"), anon: status("RssAnon"),
			goArena: sm["go"], lean: sm["lean"], other: sm["other"], heapStack: sm["heap"] + sm["stack"],
			heapInuse: float64(m.HeapInuse) / mib, heapSys: float64(m.HeapSys) / mib,
			goResident: float64(m.Sys-m.HeapReleased) / mib, threads: int(status("Threads") * 1024),
			goroutines: runtime.NumGoroutine(), requests: requests.Load()}
		samples = append(samples, s)
		t.Logf("t=%4ds rss %6.1f anon %6.1f | go: mapped rss %6.1f heap inuse %6.1f heap sys %6.1f resident %6.1f | lean (mimalloc) rss %6.1f | other anon (malloc arenas, thread stacks) %6.1f [heap]+[stack] %4.1f | threads %3d goroutines %4d requests %d",
			s.t, s.rss, s.anon, s.goArena, s.heapInuse, s.heapSys, s.goResident, s.lean, s.other, s.heapStack, s.threads, s.goroutines, s.requests)
	}
	take()
	for time.Since(start) < time.Duration(secs)*time.Second {
		time.Sleep(30 * time.Second)
		take()
	}
	close(stop)
	wg.Wait()
	debug.FreeOSMemory()
	take()
	t.Logf("%d requests, %d failed, %.0f req/s", requests.Load(), failures.Load(), float64(requests.Load())/time.Since(start).Seconds())
	if failures.Load() > requests.Load()/100 {
		t.Errorf("%d of %d requests failed", failures.Load(), requests.Load())
	}
	// The slope over the second half of the run (the last sample, after FreeOSMemory, left out).
	var xs, ys []float64
	for _, s := range samples[:len(samples)-1] {
		if s.t >= secs/2 {
			xs, ys = append(xs, float64(s.t)/60), append(ys, s.rss)
		}
	}
	if len(xs) >= 3 {
		slope := lsSlope(xs, ys)
		t.Logf("RSS slope over the second half: %+.2f MiB/min", slope)
		if slope > 1 {
			t.Errorf("RSS still grows %.2f MiB/min in the second half of the run", slope)
		}
	}
}

func lsSlope(xs, ys []float64) float64 {
	var mx, my float64
	for i := range xs {
		mx, my = mx+xs[i], my+ys[i]
	}
	mx, my = mx/float64(len(xs)), my/float64(len(ys))
	var num, den float64
	for i := range xs {
		num += (xs[i] - mx) * (ys[i] - my)
		den += (xs[i] - mx) * (xs[i] - mx)
	}
	if den == 0 {
		return 0
	}
	return num / den
}

// status is a kB line of /proc/self/status in MiB.
func status(key string) float64 { return procMiB(key) }

// smaps sums the RSS (MiB) of this process's mappings by owner: "go" (mappings the Go runtime
// names "[anon: Go: ...]": heap, metadata, stacks), "lean" (unnamed anonymous mappings in the 2 to
// 30 TiB range where mimalloc, the Lean runtime's allocator, places its arenas), "heap" and
// "stack" (the kernel's [heap] and [stack]), "file" (file-backed), "other" (every other anonymous
// mapping: glibc malloc arenas — SQLite's page cache among them — and OS thread stacks).
func smaps() map[string]float64 {
	f, err := os.Open("/proc/self/smaps")
	if err != nil {
		return nil
	}
	defer f.Close()
	out := map[string]float64{}
	kind := ""
	sc := bufio.NewScanner(f)
	for sc.Scan() {
		l := sc.Text()
		fs := strings.Fields(l)
		if len(fs) >= 5 && strings.Contains(fs[0], "-") && len(fs[1]) == 4 {
			lo, _ := strconv.ParseUint(strings.SplitN(fs[0], "-", 2)[0], 16, 64)
			name := strings.Join(fs[5:], " ")
			switch {
			case strings.HasPrefix(name, "[anon: Go:"):
				kind = "go"
			case name == "[heap]":
				kind = "heap"
			case name == "[stack]":
				kind = "stack"
			case strings.HasPrefix(name, "/"):
				kind = "file"
			case name == "" && lo >= 2<<40 && lo < 30<<40:
				kind = "lean"
			default:
				kind = "other"
			}
			continue
		}
		if len(fs) == 3 && fs[0] == "Rss:" {
			kb, _ := strconv.ParseFloat(fs[1], 64)
			out[kind] += kb / 1024
		}
	}
	return out
}
