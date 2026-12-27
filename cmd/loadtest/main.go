// loadtest drives a running gateway (with the mock upstream behind it, given realistic latency)
// through three scenarios and checks the bookkeeping afterwards (docs/LOAD.md):
//
//	ramp     non-stream requests at rising arrival rates; per step RPS, p50/p95/p99 total latency
//	         and gateway overhead (total - the mock's latency); the highest step with p99 overhead
//	         < 50 ms and no errors is the sustained rate
//	streams  N concurrent streams held for a while (each slot opens a new stream when one ends):
//	         achieved concurrency, errors, time-to-first-byte and total overhead
//	soak     a mixed run: non-stream arrivals plus stream slots over many users of several plans
//	         who cross their limits, a reload and an admin change every minute, webhooks to a
//	         receiver in this process; every 10 s the gateway's RSS, goroutines, DB connections,
//	         live handles, webhook outbox pending and the errors so far. Afterwards: every counter equals
//	         the core's report of the ledger, each limit webhook was delivered once, no ledger row
//	         twice, ledger rows == answered requests, no 5xx.
//
// It never prints a secret: the admin token and the webhook secret are read from files.
//
//	loadtest -gateway http://127.0.0.1:8100 -admin-token-file F -hook-secret-file F -pid PID \
//	         -pg postgres://... -scenario all -out DIR
package main

import (
	"bufio"
	"bytes"
	"crypto/rand"
	"database/sql"
	"encoding/hex"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"log"
	"math"
	"math/big"
	mrand "math/rand/v2"
	"net"
	"net/http"
	"os"
	"path/filepath"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"

	_ "github.com/jackc/pgx/v5/stdlib"

	"github.com/SPLOX-HQ/provant/internal/gateway"
)

var (
	gw          = flag.String("gateway", "http://127.0.0.1:8100", "gateway base URL")
	adminFile   = flag.String("admin-token-file", "", "file holding an admin token (read+write)")
	hookFile    = flag.String("hook-secret-file", "", "file holding the webhook secret")
	hookListen  = flag.String("hook-listen", "127.0.0.1:8102", "webhook receiver address")
	appKey      = flag.String("app-key", "sk-app-load", "the config key requests are sent with")
	pid         = flag.Int("pid", 0, "the gateway's process id (RSS)")
	pgURL       = flag.String("pg", "", "the gateway's Postgres (ledger checks, connections)")
	scenario    = flag.String("scenario", "all", "ramp | streams | soak | all")
	outDir      = flag.String("out", "tmp/load", "where results.json and results.md go")
	mockLatency = flag.Duration("mock-latency", 800*time.Millisecond, "the mock's non-stream latency")
	mockTTFT    = flag.Duration("mock-ttft", 300*time.Millisecond, "the mock's time to first event")
	mockStream  = flag.Duration("mock-stream", 5*time.Second, "the mock's stream duration")
	rampSteps   = flag.String("ramp", "50,100,200,400,600,800,1000,1200", "ramp arrival rates (req/s)")
	stepDur     = flag.Duration("step", 30*time.Second, "duration of one ramp step")
	nStreams    = flag.Int("streams", 2000, "concurrent streams")
	streamsHold = flag.Duration("streams-hold", 60*time.Second, "how long the streams are held")
	soakDur     = flag.Duration("soak", 15*time.Minute, "soak duration")
	soakRPS     = flag.Float64("soak-rps", 100, "soak non-stream arrivals per second")
	soakSlots   = flag.Int("soak-streams", 150, "soak concurrent stream slots")
	soakUsers   = flag.Int("soak-users", 2000, "soak users")
	soakTokens  = flag.Int("soak-tokens", 20000, "soak mean prompt tokens (users cross their limits)")
	pprofURL    = flag.String("pprof", "", "the gateway's metrics listener with PROVANT_PPROF=1 (http://127.0.0.1:8103): profiles are taken at -profile-rates and during the streams")
	profRates   = flag.String("profile-rates", "600,1500", "ramp rates at which profiles are taken (\"\" for none)")
)

var (
	client *http.Client
	admin  string
)

func main() {
	flag.Parse()
	log.SetFlags(log.Ltime)
	admin = readFile(*adminFile)
	client = &http.Client{Transport: &http.Transport{MaxIdleConns: 10000, MaxIdleConnsPerHost: 10000,
		IdleConnTimeout: 90 * time.Second, DialContext: (&net.Dialer{Timeout: 10 * time.Second}).DialContext},
		Timeout: 120 * time.Second}
	os.MkdirAll(*outDir, 0o755)
	res := map[string]any{"started": time.Now().UTC().Format(time.RFC3339), "machine": machine()}
	t0 := time.Now()
	if *scenario == "ramp" || *scenario == "all" {
		res["ramp"] = ramp()
	}
	if *scenario == "streams" || *scenario == "all" {
		res["streams"] = streams()
	}
	if *scenario == "soak" || *scenario == "all" {
		res["soak"] = soak()
	}
	res["took_seconds"] = int(time.Since(t0).Seconds())
	b, _ := json.MarshalIndent(res, "", "  ")
	os.WriteFile(filepath.Join(*outDir, "results.json"), b, 0o644)
	md := report(res)
	os.WriteFile(filepath.Join(*outDir, "results.md"), []byte(md), 0o644)
	fmt.Print(md)
	if s, ok := res["soak"].(*soakResult); ok && !s.Pass {
		os.Exit(1)
	}
}

func readFile(p string) string {
	if p == "" {
		return ""
	}
	b, err := os.ReadFile(p)
	if err != nil {
		log.Fatalf("%s: %v", p, err)
	}
	return strings.TrimSpace(string(b))
}

func machine() map[string]any {
	m := map[string]any{"cpus": runtime.NumCPU(), "go": runtime.Version()}
	if b, err := os.ReadFile("/proc/meminfo"); err == nil {
		sc := bufio.NewScanner(bytes.NewReader(b))
		for sc.Scan() {
			if f := strings.Fields(sc.Text()); len(f) >= 2 && f[0] == "MemTotal:" {
				kb, _ := strconv.Atoi(f[1])
				m["ram_gib"] = kb / 1024 / 1024
			}
		}
	}
	if b, err := os.ReadFile("/proc/cpuinfo"); err == nil {
		for _, l := range strings.Split(string(b), "\n") {
			if strings.HasPrefix(l, "model name") {
				m["cpu"] = strings.TrimSpace(strings.SplitN(l, ":", 2)[1])
				break
			}
		}
	}
	if b, err := os.ReadFile("/etc/os-release"); err == nil {
		for _, l := range strings.Split(string(b), "\n") {
			if strings.HasPrefix(l, "PRETTY_NAME=") {
				m["os"] = strings.Trim(strings.TrimPrefix(l, "PRETTY_NAME="), `"`)
			}
		}
	}
	return m
}

// ---------------------------------------------------------------- HTTP

func adminDo(method, path string, body any) (int, []byte) {
	var rd io.Reader
	if body != nil {
		b, _ := json.Marshal(body)
		rd = bytes.NewReader(b)
	}
	for i := 0; ; i++ {
		req, _ := http.NewRequest(method, *gw+path, rd)
		req.Header.Set("Authorization", "Bearer "+admin)
		req.Header.Set("content-type", "application/json")
		resp, err := client.Do(req)
		if err != nil {
			return 0, []byte(err.Error())
		}
		b, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		if resp.StatusCode == 429 && i < 20 { // the admin rate limit: wait and try again
			time.Sleep(200 * time.Millisecond)
			if body != nil {
				bb, _ := json.Marshal(body)
				rd = bytes.NewReader(bb)
			}
			continue
		}
		return resp.StatusCode, b
	}
}

func mustAdmin(method, path string, body any, want ...int) []byte {
	st, b := adminDo(method, path, body)
	for _, w := range want {
		if st == w {
			return b
		}
	}
	log.Fatalf("admin %s %s: %d %s", method, path, st, b)
	return nil
}

// promptTokens is the input size the mock reports (its "tokens:N"); the soak varies it so that
// users cross their limits.
var promptTokens atomic.Int64

func chatBody(user, route string, stream bool) []byte {
	n := promptTokens.Load()
	if n == 0 {
		n = 1000
	} else {
		n = 1 + mrand.Int64N(2*n)
	}
	b, _ := json.Marshal(map[string]any{"model": route, "max_tokens": 200, "user": user, "stream": stream,
		"messages": []any{map[string]any{"role": "user", "content": fmt.Sprintf("load test question tokens:%d", n)}}})
	return b
}

// outcome is one request as the client saw it.
type outcome struct {
	status  int
	total   time.Duration
	ttfb    time.Duration
	err     bool // transport error or a stream cut before [DONE]
	charged bool // a ledger row is expected (a 200 that completed)
}

func newID() string {
	var b [10]byte
	rand.Read(b[:])
	return "lt-" + hex.EncodeToString(b[:])
}

func doChat(user, route string, stream bool) outcome {
	req, _ := http.NewRequest("POST", *gw+"/v1/chat/completions", bytes.NewReader(chatBody(user, route, stream)))
	req.Header.Set("Authorization", "Bearer "+*appKey)
	req.Header.Set("content-type", "application/json")
	req.Header.Set("X-Request-Id", newID())
	req.Header.Set("X-Label-Team", "load")
	t0 := time.Now()
	resp, err := client.Do(req)
	if err != nil {
		return outcome{err: true, total: time.Since(t0)}
	}
	defer resp.Body.Close()
	o := outcome{status: resp.StatusCode}
	if !stream || resp.StatusCode != 200 {
		io.Copy(io.Discard, resp.Body)
		o.total = time.Since(t0)
		o.ttfb = o.total
		o.charged = resp.StatusCode == 200
		return o
	}
	br := bufio.NewReader(resp.Body)
	done := false
	for {
		line, err := br.ReadString('\n')
		if o.ttfb == 0 && strings.HasPrefix(line, "data: ") {
			o.ttfb = time.Since(t0)
		}
		if strings.HasPrefix(line, "data: [DONE]") {
			done = true
		}
		if err != nil {
			break
		}
	}
	o.total = time.Since(t0)
	o.err = !done
	o.charged = done
	return o
}

// ---------------------------------------------------------------- statistics

func pct(xs []float64, p float64) float64 {
	if len(xs) == 0 {
		return math.NaN()
	}
	s := append([]float64{}, xs...)
	sort.Float64s(s)
	i := int(math.Ceil(p/100*float64(len(s)))) - 1
	if i < 0 {
		i = 0
	}
	return s[i]
}

func ms(d time.Duration) float64 { return float64(d.Microseconds()) / 1000 }

// ---------------------------------------------------------------- users

func createUsers(prefix string, n int, plan func(i int) (string, string)) []string {
	ids := make([]string, n)
	var wg sync.WaitGroup
	sem := make(chan struct{}, 16)
	t0 := time.Now()
	defer func() { log.Printf("%d users created in %.1f s", n, time.Since(t0).Seconds()) }()
	for i := 0; i < n; i++ {
		if i > 0 && i%500 == 0 {
			log.Printf("  %d users in %.1f s", i, time.Since(t0).Seconds())
		}
		ids[i] = fmt.Sprintf("%s-%04d", prefix, i)
		p, acct := plan(i)
		body := map[string]any{"id": ids[i], "plan": p}
		if acct != "" {
			body["account"] = acct
		}
		wg.Add(1)
		sem <- struct{}{}
		go func(body map[string]any) {
			defer wg.Done()
			defer func() { <-sem }()
			mustAdmin("POST", "/v1/admin/users", body, 201, 200, 409)
		}(body)
	}
	wg.Wait()
	return ids
}

// ---------------------------------------------------------------- ramp

type rampStep struct {
	Target     int     `json:"target_rps"`
	Achieved   float64 `json:"achieved_rps"`
	Requests   int     `json:"requests"`
	Errors     int     `json:"errors"`
	Non200     int     `json:"non_200"`
	P50        float64 `json:"p50_ms"`
	P99        float64 `json:"p99_ms"`
	OverP50    float64 `json:"overhead_p50_ms"`
	OverP95    float64 `json:"overhead_p95_ms"`
	OverP99    float64 `json:"overhead_p99_ms"`
	GatewayCPU float64 `json:"gateway_cpu_cores"`
	Pass       bool    `json:"pass"`
}

type rampResult struct {
	Steps     []rampStep `json:"steps"`
	Sustained int        `json:"sustained_rps"`
}

func cpuSeconds() float64 {
	if *pid == 0 {
		return 0
	}
	b, err := os.ReadFile(fmt.Sprintf("/proc/%d/stat", *pid))
	if err != nil {
		return 0
	}
	f := strings.Fields(string(b[bytes.LastIndexByte(b, ')')+2:]))
	ut, _ := strconv.ParseFloat(f[11], 64)
	st, _ := strconv.ParseFloat(f[12], 64)
	return (ut + st) / 100
}

func ramp() *rampResult {
	log.Printf("ramp: creating 1000 users")
	users := createUsers("ramp", 1000, func(int) (string, string) { return "load", "" })
	res := &rampResult{}
	for _, f := range strings.Split(*rampSteps, ",") {
		target, _ := strconv.Atoi(strings.TrimSpace(f))
		st := rampStep{Target: target}
		var mu sync.Mutex
		var lat, over []float64
		var wg sync.WaitGroup
		interval := time.Second / time.Duration(target)
		start := time.Now()
		cpu0 := cpuSeconds()
		if profiledRate(target) {
			go profile(fmt.Sprintf("ramp-%d", target), 5*time.Second)
		}
		n := 0
		for next := start; time.Since(start) < *stepDur; next = next.Add(interval) {
			if d := time.Until(next); d > 0 {
				time.Sleep(d)
			}
			n++
			wg.Add(1)
			go func(u string) {
				defer wg.Done()
				o := doChat(u, "default", false)
				mu.Lock()
				defer mu.Unlock()
				switch {
				case o.err:
					st.Errors++
				case o.status != 200:
					st.Non200++
				default:
					lat = append(lat, ms(o.total))
					over = append(over, ms(o.total-*mockLatency))
				}
			}(users[mrand.IntN(len(users))])
		}
		sent := time.Since(start)
		wg.Wait()
		st.GatewayCPU = (cpuSeconds() - cpu0) / time.Since(start).Seconds()
		st.Requests = n
		st.Achieved = float64(len(lat)) / sent.Seconds()
		st.P50, st.P99 = pct(lat, 50), pct(lat, 99)
		st.OverP50, st.OverP95, st.OverP99 = pct(over, 50), pct(over, 95), pct(over, 99)
		st.Pass = st.Errors == 0 && st.Non200 == 0 && st.OverP99 < 50 && st.Achieved >= 0.95*float64(target)
		if st.Pass && res.Sustained < target {
			res.Sustained = target
		}
		res.Steps = append(res.Steps, st)
		log.Printf("ramp %4d rps: achieved %.0f, errors %d, non-200 %d, p99 %.1f ms, overhead p50 %.1f p99 %.1f ms, gateway %.2f cores",
			target, st.Achieved, st.Errors, st.Non200, st.P99, st.OverP50, st.OverP99, st.GatewayCPU)
		if !st.Pass && (st.Errors > 0 || st.OverP99 > 500) {
			break // past saturation: the next step would only queue
		}
		time.Sleep(3 * time.Second)
	}
	return res
}

// ---------------------------------------------------------------- streams

type streamsResult struct {
	Target        int     `json:"target"`
	PeakActive    float64 `json:"peak_active_gateway"`
	PeakClient    int64   `json:"peak_active_client"`
	Completed     int     `json:"completed"`
	Errors        int     `json:"errors"`
	Non200        int     `json:"non_200"`
	TTFBOverP50   float64 `json:"ttfb_overhead_p50_ms"`
	TTFBOverP99   float64 `json:"ttfb_overhead_p99_ms"`
	TotalOverP50  float64 `json:"total_overhead_p50_ms"`
	TotalOverP99  float64 `json:"total_overhead_p99_ms"`
	GatewayRSSMiB float64 `json:"gateway_rss_peak_mib"`
	Goroutines    float64 `json:"gateway_goroutines_peak"`
}

func streams() *streamsResult {
	n := *nStreams
	log.Printf("streams: creating %d users", n/10)
	users := createUsers("strm", n/10, func(int) (string, string) { return "load", "" })
	res := &streamsResult{Target: n}
	var mu sync.Mutex
	var ttfb, total []float64
	var active atomic.Int64
	stop := time.Now().Add(*streamsHold)
	var wg sync.WaitGroup
	done := make(chan struct{})
	go func() { // watch the gateway's own count
		for {
			select {
			case <-done:
				return
			case <-time.After(time.Second):
				m := scrape()
				mu.Lock()
				res.PeakActive = math.Max(res.PeakActive, m["provant_streams_active"])
				res.Goroutines = math.Max(res.Goroutines, m["go_goroutines"])
				res.GatewayRSSMiB = math.Max(res.GatewayRSSMiB, rssMiB())
				if a := active.Load(); a > res.PeakClient {
					res.PeakClient = a
				}
				mu.Unlock()
			}
		}
	}()
	go profile(fmt.Sprintf("streams-%d", n), 20*time.Second)
	for i := 0; i < n; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			time.Sleep(time.Duration(i) * 5 * time.Millisecond) // reach n over 10 s
			for time.Now().Before(stop) {
				active.Add(1)
				o := doChat(users[i%len(users)], "default", true)
				active.Add(-1)
				mu.Lock()
				switch {
				case o.status != 200 && o.status != 0:
					res.Non200++
				case o.err:
					res.Errors++
				default:
					res.Completed++
					ttfb = append(ttfb, ms(o.ttfb-*mockTTFT))
					total = append(total, ms(o.total-*mockStream))
				}
				mu.Unlock()
			}
		}(i)
	}
	wg.Wait()
	close(done)
	res.TTFBOverP50, res.TTFBOverP99 = pct(ttfb, 50), pct(ttfb, 99)
	res.TotalOverP50, res.TotalOverP99 = pct(total, 50), pct(total, 99)
	log.Printf("streams: peak active %v (client %d), completed %d, errors %d, non-200 %d, ttfb overhead p50 %.1f p99 %.1f ms",
		res.PeakActive, res.PeakClient, res.Completed, res.Errors, res.Non200, res.TTFBOverP50, res.TTFBOverP99)
	return res
}

// ---------------------------------------------------------------- metrics and process

func profiledRate(r int) bool {
	for _, f := range strings.Split(*profRates, ",") {
		if strings.TrimSpace(f) == strconv.Itoa(r) {
			return true
		}
	}
	return false
}

// profile takes, after the delay, the gateway's CPU profile over 10 s and its block, mutex and
// goroutine profiles at the end of those 10 s, into <out>/prof/<label>-*.pb.gz, and the change of
// its core queue wait, core call, ledger transaction and database pool metrics over the same 10 s
// into <out>/prof/<label>-metrics.txt.
func profile(label string, delay time.Duration) {
	if *pprofURL == "" {
		return
	}
	time.Sleep(delay)
	dir := filepath.Join(*outDir, "prof")
	os.MkdirAll(dir, 0o755)
	get := func(path, file string) {
		resp, err := http.Get(*pprofURL + path)
		if err != nil {
			log.Printf("profile %s: %v", path, err)
			return
		}
		defer resp.Body.Close()
		f, err := os.Create(filepath.Join(dir, label+"-"+file))
		if err != nil {
			return
		}
		defer f.Close()
		io.Copy(f, resp.Body)
	}
	if resp, err := http.Get(*pprofURL + "/debug/profile-rates?on=1"); err == nil {
		resp.Body.Close()
	}
	m0 := scrape()
	get("/debug/pprof/profile?seconds=10", "cpu.pb.gz")
	m1 := scrape()
	get("/debug/pprof/block", "block.pb.gz")
	get("/debug/pprof/mutex", "mutex.pb.gz")
	if resp, err := http.Get(*pprofURL + "/debug/profile-rates?on=0"); err == nil {
		resp.Body.Close()
	}
	get("/debug/pprof/goroutine", "goroutine.pb.gz")
	var b strings.Builder
	keys := []string{}
	for k := range m1 {
		for _, p := range []string{"provant_core_call_seconds_sum", "provant_core_call_seconds_count",
			"provant_ledger_tx_seconds_sum", "provant_ledger_tx_seconds_count", "go_sql_", "provant_gateway_overhead_seconds_sum",
			"provant_gateway_overhead_seconds_count"} {
			if strings.HasPrefix(k, p) && !strings.Contains(k, "_bucket") {
				keys = append(keys, k)
			}
		}
	}
	sort.Strings(keys)
	for _, k := range keys {
		fmt.Fprintf(&b, "%s %g\n", k, m1[k]-m0[k])
	}
	os.WriteFile(filepath.Join(dir, label+"-metrics.txt"), []byte(b.String()), 0o644)
	log.Printf("profile %s: taken", label)
}

func scrape() map[string]float64 {
	out := map[string]float64{}
	req, _ := http.NewRequest("GET", *gw+"/metrics", nil)
	req.Header.Set("Authorization", "Bearer "+admin)
	resp, err := client.Do(req)
	if err != nil {
		return out
	}
	defer resp.Body.Close()
	sc := bufio.NewScanner(resp.Body)
	sc.Buffer(make([]byte, 1<<20), 1<<20)
	for sc.Scan() {
		l := sc.Text()
		if strings.HasPrefix(l, "#") {
			continue
		}
		i := strings.LastIndexByte(l, ' ')
		if i < 0 {
			continue
		}
		v, err := strconv.ParseFloat(l[i+1:], 64)
		if err != nil {
			continue
		}
		name := l[:i]
		if j := strings.IndexByte(name, '{'); j >= 0 {
			base := name[:j]
			out[base] += v // families with labels: summed
			out[name] = v
		} else {
			out[name] = v
		}
	}
	return out
}

func rssMiB() float64 { return procStatus("VmRSS") }

// procStatus is a kB line of the gateway's /proc/PID/status in MiB (Threads: the count).
func procStatus(key string) float64 {
	if *pid == 0 {
		return 0
	}
	b, err := os.ReadFile(fmt.Sprintf("/proc/%d/status", *pid))
	if err != nil {
		return 0
	}
	for _, l := range strings.Split(string(b), "\n") {
		if strings.HasPrefix(l, key+":") {
			n, _ := strconv.Atoi(strings.Fields(l)[1])
			if key == "Threads" {
				return float64(n)
			}
			return float64(n) / 1024
		}
	}
	return 0
}

// ---------------------------------------------------------------- webhooks

type receiver struct {
	mu     sync.Mutex
	events map[string]int // event + window key -> deliveries (limit.*)
	ids    map[string]int // delivery id -> deliveries
	types  map[string]int
	bad    int
	secret string
}

func (h *receiver) ServeHTTP(w http.ResponseWriter, r *http.Request) {
	b, _ := io.ReadAll(r.Body)
	ok := gateway.Verify(h.secret, r.Header.Get("X-Provant-Timestamp"), r.Header.Get("X-Provant-Signature"), b)
	var m struct {
		ID   string `json:"id"`
		Data struct {
			Window map[string]any `json:"window"`
		} `json:"data"`
	}
	json.Unmarshal(b, &m)
	ev := r.Header.Get("X-Provant-Event")
	h.mu.Lock()
	defer h.mu.Unlock()
	if !ok {
		h.bad++
	}
	h.types[ev]++
	h.ids[m.ID]++
	if strings.HasPrefix(ev, "limit.") && m.Data.Window != nil {
		k := fmt.Sprintf("%s %v/%v/%v/%v", ev, m.Data.Window["scope"], m.Data.Window["owner"], m.Data.Window["limit"], m.Data.Window["start"])
		h.events[k]++
	}
}

// ---------------------------------------------------------------- soak

type sample struct {
	T          int     `json:"t_s"`
	RSSMiB     float64 `json:"rss_mib"`
	Goroutines float64 `json:"goroutines"`
	DBOpen     float64 `json:"db_open"`
	DBInUse    float64 `json:"db_in_use"`
	PGConns    int     `json:"pg_connections"`
	Handles    float64 `json:"handles_live"`
	HookQueue  float64 `json:"webhook_pending"`
	Streams    float64 `json:"streams_active"`
	Requests   int64   `json:"requests"`
	Errors     int64   `json:"errors"`
	Status5xx  int64   `json:"status_5xx"`
	// Memory: the process's anonymous and file-backed RSS and threads (/proc), the Go runtime's
	// own view (/metrics: heap in use, heap from the OS, Go's whole footprint less what it gave
	// back), and the rest of the anonymous RSS: what is outside Go (the Lean runtime's per-thread
	// heaps, malloc arenas, cgo thread stacks).
	RSSAnonMiB   float64 `json:"rss_anon_mib"`
	RSSFileMiB   float64 `json:"rss_file_mib"`
	Threads      float64 `json:"threads"`
	GoHeapInuse  float64 `json:"go_heap_inuse_mib"`
	GoHeapSys    float64 `json:"go_heap_sys_mib"`
	GoResident   float64 `json:"go_resident_mib"`
	OutsideGoMiB float64 `json:"outside_go_mib"`
}

type soakResult struct {
	Seconds          int                `json:"seconds"`
	Users            int                `json:"users"`
	Samples          []sample           `json:"samples"`
	Requests         int64              `json:"requests"`
	ByStatus         map[string]int     `json:"by_status"`
	TransportErrors  int64              `json:"transport_errors"`
	StreamCuts       int64              `json:"stream_cuts"`
	Status5xx        int64              `json:"status_5xx"`
	Reloads          int                `json:"reloads"`
	ReloadFailures   int                `json:"reload_failures"`
	AdminChanges     int                `json:"admin_changes"`
	OverheadP50      float64            `json:"overhead_p50_ms"`
	OverheadP99      float64            `json:"overhead_p99_ms"`
	Webhooks         map[string]int     `json:"webhooks"`
	LimitHooks       int                `json:"limit_webhooks"`
	LimitHookDups    int                `json:"limit_webhook_duplicates"`
	HookIDDups       int                `json:"webhook_id_duplicates"`
	HookBadSig       int                `json:"webhook_bad_signatures"`
	HookFailed       float64            `json:"webhook_failed_gateway"`
	LedgerRows       int                `json:"ledger_rows"`
	LedgerDistinct   int                `json:"ledger_distinct_request_ids"`
	ReportSeconds    map[string]float64 `json:"report_seconds"`
	ReportChunks     map[string]int     `json:"report_chunks"`
	ReportSameSingle map[string]bool    `json:"report_chunks5000_equals_chunks50000"`
	Charged          int64              `json:"answered_charged"`
	CountersChecked  int                `json:"counters_checked"`
	CounterMismatch  []string           `json:"counter_mismatches"`
	RSSFirstThird    float64            `json:"rss_first_third_mib"`
	RSSLastThird     float64            `json:"rss_last_third_mib"`
	RSSSlopeMiBPerHr float64            `json:"rss_slope_mib_per_hour"`
	Checks           map[string]bool    `json:"checks"`
	Pass             bool               `json:"pass"`
}

func soak() *soakResult {
	res := &soakResult{ByStatus: map[string]int{}, Checks: map[string]bool{}, Users: *soakUsers}
	rcv := &receiver{events: map[string]int{}, ids: map[string]int{}, types: map[string]int{}, secret: readFile(*hookFile)}
	hs := &http.Server{Addr: *hookListen, Handler: rcv, ReadHeaderTimeout: 5 * time.Second}
	go hs.ListenAndServe()
	defer hs.Close()

	log.Printf("soak: creating %d users (free, pro, team accounts, prepaid with balances)", *soakUsers)
	for a := 0; a < 20; a++ {
		mustAdmin("POST", "/v1/admin/accounts", map[string]any{"id": fmt.Sprintf("acct-%02d", a),
			"limits": []any{map[string]any{"name": "7d", "window": map[string]any{"rolling_days": 7}, "amount": 150}}}, 201, 200, 409)
	}
	users := createUsers("soak", *soakUsers, func(i int) (string, string) {
		switch i % 10 {
		case 0, 1, 2:
			return "free", ""
		case 3, 4, 5, 6:
			return "pro", ""
		case 7:
			return "team", fmt.Sprintf("acct-%02d", i%20)
		default:
			return "prepaid", ""
		}
	})
	for i, u := range users {
		if i%10 >= 8 {
			mustAdmin("POST", "/v1/admin/balances/user:"+u+"/credit", map[string]any{"op_id": "soak-topup-" + u, "amount": 15}, 200)
		}
	}
	if *pgURL != "" { // the rows of the earlier scenarios
		pdb, err := sql.Open("pgx", *pgURL)
		if err == nil {
			var n int64
			pdb.QueryRow(`SELECT count(*) FROM ledger`).Scan(&n)
			rampCharged.Store(n)
			pdb.Close()
		}
	}
	var requests, errs, cuts, s5xx, charged atomic.Int64
	var mu sync.Mutex
	var over []float64
	byStatus := map[int]int{}
	record := func(o outcome, stream bool) {
		requests.Add(1)
		mu.Lock()
		defer mu.Unlock()
		switch {
		case o.status == 0:
			errs.Add(1)
		case o.err:
			cuts.Add(1)
			byStatus[o.status]++
		default:
			byStatus[o.status]++
		}
		if o.status >= 500 {
			s5xx.Add(1)
		}
		if o.charged {
			charged.Add(1)
		}
		if o.status == 200 && !o.err && !stream {
			over = append(over, ms(o.total-*mockLatency))
		}
	}
	promptTokens.Store(int64(*soakTokens))
	defer promptTokens.Store(0)
	start := time.Now()
	stop := start.Add(*soakDur)
	var wg sync.WaitGroup
	// Stream slots.
	for i := 0; i < *soakSlots; i++ {
		wg.Add(1)
		go func(i int) {
			defer wg.Done()
			for time.Now().Before(stop) {
				o := doChat(users[mrand.IntN(len(users))], "default", true)
				record(o, true)
				if o.status != 200 {
					time.Sleep(200 * time.Millisecond)
				}
			}
		}(i)
	}
	// Non-stream arrivals.
	wg.Add(1)
	go func() {
		defer wg.Done()
		interval := time.Duration(float64(time.Second) / *soakRPS)
		var inner sync.WaitGroup
		for next := time.Now(); time.Now().Before(stop); next = next.Add(interval) {
			if d := time.Until(next); d > 0 {
				time.Sleep(d)
			}
			inner.Add(1)
			go func() {
				defer inner.Done()
				route := "default"
				if mrand.IntN(10) == 0 {
					route = "cheap"
				}
				record(doChat(users[mrand.IntN(len(users))], route, false), false)
			}()
		}
		inner.Wait()
	}()
	// A reload and an admin change every minute.
	wg.Add(1)
	go func() {
		defer wg.Done()
		for k := 0; ; k++ {
			next := start.Add(time.Duration(k+1) * time.Minute)
			if next.After(stop) {
				return
			}
			time.Sleep(time.Until(next))
			st, _ := adminDo("POST", "/v1/admin/reload", nil)
			mu.Lock()
			res.Reloads++
			if st != 200 {
				res.ReloadFailures++
			}
			mu.Unlock()
			u := fmt.Sprintf("soak-late-%02d", k)
			adminDo("POST", "/v1/admin/users", map[string]any{"id": u, "plan": "pro"})
			adminDo("POST", "/v1/admin/balances/user:"+users[8+10*(k%(len(users)/10))]+"/credit",
				map[string]any{"op_id": fmt.Sprintf("soak-late-topup-%d", k), "amount": 5})
			mu.Lock()
			res.AdminChanges += 2
			mu.Unlock()
		}
	}()
	// Samples every 10 s.
	var db *sql.DB
	if *pgURL != "" {
		db, _ = sql.Open("pgx", *pgURL)
		db.SetMaxOpenConns(2)
		defer db.Close()
	}
	sampleNow := func() {
		m := scrape()
		s := sample{T: int(time.Since(start).Seconds()), RSSMiB: rssMiB(), Goroutines: m["go_goroutines"],
			DBOpen: m["go_sql_open_connections"], DBInUse: m["go_sql_in_use_connections"],
			Handles: m["provant_handles_live"], HookQueue: m["provant_webhook_outbox_pending"],
			Streams: m["provant_streams_active"], Requests: requests.Load(), Errors: errs.Load() + cuts.Load(), Status5xx: s5xx.Load()}
		const mib = 1 << 20
		s.RSSAnonMiB, s.RSSFileMiB, s.Threads = procStatus("RssAnon"), procStatus("RssFile"), procStatus("Threads")
		s.GoHeapInuse, s.GoHeapSys = m["go_memstats_heap_inuse_bytes"]/mib, m["go_memstats_heap_sys_bytes"]/mib
		s.GoResident = (m["go_memstats_sys_bytes"] - m["go_memstats_heap_released_bytes"]) / mib
		s.OutsideGoMiB = s.RSSAnonMiB - s.GoResident
		if db != nil {
			db.QueryRow(`SELECT count(*) FROM pg_stat_activity WHERE datname = current_database() AND pid <> pg_backend_pid()`).Scan(&s.PGConns)
		}
		mu.Lock()
		res.Samples = append(res.Samples, s)
		mu.Unlock()
		log.Printf("soak t=%4ds rss %.0f MiB goroutines %.0f db open %.0f (pg %d) handles %.0f webhook pending %.0f streams %.0f requests %d errors %d 5xx %d",
			s.T, s.RSSMiB, s.Goroutines, s.DBOpen, s.PGConns, s.Handles, s.HookQueue, s.Streams, s.Requests, s.Errors, s.Status5xx)
		log.Printf("soak t=%4ds memory: rss anon %.0f file %.0f MiB, threads %.0f; go heap inuse %.0f sys %.0f, go resident %.0f MiB; outside go %.0f MiB",
			s.T, s.RSSAnonMiB, s.RSSFileMiB, s.Threads, s.GoHeapInuse, s.GoHeapSys, s.GoResident, s.OutsideGoMiB)
	}
	sampleNow()
	tick := time.NewTicker(10 * time.Second)
	for time.Now().Before(stop) {
		<-tick.C
		sampleNow()
	}
	tick.Stop()
	wg.Wait()
	res.Seconds = int(time.Since(start).Seconds())
	log.Printf("soak: traffic done after %d s; waiting for the webhook outbox", res.Seconds)
	for i := 0; i < 60; i++ {
		if scrape()["provant_webhook_outbox_pending"] == 0 {
			break
		}
		time.Sleep(time.Second)
	}
	time.Sleep(2 * time.Second)
	sampleNow()

	res.Requests, res.TransportErrors, res.StreamCuts, res.Status5xx, res.Charged = requests.Load(), errs.Load(), cuts.Load(), s5xx.Load(), charged.Load()
	for k, v := range byStatus {
		res.ByStatus[strconv.Itoa(k)] = v
	}
	res.OverheadP50, res.OverheadP99 = pct(over, 50), pct(over, 99)
	rcv.mu.Lock()
	res.Webhooks = rcv.types
	for _, n := range rcv.events {
		res.LimitHooks++
		if n != 1 {
			res.LimitHookDups++
		}
	}
	for _, n := range rcv.ids {
		if n != 1 {
			res.HookIDDups++
		}
	}
	res.HookBadSig = rcv.bad
	rcv.mu.Unlock()
	res.HookFailed = scrape()["provant_webhook_deliveries_total{event=\"limit.reached\",result=\"dead\"}"]

	checkLedger(res, db)
	rssTrend(res)
	res.Checks["no_5xx"] = res.Status5xx == 0
	res.Checks["no_transport_errors_or_cuts"] = res.TransportErrors == 0 && res.StreamCuts == 0
	res.Checks["counters_equal_report"] = res.CountersChecked > 0 && len(res.CounterMismatch) == 0
	res.Checks["limit_webhooks_once"] = res.LimitHooks > 0 && res.LimitHookDups == 0 && res.HookIDDups == 0 && res.HookBadSig == 0
	res.Checks["no_duplicate_ledger_rows"] = res.LedgerRows == res.LedgerDistinct
	res.Checks["ledger_rows_equal_answers"] = int64(res.LedgerRows) == res.Charged+rampCharged.Load()
	res.Checks["reloads_ok"] = res.Reloads > 0 && res.ReloadFailures == 0
	res.Checks["rss_flat"] = res.RSSLastThird <= res.RSSFirstThird*1.10+32
	res.Pass = true
	for _, ok := range res.Checks {
		res.Pass = res.Pass && ok
	}
	return res
}

// rampCharged is the ledger's row count before the soak (the earlier scenarios' rows).
var rampCharged atomic.Int64

func rssTrend(res *soakResult) {
	var xs, ys []float64
	for _, s := range res.Samples {
		if s.T >= 120 && s.RSSMiB > 0 { // after the warm-up
			xs, ys = append(xs, float64(s.T)), append(ys, s.RSSMiB)
		}
	}
	if len(ys) < 6 {
		return
	}
	third := len(ys) / 3
	avg := func(v []float64) float64 {
		t := 0.0
		for _, x := range v {
			t += x
		}
		return t / float64(len(v))
	}
	res.RSSFirstThird, res.RSSLastThird = avg(ys[:third]), avg(ys[len(ys)-third:])
	mx, my := avg(xs), avg(ys)
	var num, den float64
	for i := range xs {
		num += (xs[i] - mx) * (ys[i] - my)
		den += (xs[i] - mx) * (xs[i] - mx)
	}
	if den > 0 {
		res.RSSSlopeMiBPerHr = num / den * 3600
	}
}

// ---------------------------------------------------------------- the ledger checks

type ratJ struct {
	Num json.Number `json:"num"`
	Den json.Number `json:"den"`
}

func ratOf(num, den string) *big.Rat {
	n, ok1 := new(big.Int).SetString(strings.Split(num, ".")[0], 10)
	d, ok2 := new(big.Int).SetString(strings.Split(den, ".")[0], 10)
	if !ok1 || !ok2 || d.Sign() == 0 {
		return nil
	}
	return new(big.Rat).SetFrac(n, d)
}

// checkLedger compares every counter row with the core's report of the ledger (GET
// /v1/admin/reports/spend by user and by account over the whole ledger: every window of this run
// holds all of its owner's rows, which is checked too), and counts the ledger's rows.
func checkLedger(res *soakResult, db *sql.DB) {
	if db == nil {
		return
	}
	db.QueryRow(`SELECT count(*), count(DISTINCT request_id) FROM ledger`).Scan(&res.LedgerRows, &res.LedgerDistinct)
	// The report twice per grouping: in the gateway's default chunks (5000 rows) joined by
	// report_merge, and in chunks ten times as large (chunk=50000, the bound: another split of the
	// groups and another merge tree). Both answers must be equal byte for byte, and the counters
	// are checked against each. (The bound keeps one core report over all the soak's rows out of
	// reach here; TestReportChunks checks merged == single on rows a single call takes.)
	report := map[string]*big.Rat{}
	single := map[string]*big.Rat{}
	res.ReportSeconds, res.ReportChunks, res.ReportSameSingle = map[string]float64{}, map[string]int{}, map[string]bool{}
	to := strconv.FormatInt(time.Now().Unix()+3600, 10)
	for _, by := range []string{"user", "account"} {
		var answers [2][]byte
		for i, q := range []string{"", "&chunk=50000"} {
			t0 := time.Now()
			b := mustAdmin("GET", "/v1/admin/reports/spend?by="+by+"&from=0&to="+to+q, nil, 200)
			var rep struct {
				Chunks int `json:"chunks"`
				Rows   []struct {
					Key         *string `json:"key"`
					ChargeExact *ratJ   `json:"charge_exact"`
				} `json:"rows"`
			}
			json.Unmarshal(b, &rep)
			var m map[string]json.RawMessage
			json.Unmarshal(b, &m)
			delete(m, "chunks")
			answers[i], _ = json.Marshal(m)
			name, into := by, report
			if i == 1 {
				name, into = by+"_chunk50000", single
			}
			res.ReportSeconds[name] = time.Since(t0).Seconds()
			res.ReportChunks[name] = rep.Chunks
			log.Printf("report by %s: %d rows in %d chunks, %.2f s", name, len(rep.Rows), rep.Chunks, res.ReportSeconds[name])
			seen := map[string]bool{}
			for _, r := range rep.Rows {
				k := "null"
				if r.Key != nil {
					k = *r.Key
				}
				if seen[k] {
					res.CounterMismatch = append(res.CounterMismatch, name+": group "+k+" twice in the report")
				}
				seen[k] = true
				if r.Key != nil && r.ChargeExact != nil {
					into[by+":"+*r.Key] = ratOf(string(r.ChargeExact.Num), string(r.ChargeExact.Den))
				}
			}
		}
		res.ReportSameSingle[by] = bytes.Equal(answers[0], answers[1])
		if !res.ReportSameSingle[by] {
			res.CounterMismatch = append(res.CounterMismatch, "report by "+by+": chunks of 5000 and of 50000 give different reports")
		}
	}
	span := map[string][2]int64{}
	rows, err := db.Query(`SELECT user_id, COALESCE(account, ''), min(time), max(time) FROM ledger GROUP BY user_id, COALESCE(account, '')`)
	if err == nil {
		for rows.Next() {
			var u, a string
			var lo, hi int64
			rows.Scan(&u, &a, &lo, &hi)
			for _, k := range []string{"user:" + u, "account:" + a} {
				if k == "account:" {
					continue
				}
				s, ok := span[k]
				if !ok || lo < s[0] {
					s[0] = lo
				}
				if hi > s[1] {
					s[1] = hi
				}
				span[k] = s
			}
		}
		rows.Close()
	}
	rows, err = db.Query(`SELECT scope, owner, limit_name, window_start, resets_at, spent_num::text, spent_den::text FROM counters`)
	if err != nil {
		res.CounterMismatch = append(res.CounterMismatch, "counters: "+err.Error())
		return
	}
	defer rows.Close()
	for rows.Next() {
		var scope, owner, limit, num, den string
		var start, resets int64
		rows.Scan(&scope, &owner, &limit, &start, &resets, &num, &den)
		k := scope + ":" + owner
		got := ratOf(num, den)
		want, want1 := report[k], single[k]
		if want == nil {
			want = new(big.Rat)
		}
		if want1 == nil {
			want1 = new(big.Rat)
		}
		res.CountersChecked++
		if s, ok := span[k]; ok && (s[0] < start || s[1] >= resets) {
			res.CounterMismatch = append(res.CounterMismatch, fmt.Sprintf("%s/%s: window [%d,%d) does not hold rows %d..%d", k, limit, start, resets, s[0], s[1]))
			continue
		}
		if got == nil || got.Cmp(want) != 0 || got.Cmp(want1) != 0 {
			res.CounterMismatch = append(res.CounterMismatch, fmt.Sprintf("%s/%s: counter %s/%s, report %s, report in chunks of 50000 %s", k, limit, num, den, want.RatString(), want1.RatString()))
		}
	}
}

// ---------------------------------------------------------------- report

func f1(v float64) string {
	if math.IsNaN(v) {
		return "-"
	}
	return strconv.FormatFloat(v, 'f', 1, 64)
}

func report(res map[string]any) string {
	var b strings.Builder
	m := res["machine"].(map[string]any)
	fmt.Fprintf(&b, "machine: %v, %v CPUs, %v GiB RAM, %v, %v; run took %v s\n\n", m["cpu"], m["cpus"], m["ram_gib"], m["os"], m["go"], res["took_seconds"])
	if r, ok := res["ramp"].(*rampResult); ok {
		fmt.Fprintf(&b, "### Non-stream ramp\n\n| target req/s | achieved req/s | requests | errors | non-200 | p50 ms | p99 ms | overhead p50 ms | overhead p95 ms | overhead p99 ms | gateway CPU cores | p99 overhead < 50 ms |\n|---|---|---|---|---|---|---|---|---|---|---|---|\n")
		for _, s := range r.Steps {
			fmt.Fprintf(&b, "| %d | %.0f | %d | %d | %d | %s | %s | %s | %s | %s | %.2f | %v |\n", s.Target, s.Achieved, s.Requests, s.Errors, s.Non200,
				f1(s.P50), f1(s.P99), f1(s.OverP50), f1(s.OverP95), f1(s.OverP99), s.GatewayCPU, s.Pass)
		}
		fmt.Fprintf(&b, "\nsustained: %d req/s\n\n", r.Sustained)
	}
	if s, ok := res["streams"].(*streamsResult); ok {
		fmt.Fprintf(&b, "### Concurrent streams\n\n| target | peak active (gateway) | peak active (client) | completed | errors | non-200 | TTFB overhead p50/p99 ms | total overhead p50/p99 ms | peak RSS MiB | peak goroutines |\n|---|---|---|---|---|---|---|---|---|---|\n")
		fmt.Fprintf(&b, "| %d | %.0f | %d | %d | %d | %d | %s / %s | %s / %s | %.0f | %.0f |\n\n", s.Target, s.PeakActive, s.PeakClient, s.Completed, s.Errors, s.Non200,
			f1(s.TTFBOverP50), f1(s.TTFBOverP99), f1(s.TotalOverP50), f1(s.TotalOverP99), s.GatewayRSSMiB, s.Goroutines)
	}
	if s, ok := res["soak"].(*soakResult); ok {
		fmt.Fprintf(&b, "### Soak (%d s, %d users)\n\n| t (s) | RSS MiB | goroutines | DB open (pool) | DB in use | PG connections | handles live | webhook pending | streams active | requests | errors | 5xx |\n|---|---|---|---|---|---|---|---|---|---|---|---|\n", s.Seconds, s.Users)
		for _, x := range s.Samples {
			fmt.Fprintf(&b, "| %d | %.0f | %.0f | %.0f | %.0f | %d | %.0f | %.0f | %.0f | %d | %d | %d |\n", x.T, x.RSSMiB, x.Goroutines, x.DBOpen, x.DBInUse, x.PGConns,
				x.Handles, x.HookQueue, x.Streams, x.Requests, x.Errors, x.Status5xx)
		}
		st, _ := json.Marshal(s.ByStatus)
		wh, _ := json.Marshal(s.Webhooks)
		fmt.Fprintf(&b, "\nrequests %d by status %s; transport errors %d; stream cuts %d; 5xx %d; reloads %d (failed %d); admin changes %d; non-stream overhead p50 %s ms p99 %s ms\n",
			s.Requests, st, s.TransportErrors, s.StreamCuts, s.Status5xx, s.Reloads, s.ReloadFailures, s.AdminChanges, f1(s.OverheadP50), f1(s.OverheadP99))
		fmt.Fprintf(&b, "webhooks received %s; limit webhooks %d distinct, duplicates %d; delivery id duplicates %d; bad signatures %d\n", wh, s.LimitHooks, s.LimitHookDups, s.HookIDDups, s.HookBadSig)
		fmt.Fprintf(&b, "ledger rows %d (distinct request ids %d); answered and charged by the client's count %d (+ earlier scenarios %d); counters checked %d, mismatches %d\n",
			s.LedgerRows, s.LedgerDistinct, s.Charged, rampCharged.Load(), s.CountersChecked, len(s.CounterMismatch))
		for i, mm := range s.CounterMismatch {
			if i < 10 {
				fmt.Fprintf(&b, "  mismatch: %s\n", mm)
			}
		}
		fmt.Fprintf(&b, "RSS after warm-up: first third %.1f MiB, last third %.1f MiB, slope %.1f MiB/hour\n\n", s.RSSFirstThird, s.RSSLastThird, s.RSSSlopeMiBPerHr)
		keys := make([]string, 0, len(s.Checks))
		for k := range s.Checks {
			keys = append(keys, k)
		}
		sort.Strings(keys)
		for _, k := range keys {
			fmt.Fprintf(&b, "check %-32s %v\n", k, s.Checks[k])
		}
		fmt.Fprintf(&b, "soak pass: %v\n", s.Pass)
	}
	return b.String()
}
