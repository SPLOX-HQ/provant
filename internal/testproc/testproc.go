// Package testproc runs provant as a child process, for the tests that need a real process:
// signals (SIGHUP, SIGTERM, SIGINT), kill -9, restarts and replicas.
//
// Ports are fixed: ACCEPT_PORT_BASE (default 8400) plus an offset each caller names. Offsets
// 0-39 belong to the scripts (scripts/ports.sh), 40-89 to these tests:
//
//	40-42 test/process TestAdminTokenFileRotation
//	45-47 test/process TestDrain*
//	50-51 test/process TestStreamEnd*
//	55-57 test/process TestOutbox*
//	60-62 test/process TestPlan*
//	65    test/process TestExampleKeyStart
//	70-71 test/process TestIdempotencyReplicas
//	75    test/process TestExecSessionRestartE2E
//	76    test/process TestUpstreamBodyCapRSS
//	77    test/process TestSortedConfigStarts
//	78    test/process TestBytesPerTokenRefused
//	79    test/process TestBigStreamRSS
//	80-81 test/process TestStreamCapRSS, TestStreamContentCapStart
//	82    test/process TestSessionMemoryRSS
//	80-89 test/replicas TestTwoReplicas, on the first free ones
//
// The tests of test/process run one after another. test/replicas shares 80-82 with them.
package testproc

import (
	"bytes"
	"fmt"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/envint"
)

// Root is the module root: the nearest directory upward from the working directory holding go.mod.
func Root(t testing.TB) string {
	d, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	for {
		if _, err := os.Stat(filepath.Join(d, "go.mod")); err == nil {
			return d
		}
		p := filepath.Dir(d)
		if p == d {
			t.Fatal("no go.mod above the working directory")
		}
		d = p
	}
}

var (
	buildMu  sync.Mutex
	builtBin = map[string]string{}
)

// Build is cmd/provant built once per test binary into a directory of its own (removed by
// Cleanup, which each test package's TestMain calls). With PROVANT_TESTPROC_RACE=1 it is built
// with -race: a data race makes the process exit 66, which fails the tests that expect exit 0.
func Build(t testing.TB) string {
	buildMu.Lock()
	defer buildMu.Unlock()
	root := Root(t)
	if b, ok := builtBin[root]; ok {
		return b
	}
	dir, err := os.MkdirTemp("", "provant-testproc-")
	if err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(dir, "provant")
	cmd := exec.Command("go", append(RaceFlag(), "-o", bin, "./cmd/provant")...)
	cmd.Dir = root
	if out, err := cmd.CombinedOutput(); err != nil {
		os.RemoveAll(dir)
		t.Fatalf("build provant: %v\n%s", err, out)
	}
	builtBin[root] = bin
	return bin
}

// RaceFlag is the go build command and its flags: "build", and "-race" with PROVANT_TESTPROC_RACE=1.
func RaceFlag() []string {
	if os.Getenv("PROVANT_TESTPROC_RACE") == "1" {
		return []string{"build", "-race"}
	}
	return []string{"build"}
}

// Cleanup removes the binaries Build made.
func Cleanup() {
	buildMu.Lock()
	defer buildMu.Unlock()
	for k, b := range builtBin {
		os.RemoveAll(filepath.Dir(b))
		delete(builtBin, k)
	}
}

// Base is the first port of the range: ACCEPT_PORT_BASE, else 8400 (read through envint, as every
// integer setting is).
func Base() int {
	return envint.Get("ACCEPT_PORT_BASE", 8400, 1)
}

// Addr is 127.0.0.1:<Base()+offset>; it fails the test when the port is taken.
func Addr(t testing.TB, offset int) string {
	a := fmt.Sprintf("127.0.0.1:%d", Base()+offset)
	for i := 0; ; i++ {
		l, err := net.Listen("tcp", a)
		if err == nil {
			l.Close()
			return a
		}
		if i == 50 {
			t.Fatalf("port %s is taken: %v", a, err)
		}
		time.Sleep(100 * time.Millisecond) // a process of an earlier test may still be closing it
	}
}

// Config writes the e2e fixture (internal/gateway/testdata/e2e.json) with the upstream and hook
// URLs and a provider key file to dir/provant.json, then the replacements (pairs of old, new),
// and returns its path. Edited as text: the core reads the config as written.
func Config(t testing.TB, dir, upstream, hook string, replace ...string) string {
	raw, err := os.ReadFile(filepath.Join(Root(t), "internal/gateway/testdata/e2e.json"))
	if err != nil {
		t.Fatal(err)
	}
	keyFile := filepath.Join(dir, "mock.key")
	os.WriteFile(keyFile, []byte("mock-provider-key\n"), 0o600)
	text := strings.NewReplacer("MOCK_URL", upstream, "HOOK_URL", hook, "MOCK_KEY_FILE", keyFile).Replace(string(raw))
	for i := 0; i+1 < len(replace); i += 2 {
		if !strings.Contains(text, replace[i]) {
			t.Fatalf("e2e.json changed shape: %q not found", replace[i])
		}
		text = strings.Replace(text, replace[i], replace[i+1], 1)
	}
	p := filepath.Join(dir, "provant.json")
	if err := os.WriteFile(p, []byte(text), 0o600); err != nil {
		t.Fatal(err)
	}
	return p
}

// Proc is a running provant.
type Proc struct {
	Addr string
	cmd  *exec.Cmd
	mu   sync.Mutex
	log  bytes.Buffer
	done chan struct{}
	err  error
}

type logWriter struct{ p *Proc }

func (w logWriter) Write(b []byte) (int, error) {
	w.p.mu.Lock()
	defer w.p.mu.Unlock()
	return w.p.log.Write(b)
}

// Start runs bin with the config and env (appended to this process's environment, with
// PROVANT_LISTEN=addr), and waits until /healthz answers. The process is stopped (SIGKILL) at the
// end of the test when it still runs.
func Start(t testing.TB, bin, cfg, addr string, env ...string) *Proc {
	p := StartNoWait(t, bin, cfg, addr, env...)
	if !p.WaitHealthy(30 * time.Second) {
		t.Fatalf("provant on %s did not answer /healthz:\n%s", addr, p.Log())
	}
	return p
}

// StartNoWait is Start without waiting for /healthz (a start that must fail).
func StartNoWait(t testing.TB, bin, cfg, addr string, env ...string) *Proc {
	cmd := exec.Command(bin, cfg)
	// The test configs use sk-app-e2e, a key published in the repository: allowed on loopback
	// with PROVANT_ALLOW_EXAMPLE_KEYS=1; a caller's env may override it.
	cmd.Env = append(append(os.Environ(), "PROVANT_LISTEN="+addr, "PROVANT_ALLOW_EXAMPLE_KEYS=1"), env...)
	p := &Proc{Addr: addr, cmd: cmd, done: make(chan struct{})}
	cmd.Stdout, cmd.Stderr = logWriter{p}, logWriter{p}
	if err := cmd.Start(); err != nil {
		t.Fatal(err)
	}
	go func() { p.err = cmd.Wait(); close(p.done) }()
	t.Cleanup(func() {
		select {
		case <-p.done:
		default:
			cmd.Process.Kill()
			<-p.done
		}
		// A process built with -race (PROVANT_TESTPROC_RACE=1) reports a data race in its log.
		if l := p.Log(); strings.Contains(l, "WARNING: DATA RACE") {
			t.Errorf("provant on %s: data race:\n%s", addr, l)
		}
	})
	return p
}

// WaitHealthy polls /healthz until it answers 200 or d passes (false), or the process ends.
func (p *Proc) WaitHealthy(d time.Duration) bool {
	end := time.Now().Add(d)
	for time.Now().Before(end) {
		select {
		case <-p.done:
			return false
		default:
		}
		if r, err := http.Get("http://" + p.Addr + "/healthz"); err == nil {
			r.Body.Close()
			if r.StatusCode == 200 {
				return true
			}
		}
		time.Sleep(50 * time.Millisecond)
	}
	return false
}

// URL is the gateway's URL of path.
func (p *Proc) URL(path string) string { return "http://" + p.Addr + path }

// Signal sends sig to the process.
func (p *Proc) Signal(sig os.Signal) { p.cmd.Process.Signal(sig) }

// Kill is kill -9.
func (p *Proc) Kill() { p.cmd.Process.Signal(syscall.SIGKILL) }

// Pid is the process id.
func (p *Proc) Pid() int { return p.cmd.Process.Pid }

// Wait waits up to d for the process to end: its exit code (-1 when killed by a signal) and true,
// or false when it still runs.
func (p *Proc) Wait(d time.Duration) (int, bool) {
	select {
	case <-p.done:
		return p.cmd.ProcessState.ExitCode(), true
	case <-time.After(d):
		return 0, false
	}
}

// Exited tells whether the process has ended.
func (p *Proc) Exited() bool {
	select {
	case <-p.done:
		return true
	default:
		return false
	}
}

// Log is what the process wrote so far (stdout and stderr).
func (p *Proc) Log() string {
	p.mu.Lock()
	defer p.mu.Unlock()
	return p.log.String()
}
