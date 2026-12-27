// Package process runs provant as a real process for what needs one: SIGHUP reloads, SIGTERM
// and SIGINT drains, kill -9, restarts and refused starts (internal/testproc).
//
//	go test ./test/process/                                  (SQLite)
//	PROVANT_TEST_DB=postgres://... go test ./test/process/  (Postgres where a test needs it)
package process

import (
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"os"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/testproc"
)

const (
	appKey     = "sk-app-e2e"
	hookSecret = "e2e-hook-secret"
	adminTok   = "process-test-admin-token-0123456789"
)

func TestMain(m *testing.M) {
	code := m.Run()
	testproc.Cleanup()
	os.Exit(code)
}

// call sends method path with a bearer and an optional JSON body to the process: status and body.
func call(t *testing.T, p *testproc.Proc, method, path, bearer string, body any, hdr ...string) (int, []byte) {
	t.Helper()
	status, data, _ := callWithID(t, p, method, path, bearer, body, hdr...)
	return status, data
}

// callWithID also returns the gateway's request ID for matching ledger and webhook events.
func callWithID(t *testing.T, p *testproc.Proc, method, path, bearer string, body any, hdr ...string) (int, []byte, string) {
	t.Helper()
	var rd io.Reader
	if body != nil {
		b, _ := json.Marshal(body)
		rd = bytes.NewReader(b)
	}
	req, _ := http.NewRequest(method, p.URL(path), rd)
	if bearer != "" {
		req.Header.Set("Authorization", "Bearer "+bearer)
	}
	req.Header.Set("content-type", "application/json")
	for i := 0; i+1 < len(hdr); i += 2 {
		req.Header.Set(hdr[i], hdr[i+1])
	}
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		return 0, []byte(err.Error()), ""
	}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	if err != nil {
		return 0, []byte(err.Error()), ""
	}
	return resp.StatusCode, b, resp.Header.Get("X-Request-Id")
}
