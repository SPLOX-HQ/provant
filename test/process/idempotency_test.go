package process

import (
	"fmt"
	"net/http/httptest"
	"strings"
	"sync"
	"testing"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/testdb"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// TestIdempotencyReplicas: two replicas on one Postgres database; the same Idempotency-Key sent to
// both at once (20 rounds, a fresh key each) gives one 200 and one 409 idempotency_key_reused per
// round, and one upstream call. The key's row is unique per (user, key) in the shared database,
// so the replicas cannot both take it.
func TestIdempotencyReplicas(t *testing.T) {
	if testdb.Backend() != "postgres" {
		t.Skip("needs PROVANT_TEST_DB=postgres://...")
	}
	db := testdb.URL(t)
	bin := testproc.Build(t)
	up := &mock.Upstream{}
	us := httptest.NewServer(up)
	defer us.Close()
	dir := t.TempDir()
	cfg := testproc.Config(t, dir, us.URL, "")
	env := []string{"PROVANT_DB=" + db, "PROVANT_ADMIN_TOKEN=" + adminTok}
	a := testproc.Start(t, bin, cfg, testproc.Addr(t, 70), env...)
	b := testproc.Start(t, bin, cfg, testproc.Addr(t, 71), env...)
	if st, body := call(t, a, "POST", "/v1/admin/users", adminTok, map[string]any{"id": "alice", "plan": "pro"}); st != 201 {
		t.Fatalf("user: %d %s", st, body)
	}
	body := map[string]any{"model": "cheap", "max_tokens": 20, "user": "alice", "messages": []any{map[string]any{"role": "user", "content": "hi"}}}
	for round := 0; round < 20; round++ {
		key := fmt.Sprintf("replicas-%d", round)
		calls := up.Calls.Load()
		var wg sync.WaitGroup
		sts := make([]int, 2)
		outs := make([]string, 2)
		for i, p := range []*testproc.Proc{a, b} {
			wg.Add(1)
			go func(i int, p *testproc.Proc) {
				defer wg.Done()
				st, out := call(t, p, "POST", "/v1/chat/completions", appKey, body, "Idempotency-Key", key)
				sts[i], outs[i] = st, string(out)
			}(i, p)
		}
		wg.Wait()
		ok, reused := 0, 0
		for i := range sts {
			switch {
			case sts[i] == 200:
				ok++
			case sts[i] == 409 && strings.Contains(outs[i], "idempotency_key_reused"):
				reused++
			default:
				t.Fatalf("round %d: %d %s", round, sts[i], outs[i])
			}
		}
		if ok != 1 || reused != 1 || up.Calls.Load()-calls != 1 {
			t.Fatalf("round %d: %d x 200, %d x 409, %d upstream calls (want 1, 1, 1)", round, ok, reused, up.Calls.Load()-calls)
		}
	}
	t.Log("PASS two replicas on one Postgres, the same Idempotency-Key to both at once, 20 rounds: one 200 and one 409 idempotency_key_reused each, one upstream call each")
}
