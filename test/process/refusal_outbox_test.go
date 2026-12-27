package process

import (
	"bytes"
	"encoding/json"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testproc"
)

// A configured refusal webhook must be durable before its admission response is sent.
// Interrupt just the outbox insert, not reads, upstream calls or webhook delivery.
func TestRefusalOutboxCommit(t *testing.T) {
	up := &mock.Upstream{}
	us := httptest.NewServer(up)
	defer us.Close()
	recv := newHookRecv()
	hs := httptest.NewServer(recv)
	defer hs.Close()
	dir := t.TempDir()
	db := dbFor(t, dir)
	p := outboxGateway(t, testproc.Build(t), dir, us.URL, hs.URL, db, 55, true)
	mkUser(t, p, "probe", "pro")
	for i := range 9 {
		if st, _ := chatAs(t, p, "probe", "cheap", "tokens:5000000 fixture"); st != http.StatusOK {
			t.Fatalf("setup %d: status %d", i, st)
		}
	}
	if !waitUntil(15*time.Second, func() bool { return allDelivered(t, recv, db) }) {
		t.Fatal("setup did not drain")
	}
	st, err := store.Open(db)
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	exec := func(sql string) {
		t.Helper()
		if _, err := st.DB.Exec(sql); err != nil {
			t.Fatal(err)
		}
	}
	if st.Dialect == "postgres" {
		exec(`CREATE FUNCTION fail_refusal() RETURNS trigger AS $$ BEGIN RAISE EXCEPTION 'injected outbox failure'; END $$ LANGUAGE plpgsql`)
		exec(`CREATE TRIGGER reject_refusal BEFORE INSERT ON webhook_outbox FOR EACH ROW WHEN (NEW.event = 'request.refused') EXECUTE FUNCTION fail_refusal()`)
	} else {
		exec(`CREATE TRIGGER reject_refusal BEFORE INSERT ON webhook_outbox WHEN NEW.event = 'request.refused' BEGIN SELECT RAISE(ABORT, 'injected outbox failure'); END`)
	}
	request := func() (int, string, string) {
		t.Helper()
		status, body, id := chatAsID(t, p, "probe", "cheap", "over limit")
		var reply struct{ Error struct{ Code string } }
		if id == "" || json.Unmarshal(body, &reply) != nil || bytes.Contains(body, []byte("injected outbox failure")) {
			t.Fatal("missing ID or unsafe error response")
		}
		return status, reply.Error.Code, id
	}
	badStatus, badCode, badID := request()
	if st.Dialect == "postgres" {
		exec(`DROP TRIGGER reject_refusal ON webhook_outbox`)
	} else {
		exec(`DROP TRIGGER reject_refusal`)
	}
	okStatus, okCode, okID := request()
	if okStatus != http.StatusPaymentRequired || okCode != "limit_reached" || badID == okID {
		t.Fatalf("after recovery: %d %s", okStatus, okCode)
	}
	if !waitUntil(15*time.Second, func() bool { return allDelivered(t, recv, db) }) {
		t.Fatal("outbox did not drain")
	}
	byID := map[string]int{}
	for _, x := range recv.all() {
		if x.event == "request.refused" && x.status == 204 {
			byID[x.reqID]++
		}
	}
	rows := len(ledgerIDs(t, db))
	t.Logf("%s: insert failed: HTTP %d %s, %d event(s); recovered: HTTP %d %s, %d event(s); ledger rows: %d, upstream calls: %d", st.Dialect, badStatus, badCode, byID[badID], okStatus, okCode, byID[okID], rows, up.Calls.Load())
	if rows != 9 || up.Calls.Load() != 9 || len(byID) != 1 || byID[okID] != 1 || byID[badID] != 0 {
		t.Fatal("unexpected charge, upstream call or refusal event")
	}
	if badStatus != http.StatusServiceUnavailable || badCode != "store_unavailable" {
		t.Fatal("the gateway reported an admission refusal even though its event was not recorded")
	}
}
