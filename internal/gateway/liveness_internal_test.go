package gateway

import (
	"context"
	"encoding/json"
	"net/http/httptest"
	"testing"
	"testing/synctest"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

func TestLivenessOnlyDeadlines(t *testing.T) {
	var lim Limits
	if err := json.Unmarshal([]byte(`{"liveness_only":true,"upstream_header_timeout_seconds":3,"stream_idle_timeout_seconds":2}`), &lim); err != nil {
		t.Fatal(err)
	}
	lim = lim.withDefaults()
	defaults := Limits{}.withDefaults()
	if defaults.StreamMaxSecs != 3600 || defaults.UpstreamTimeoutSecs != 600 || defaults.StreamIdleSecs != 120 || defaults.UpstreamHeaderSecs != 120 {
		t.Fatal("default limits changed")
	}
	synctest.Test(t, func(t *testing.T) {
		parent, stop := context.WithCancel(context.Background())
		defer stop()
		plain, release := attemptContext(parent, lim, lim.UpstreamTimeoutSecs)
		defer release()
		if _, ok := plain.Deadline(); ok {
			t.Error("hard deadline on nonstream")
		}
		bounded, stopBounded := attemptContext(parent, defaults, defaults.UpstreamTimeoutSecs)
		defer stopBounded()
		boundedStream, stopStream, _ := streamContext(parent, defaults)
		defer stopStream()
		if d, ok := boundedStream.Deadline(); !ok || time.Until(d) != time.Hour {
			t.Error("wrong default stream deadline")
		}
		if d, ok := bounded.Deadline(); !ok || time.Until(d) != 10*time.Minute {
			t.Error("wrong default nonstream deadline")
		}
		stream, cancel, watch := streamContext(parent, lim)
		defer cancel()
		if _, ok := stream.Deadline(); ok {
			t.Error("hard deadline on live stream")
		}
		time.Sleep(2 * time.Second)
		if stream.Err() != nil {
			t.Fatal("early first-byte timeout")
		}
		for range 3700 {
			watch.Reset(secs(lim.StreamIdleSecs))
			time.Sleep(time.Second)
		}
		if stream.Err() != nil {
			t.Error("progressing stream cancelled")
		}
		time.Sleep(2 * time.Second)
		if context.Cause(stream) != context.DeadlineExceeded {
			t.Error("missing idle timeout")
		}
		first, end, _ := streamContext(parent, lim)
		defer end()
		time.Sleep(4 * time.Second)
		if context.Cause(first) != context.DeadlineExceeded {
			t.Error("missing first-byte timeout")
		}
		live, finish, _ := streamContext(parent, lim)
		defer finish()
		stop()
		if live.Err() != context.Canceled || plain.Err() != context.Canceled {
			t.Error("lost caller cancellation")
		}
	})
}

func TestLivenessHeartbeatAcrossReplicas(t *testing.T) {
	url := testdb.URL(t)
	open := func() *store.Store {
		db, err := store.Open(url)
		if err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { db.Close() })
		return db
	}
	s := &Server{Store: open()}
	// Production SQLite runs one replica and serializes writes on its single
	// connection. PostgreSQL also exercises recovery by a different replica.
	replica := s.Store
	if replica.Dialect == "postgres" {
		replica = open()
	}
	client := &walletClient{postpaid: true, destination: "local", heartbeatInterval: 10 * time.Millisecond}
	c := &call{ns: &state{wallet: client, pricing: &pricePlan{version: "v1"}}, requestID: "live", route: "r",
		principal: &principal{User: "user", Account: "account"}}
	ctx, cancel := context.WithCancel(t.Context())
	if !s.beginSettlement(ctx, httptest.NewRecorder(), c, nil, "") {
		cancel()
		t.Fatal("admission failed")
	}
	cancel() // the downstream has gone; the store work has not finished
	defer func() {
		stop := c.stopHeartbeat
		if stop == nil {
			t.Error("no heartbeat to stop")
			return
		}
		stopped := false
		c.stopHeartbeat = func() { stop(); stopped = true }
		c.booked = true
		s.closeSettlement(c)
		if !stopped {
			stop()
			t.Error("booked call did not join heartbeat")
		}
	}()
	for range 2 {
		if _, err := replica.DB.Exec(`UPDATE settlements SET updated_at=1 WHERE request_id='live'`); err != nil {
			t.Fatal(err)
		}
		before := time.Now().Add(-26 * time.Hour).Unix()
		until := time.Now().Add(2 * time.Second)
		for {
			var ts int64
			if err := replica.DB.QueryRow(`SELECT updated_at FROM settlements WHERE request_id='live'`).Scan(&ts); err != nil {
				t.Fatal(err)
			}
			if ts > before {
				break
			}
			if time.Now().After(until) {
				t.Fatal("heartbeat did not renew the admission")
			}
			time.Sleep(5 * time.Millisecond)
		}
		if err := replica.RecoverStaleSettlements(t.Context(), "local", 26*time.Hour); err != nil {
			t.Fatal(err)
		}
		var state string
		if err := replica.DB.QueryRow(`SELECT state FROM settlements WHERE request_id='live'`).Scan(&state); err != nil || state != "admitted" {
			t.Fatalf("live call recovered: %q, %v", state, err)
		}
	}
}

func TestLivenessOnlyOverrides(t *testing.T) {
	for _, raw := range []string{
		`{"liveness_only":true,"upstream_timeout_seconds":600}`,
		`{"liveness_only":true,"stream_max_seconds":3600}`,
		`{"liveness_only":true,"stream_max_seconds":-1}`,
	} {
		var lim Limits
		if err := json.Unmarshal([]byte(raw), &lim); err == nil {
			t.Errorf("accepted conflicting limits: %s", raw)
		}
	}
}
