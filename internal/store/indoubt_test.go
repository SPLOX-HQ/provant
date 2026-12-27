package store_test

import (
	"bytes"
	"context"
	"net"
	"net/url"
	"sync/atomic"
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// TestCommitInDoubt: the answer to a COMMIT that does not come in time does not say what became of the
// charge; the ledger does. A charge the database carried out is a charge, with no error; one it did
// not is an error and no row.
func TestCommitInDoubt(t *testing.T) {
	if testdb.Backend() != "postgres" {
		t.Skip("a commit over a network: Postgres only")
	}
	direct := testdb.URL(t)
	u, err := url.Parse(direct)
	if err != nil {
		t.Fatal(err)
	}
	server := u.Host
	front, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	defer front.Close()
	const pass, loseAnswer, loseCommit = 0, 1, 2
	var fault, lost atomic.Int32
	go func() {
		for {
			client, err := front.Accept()
			if err != nil {
				return
			}
			go func() {
				db, err := net.Dial("tcp", server)
				if err != nil {
					client.Close()
					return
				}
				var mute atomic.Bool
				go func() { // the database's answers
					b := make([]byte, 64<<10)
					for {
						n, err := db.Read(b)
						if err != nil {
							client.Close()
							return
						}
						if !mute.Load() {
							client.Write(b[:n])
						}
					}
				}()
				b := make([]byte, 64<<10)
				for {
					n, err := client.Read(b)
					if err != nil {
						db.Close()
						return
					}
					if !mute.Load() && bytes.Contains(b[:n], []byte("commit\x00")) {
						if f := fault.Swap(pass); f != pass {
							mute.Store(true)
							lost.Add(1)
							if f == loseCommit {
								continue
							}
						}
					}
					db.Write(b[:n])
				}
			}()
		}
	}()
	u.Host = front.Addr().String()
	s, err := store.Open(u.String())
	if err != nil {
		t.Fatal(err)
	}
	defer s.Close()
	s.CallTimeout = 700 * time.Millisecond
	ctx := context.Background()
	charge := func(id string) store.BatchEvent {
		return store.BatchEvent{Record: id, Keys: []string{store.RecordKey(id)}, Fn: func(tx *store.Tx) error {
			return tx.Apply([]store.Write{{InsertRecord: &store.RecordRow{Record: record(id, nil), Time: 1500}}}, false, 1500)
		}}
	}
	for i, c := range []struct {
		name  string
		fault int32
		there bool
	}{{"carried out, the answer lost", loseAnswer, true}, {"never carried out", loseCommit, false}, {"answered", pass, true}} {
		ids := []string{"doubt-" + itoa(i) + "-a", "doubt-" + itoa(i) + "-b"}
		before := lost.Load()
		fault.Store(c.fault)
		errs := s.LedgerBatch(ctx, []store.BatchEvent{charge(ids[0]), charge(ids[1])})
		if (lost.Load() > before) != (c.fault != pass) {
			t.Fatalf("%s: the fault did not happen", c.name)
		}
		for k, id := range ids {
			var rows int
			if err := s.DB.QueryRow(`select count(*) from ledger where request_id = $1`, id).Scan(&rows); err != nil {
				t.Fatal(err)
			}
			if (errs[k] == nil) != c.there || (rows == 1) != c.there {
				t.Errorf("%s: %s has %d rows and the answer %v", c.name, id, rows, errs[k])
			}
		}
	}
}
