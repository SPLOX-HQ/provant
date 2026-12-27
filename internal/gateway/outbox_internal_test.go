package gateway

import (
	"testing"
	"time"

	"github.com/SPLOX-HQ/provant/internal/store"
	"github.com/SPLOX-HQ/provant/internal/testdb"
)

// TestOutboxStopFirst: a stop that comes while the outbox looks for events ends it there, though it was
// woken meanwhile too. With a slow database each look more is seconds of the stop.
func TestOutboxStopFirst(t *testing.T) {
	st, err := store.Open(testdb.URL(t))
	if err != nil {
		t.Fatal(err)
	}
	defer st.Close()
	for range 30 {
		looks, looking, stopping := 0, make(chan struct{}), make(chan struct{})
		o := NewOutbox(st, func() (string, string) {
			if looks++; looks == 1 {
				close(looking)
				<-stopping
			}
			return "", ""
		})
		<-looking
		o.Wake()
		go o.Close(time.Second)
		<-o.quit
		close(stopping)
		<-o.done
		if looks != 1 {
			t.Fatalf("the outbox looked for events %d times more after the stop", looks-1)
		}
	}
}
