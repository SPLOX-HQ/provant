// mockupstream serves the fake provider of internal/mock on $MOCK_LISTEN (default :9100).
//
//	MOCK_LATENCY_MS  non-stream answer time (default 0)
//	MOCK_TTFT_MS     a stream's first event (default 0)
//	MOCK_CHUNKS      content pieces of a stream (default 2)
//	MOCK_STREAM_MS   a stream's whole time (default 0)
package main

import (
	"log"
	"net/http"
	"os"
	"strconv"
	"time"

	"github.com/SPLOX-HQ/provant/internal/mock"
)

func ms(k string) time.Duration {
	n, _ := strconv.Atoi(os.Getenv(k))
	return time.Duration(n) * time.Millisecond
}

func main() {
	addr := os.Getenv("MOCK_LISTEN")
	if addr == "" {
		addr = ":9100"
	}
	chunks, _ := strconv.Atoi(os.Getenv("MOCK_CHUNKS"))
	u := &mock.Upstream{Latency: ms("MOCK_LATENCY_MS"), TTFT: ms("MOCK_TTFT_MS"), Chunks: chunks, StreamDur: ms("MOCK_STREAM_MS")}
	log.Printf("mock upstream listening %s (latency %v, ttft %v, chunks %d, stream %v)", addr, u.Latency, u.TTFT, u.Chunks, u.StreamDur)
	hs := &http.Server{Addr: addr, Handler: u, ReadHeaderTimeout: 10 * time.Second}
	log.Fatal(hs.ListenAndServe())
}
