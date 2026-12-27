package gateway

import (
	"fmt"
	"math"
	"os"
	"strconv"
)

// The stream content cap: the most content one stream may forward to its client,
// PROVANT_MAX_STREAM_CONTENT_MB (default 32, 0 = no cap). The core's stream session keeps
// reasoning texts and tool-call arguments whole until the stream ends, at several times their
// size, so a provider that streams without end (broken or hostile) would otherwise grow one
// session until the gateway (lib mode) or the machine ran out of memory. Content is what the
// session's report counts as forwarded (StreamState.forwarded: the UTF-8 bytes of text, reasoning,
// a tool call's name and each argument fragment, never ids, JSON or SSE framing). A stream that
// goes over the cap is cut: the provider's connection is closed, the session is ended as a cut
// is, the stream is charged as any stream cut after content (the provider's counts where it
// reported them, the core's estimate for the rest), and the client's stream ends with the error
// event stream_too_large instead of its terminal event. The ledger row, the log line and
// provant_streams_total{end="too_large"} say why it ended.

const (
	streamContentEnv       = "PROVANT_MAX_STREAM_CONTENT_MB"
	streamContentDefaultMB = 32
)

// StreamContentCap is PROVANT_MAX_STREAM_CONTENT_MB in bytes: 32 MiB when it is unset, 0 for no
// cap. A value that is not a whole number of MiB of 0 or more (negative, fractional, empty, not a
// number) is an error: the gateway refuses to start with it (cmd/provant, New).
func StreamContentCap() (int64, error) {
	v, ok := os.LookupEnv(streamContentEnv)
	if !ok {
		return streamContentDefaultMB << 20, nil
	}
	n, err := strconv.ParseInt(v, 10, 64)
	if err != nil || n < 0 || n > math.MaxInt64>>20 {
		return 0, fmt.Errorf("%s=%q: must be a whole number of MiB, 0 (no cap) or more; unset, it is %d",
			streamContentEnv, v, streamContentDefaultMB)
	}
	return n << 20, nil
}

// streamContentCap is the cap a stream starts with (checked at start: an invalid value never gets
// this far, and would read as the default).
func streamContentCap() int64 {
	n, err := StreamContentCap()
	if err != nil {
		return streamContentDefaultMB << 20
	}
	return n
}
