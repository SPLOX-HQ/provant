package gateway

import (
	"crypto/hmac"
	"crypto/sha256"
	"encoding/hex"
)

// Webhooks are signed with HMAC-SHA256 and delivered at least once from the outbox (outbox.go).
// Each POST carries:
//
//	X-Provant-Event:     the event name
//	X-Provant-Delivery:  the event id (the same on every attempt)
//	X-Provant-Timestamp: unix seconds of this attempt
//	X-Provant-Signature: v1=<hex HMAC-SHA256(secret, timestamp + "." + body)>

// Sign is the signature of a body at a timestamp.
func Sign(secret, ts string, body []byte) string {
	m := hmac.New(sha256.New, []byte(secret))
	m.Write([]byte(ts + "."))
	m.Write(body)
	return "v1=" + hex.EncodeToString(m.Sum(nil))
}

// Verify checks a signature header (constant time).
func Verify(secret, ts, sig string, body []byte) bool {
	return hmac.Equal([]byte(Sign(secret, ts, body)), []byte(sig))
}
