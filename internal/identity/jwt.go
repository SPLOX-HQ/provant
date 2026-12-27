package identity

import (
	"crypto/ed25519"
	"encoding/base64"
	"errors"
	"strings"
	"time"
)

const maxToken = 16 << 10

var (
	errToken = errors.New("identity: invalid bearer token")
	errKeys  = errors.New("identity: unavailable or invalid JWKS file")
	errJudge = errors.New("identity: claims not judged")
	rawURL   = base64.RawURLEncoding.Strict()
)

// Unavailable distinguishes a failure of the gateway's own from caller authentication failure.
func Unavailable(err error) bool { return err == errKeys || err == errJudge }

func decodeSegment(s string) []byte {
	// Even Strict ignores CR and LF.
	if strings.ContainsAny(s, "\r\n") {
		return nil
	}
	b, err := rawURL.DecodeString(s)
	if err != nil {
		return nil
	}
	return b
}

func validKid(kid string) bool {
	if len(kid) == 0 || len(kid) > 128 {
		return false
	}
	for _, r := range kid {
		if r < '!' || r > '~' {
			return false
		}
	}
	return true
}

// Verify authenticates a compact, signed JWT locally. Only the mounted key
// set is authoritative; JOSE extensions and token-supplied keys are forbidden.
func (c *Client) Verify(raw string, now time.Time) error {
	if len(raw) > maxToken {
		return errToken
	}
	header, rest, _ := strings.Cut(raw, ".")
	payload, signature, ok := strings.Cut(rest, ".")
	if !ok || len(header) > 2048 || len(signature) != rawURL.EncodedLen(ed25519.SignatureSize) {
		return errToken
	}
	h := parseObject(decodeSegment(header))
	kid := h.text("kid")
	if h["alg"] != "EdDSA" || !validKid(kid) || !h.only("alg", "kid", "typ") {
		return errToken
	}
	if _, ok := h["typ"]; ok && !strings.EqualFold(h.text("typ"), "JWT") && !strings.EqualFold(h.text("typ"), "at+jwt") {
		return errToken
	}
	sig := decodeSegment(signature)
	if len(sig) != ed25519.SignatureSize || payload == "" {
		return errToken
	}
	keys := c.jwks.current()
	if keys == nil {
		return errKeys
	}
	key := keys[kid]
	if key == nil || !ed25519.Verify(key, []byte(raw[:len(header)+1+len(payload)]), sig) {
		return errToken
	}
	// Only parse the larger JSON payload once its signature is authentic.
	var a struct{ Holds bool }
	if c.judge.RunJSON("token", map[string]any{"issuer": c.config.Issuer, "audience": c.config.Audience,
		"now": now.Unix(), "claims": parseObject(decodeSegment(payload))}, &a) != nil {
		return errJudge
	}
	if !a.Holds {
		return errToken
	}
	return nil
}
