package identity

import (
	"crypto/ed25519"
	"io"
	"os"
	"sync"
	"syscall"
)

const (
	// Device issuers may publish one signing key per machine, plus rotation keys.
	maxJWKS   = 8 << 20
	maxSecret = 4 << 10
)

// Check the opened file too: mounted secrets may be symlinks, and the target
// may change between stat and open. A FIFO must never block a request.
func readFile(path string, info os.FileInfo, limit int64) ([]byte, bool) {
	if info == nil || !info.Mode().IsRegular() || info.Size() <= 0 || info.Size() > limit {
		return nil, false
	}
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, false
	}
	defer f.Close()
	if opened, err := f.Stat(); err != nil || !sameVersion(info, opened) {
		return nil, false
	}
	b, err := io.ReadAll(io.LimitReader(f, limit+1))
	if err != nil || int64(len(b)) != info.Size() {
		return nil, false
	}
	after, err := f.Stat()
	return b, err == nil && sameVersion(info, after)
}

func sameVersion(a, b os.FileInfo) bool {
	return a != nil && os.SameFile(a, b) && a.Size() == b.Size() && a.ModTime().Equal(b.ModTime()) && a.Mode() == b.Mode()
}

// Rotate by atomic replacement. Stat on lookup detects even a replacement with
// the same size and timestamp. An unknown kid never triggers a file read, and a
// broken or missing replacement never falls back to the last good key set.
type keySet struct {
	mu   sync.Mutex
	path string
	info os.FileInfo
	keys map[string]ed25519.PublicKey
}

func (s *keySet) current() map[string]ed25519.PublicKey {
	s.mu.Lock()
	defer s.mu.Unlock()
	info, err := os.Stat(s.path)
	if err == nil && sameVersion(s.info, info) {
		return s.keys
	}
	s.info, s.keys = nil, nil
	if err != nil {
		return nil
	}
	b, ok := readFile(s.path, info, maxJWKS)
	if !ok {
		return nil
	}
	// Never mutate a published map. Cache malformed versions too.
	s.info, s.keys = info, parseKeys(b)
	return s.keys
}

func parseKeys(b []byte) map[string]ed25519.PublicKey {
	list, _ := parseObject(b)["keys"].([]any)
	if len(list) == 0 || len(list) > 32768 {
		return nil
	}
	keys := make(map[string]ed25519.PublicKey, len(list))
	for _, item := range list {
		k, _ := item.(object)
		kid := k.text("kid")
		if !k.only("kid", "kty", "crv", "x", "use", "alg", "key_ops") || !validKid(kid) || keys[kid] != nil ||
			k["kty"] != "OKP" || k["crv"] != "Ed25519" {
			return nil
		}
		if alg, ok := k["alg"]; ok && alg != "EdDSA" {
			return nil
		}
		if use, ok := k["use"]; ok && use != "sig" {
			return nil
		}
		if ops, ok := k["key_ops"]; ok {
			a, _ := ops.([]any)
			if len(a) != 1 || a[0] != "verify" {
				return nil
			}
		}
		pub := decodeSegment(k.text("x"))
		// A zero-initialized placeholder is not a provisioned trust anchor.
		if len(pub) != ed25519.PublicKeySize || [ed25519.PublicKeySize]byte(pub) == [ed25519.PublicKeySize]byte{} {
			return nil
		}
		keys[kid] = pub
	}
	return keys
}
