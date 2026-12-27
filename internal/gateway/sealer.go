package gateway

import (
	"crypto/aes"
	"crypto/cipher"
	"crypto/hmac"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/binary"
)

// sealer seals and opens the values the core names, under one key. What is sealed, what it is bound
// to and what an opened value may do is the core's to say.
type sealer struct {
	aead  cipher.AEAD
	nonce []byte // the key of a nonce made from the value
}

func newSealer(key []byte) *sealer {
	block, err := aes.NewCipher(key)
	if err != nil {
		panic(err) // the key is always a SHA-256 sum
	}
	aead, err := cipher.NewGCM(block)
	if err != nil {
		panic(err)
	}
	m := hmac.New(sha256.New, key)
	m.Write([]byte("nonce"))
	return &sealer{aead: aead, nonce: m.Sum(nil)}
}

// seal is the sealed text of plain, bound to aad: the nonce and the ciphertext in base64url. stable:
// one value has one text, so that a reference repeats it; the nonce is then a keyed digest of both.
func (s *sealer) seal(aad, plain string, stable bool) string {
	nonce := make([]byte, s.aead.NonceSize(), s.aead.NonceSize()+len(plain)+s.aead.Overhead())
	if stable {
		m := hmac.New(sha256.New, s.nonce)
		binary.Write(m, binary.BigEndian, uint64(len(aad)))
		m.Write([]byte(aad + plain))
		copy(nonce, m.Sum(nil))
	} else {
		rand.Read(nonce)
	}
	return base64.RawURLEncoding.EncodeToString(s.aead.Seal(nonce, nonce, []byte(plain), []byte(aad)))
}

func (s *sealer) open(aad, text string) (string, bool) {
	data, err := base64.RawURLEncoding.Strict().DecodeString(text)
	if n := s.aead.NonceSize(); err == nil && len(data) >= n {
		if plain, err := s.aead.Open(nil, data[:n], data[n:], []byte(aad)); err == nil {
			return string(plain), true
		}
	}
	return "", false
}

// routeSealer seals the state of a caller authorized outside the gateway: another caller cannot
// open it.
func (c *call) routeSealer() *sealer {
	m := hmac.New(sha256.New, []byte(c.ns.stateSecret))
	m.Write([]byte("provant/external/route/v1\x00" + c.scope))
	return newSealer(m.Sum(nil))
}
