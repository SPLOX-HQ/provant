package gateway

import (
	"bytes"
	"encoding/json"
	"strconv"
	"unicode/utf16"
	"unicode/utf8"
)

const (
	replayHeader    = "X-Provant-Replay"
	replayStatus    = "X-Provant-Replay-Status"
	replayPrivate   = "private"
	replayReasoning = "reasoning"
)

// encoding/json silently replaces unpaired surrogates with U+FFFD. That
// must not turn a changed message or identity into an exact match. Called
// only on syntactically valid JSON, so every escape has all its digits.
func pairedEscapes(raw []byte) bool {
	for {
		i := bytes.IndexByte(raw, '\\')
		if i < 0 {
			return true
		}
		raw = raw[i+1:]
		if raw[0] != 'u' {
			raw = raw[1:]
			continue
		}
		u, _ := strconv.ParseUint(string(raw[1:5]), 16, 16)
		raw = raw[5:]
		if utf16.IsSurrogate(rune(u)) {
			if !bytes.HasPrefix(raw, []byte(`\u`)) {
				return false
			}
			v, _ := strconv.ParseUint(string(raw[2:6]), 16, 16)
			if utf16.DecodeRune(rune(u), rune(v)) == utf8.RuneError {
				return false
			}
			raw = raw[6:]
		}
	}
}

// Reject ambiguous input rather than matching encoding/json's last occurrence
// of a field (including store, identity, aliases, and nested tool-call IDs).
func replayJSON(raw []byte) bool {
	if !utf8.Valid(raw) || !json.Valid(raw) || !pairedEscapes(raw) {
		return false
	}
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	var value func() bool
	value = func() bool {
		t, err := d.Token()
		if err != nil {
			return false
		}
		if t != json.Delim('{') && t != json.Delim('[') {
			return true
		}
		seen := map[string]bool{}
		for d.More() {
			if t == json.Delim('{') {
				key, err := d.Token()
				if err != nil || seen[str(key)] {
					return false
				}
				seen[str(key)] = true
			}
			if !value() {
				return false
			}
		}
		_, err = d.Token()
		return err == nil
	}
	return value()
}
