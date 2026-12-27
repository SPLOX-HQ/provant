package identity

import (
	"bytes"
	"encoding/json"
	"io"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"
)

// Read one object with exact member names. Unmarshalling into a struct would
// accept case aliases, overwrite duplicate fields and silently coerce nulls.
type object map[string]any

func parseObject(b []byte) object {
	if !utf8.Valid(b) {
		return nil
	}
	d := json.NewDecoder(bytes.NewReader(b))
	d.UseNumber()
	v, ok := readValue(d, 0)
	if !ok {
		return nil
	}
	if _, err := d.Token(); err != io.EOF {
		return nil
	}
	o, _ := v.(object)
	return o
}

func readValue(d *json.Decoder, depth int) (any, bool) {
	if depth > 16 {
		return nil, false
	}
	t, err := d.Token()
	if err != nil {
		return nil, false
	}
	switch t {
	case json.Delim('{'):
		o := make(object)
		seen := make(map[string]bool)
		for d.More() {
			key, err := d.Token()
			name, ok := key.(string)
			fold := strings.ToLower(name)
			if err != nil || !ok || seen[fold] || strings.ContainsRune(name, utf8.RuneError) {
				return nil, false
			}
			seen[fold] = true
			v, ok := readValue(d, depth+1)
			if !ok {
				return nil, false
			}
			o[name] = v
		}
		_, err := d.Token()
		return o, err == nil
	case json.Delim('['):
		var a []any
		for d.More() {
			v, ok := readValue(d, depth+1)
			if !ok {
				return nil, false
			}
			a = append(a, v)
		}
		_, err := d.Token()
		return a, err == nil
	default:
		// encoding/json substitutes RuneError for unpaired UTF-16 escapes.
		s, _ := t.(string)
		return t, !strings.ContainsRune(s, utf8.RuneError)
	}
}

func (o object) only(names ...string) bool {
	for k := range o {
		if !slices.Contains(names, k) {
			return false
		}
	}
	return true
}

func (o object) text(key string) string {
	s, _ := o[key].(string)
	return s
}

func validText(s string, max int) bool {
	if s == "" || len(s) > max || strings.TrimSpace(s) != s {
		return false
	}
	for _, r := range s {
		if r == utf8.RuneError || !unicode.IsPrint(r) {
			return false
		}
	}
	return true
}
