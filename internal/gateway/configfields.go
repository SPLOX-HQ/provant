package gateway

import (
	"encoding/json"
	"reflect"
	"sort"
	"strings"
)

// unknownFields lists the members of the config file (raw) that File does not read, by their path
// (limits.read_timeout_secs, webhooks.retries): a misspelled member is otherwise silently ignored.
// They are reported in the log, not refused.
// The config and billing sections are the core's, which checks them itself.
func unknownFields(raw []byte) []string {
	var out []string
	walkFields(raw, reflect.TypeOf(File{}), "", &out)
	sort.Strings(out)
	return out
}

var rawMessageType = reflect.TypeOf(json.RawMessage{})

func walkFields(raw []byte, t reflect.Type, path string, out *[]string) {
	for t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	if t == rawMessageType {
		return
	}
	switch t.Kind() {
	case reflect.Struct:
		var obj map[string]json.RawMessage
		if json.Unmarshal(raw, &obj) != nil {
			return
		}
		fields := map[string]reflect.Type{}
		for i := 0; i < t.NumField(); i++ {
			f := t.Field(i)
			name, _, _ := strings.Cut(f.Tag.Get("json"), ",")
			if name == "-" || !f.IsExported() {
				continue
			}
			if name == "" {
				name = f.Name
			}
			fields[strings.ToLower(name)] = f.Type
		}
		for k, v := range obj {
			p := k
			if path != "" {
				p = path + "." + k
			}
			ft, ok := fields[strings.ToLower(k)] // encoding/json matches member names case-insensitively
			if !ok {
				*out = append(*out, p)
				continue
			}
			walkFields(v, ft, p, out)
		}
	case reflect.Map:
		var obj map[string]json.RawMessage
		if json.Unmarshal(raw, &obj) != nil {
			return
		}
		for k, v := range obj {
			walkFields(v, t.Elem(), path+"."+k, out)
		}
	case reflect.Slice:
		var arr []json.RawMessage
		if json.Unmarshal(raw, &arr) != nil {
			return
		}
		for i, v := range arr {
			walkFields(v, t.Elem(), path+"["+itoa(i)+"]", out)
		}
	}
}

func itoa(i int) string {
	b, _ := json.Marshal(i)
	return string(b)
}
