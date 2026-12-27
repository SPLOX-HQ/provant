package gateway

import (
	"bytes"
	"encoding/json"
	"fmt"
	"log/slog"
	"net"
	"os"
	"slices"
	"strings"
)

// App keys from the environment or a file, and the published example keys.
//
// A name in the core config's "keys", virtual_key_route_key and the {"key": ...} condition of a route
// may be a reference instead of the key itself: "env:NAME" is the value of the environment variable
// NAME, "file:PATH" the content of the file PATH (trimmed). The shipped configs say
// "env:PROVANT_APP_KEY", which scripts/init.sh writes into .env as a random key; the configs
// themselves hold no key.
//
// A key anyone can read in this repository is no key: provant refuses to start, and refuses a
// reload, when an app key or virtual_key_route_key is one of ExampleKeys, unless
// PROVANT_ALLOW_EXAMPLE_KEYS=1 and the listen address is loopback (127.0.0.0/8, ::1, localhost),
// which logs a warning.

// ExampleKeys are the app keys published in this repository: the example,
// mock and load configs, README.md and docs/. TestExampleKeysCoverRepo reads the keys from those
// files and fails when one is missing here.
var ExampleKeys = []string{"sk-app-change-me", "sk-app-e2e", "sk-app-load", "sk-app-mock"}

// keyRef is the value a key reference names: v itself when it is not a reference.
func keyRef(field, v string) (string, error) {
	switch {
	case strings.HasPrefix(v, "env:"):
		name := strings.TrimPrefix(v, "env:")
		k := os.Getenv(name)
		if k == "" {
			return "", fmt.Errorf("%s: the environment variable %s is not set (scripts/init.sh writes PROVANT_APP_KEY into .env)", field, name)
		}
		return k, nil
	case strings.HasPrefix(v, "file:"):
		k, err := readSecretFile(strings.TrimPrefix(v, "file:"))
		if err != nil {
			return "", fmt.Errorf("%s: %s: %v", field, v, errUnwrapPath(err))
		}
		if k == "" {
			return "", fmt.Errorf("%s: %s is empty", field, v)
		}
		return k, nil
	}
	return v, nil
}

// errUnwrapPath is a file error without its path (the reference names it already).
func errUnwrapPath(err error) error {
	if pe, ok := err.(*os.PathError); ok {
		return pe.Err
	}
	return err
}

// resolveAppKeys replaces the references in config.keys, in the conditions of config.routes and in
// virtual_key_route_key by the keys they name, in cfg (its keys), in f.Config (what the core loads;
// everything else is kept byte for byte) and in f.VirtualKeyRouteKey.
// The answer is each key's name in the file.
func resolveAppKeys(f *File, cfg map[string]any) (map[string]string, error) {
	ks, _ := cfg["keys"].(map[string]any)
	resolved := make(map[string]any, len(ks))
	names := make(map[string]string, len(ks))
	changed := false
	for name, spec := range ks {
		k, err := keyRef("config.keys", name)
		if err != nil {
			return nil, err
		}
		if _, dup := resolved[k]; dup {
			return nil, fmt.Errorf("config.keys: two entries name the same key")
		}
		resolved[k], names[k] = spec, name
		changed = changed || k != name
	}
	rk, err := keyRef("virtual_key_route_key", f.VirtualKeyRouteKey)
	if err != nil {
		return nil, err
	}
	f.VirtualKeyRouteKey = rk
	var top, rawKeys map[string]json.RawMessage
	if err := json.Unmarshal(f.Config, &top); err != nil {
		return nil, err
	}
	routes, err := resolveKeyConditions(top["routes"])
	if err != nil {
		return nil, err
	}
	if !changed && bytes.Equal(routes, top["routes"]) {
		return names, nil
	}
	top["routes"] = routes
	if err := json.Unmarshal(top["keys"], &rawKeys); err != nil {
		return nil, err
	}
	out := make(map[string]json.RawMessage, len(rawKeys))
	for k, name := range names {
		out[k] = rawKeys[name]
	}
	var err2 error
	if top["keys"], err2 = json.Marshal(out); err2 != nil {
		return nil, err2
	}
	raw, err := json.Marshal(top)
	if err != nil {
		return nil, err
	}
	f.Config, cfg["keys"] = raw, resolved
	return names, nil
}

// resolveKeyConditions is routes with every {"key": reference} condition naming the key itself.
func resolveKeyConditions(routes json.RawMessage) (json.RawMessage, error) {
	if len(routes) == 0 {
		return routes, nil
	}
	d := json.NewDecoder(bytes.NewReader(routes))
	var out []byte
	done := 0
	var walk func(member string) error
	walk = func(member string) error {
		from := int(d.InputOffset())
		tok, err := d.Token()
		if err != nil {
			return err
		}
		switch v := tok.(type) {
		case json.Delim:
			for d.More() {
				name := ""
				if v == '{' {
					n, err := d.Token()
					if err != nil {
						return err
					}
					name = n.(string)
				}
				if err := walk(name); err != nil {
					return err
				}
			}
			_, err = d.Token()
			return err
		case string:
			if member != "key" {
				return nil
			}
			k, err := keyRef("config.routes", v)
			if err != nil || k == v {
				return err
			}
			q, err := json.Marshal(k)
			if err != nil {
				return err
			}
			end := int(d.InputOffset())
			start := from + bytes.IndexByte(routes[from:end], '"')
			out, done = append(append(out, routes[done:start]...), q...), end
		}
		return nil
	}
	if err := walk(""); err != nil {
		return nil, err
	}
	return append(out, routes[done:]...), nil
}

// loopback tells whether a listen address accepts connections from this machine only.
func loopback(listen string) bool {
	host, _, err := net.SplitHostPort(listen)
	if err != nil {
		return false
	}
	if host == "localhost" {
		return true
	}
	ip := net.ParseIP(host)
	return ip != nil && ip.IsLoopback()
}

// checkExampleKeys refuses a config whose app keys or virtual_key_route_key (resolved) include a
// published example key, unless PROVANT_ALLOW_EXAMPLE_KEYS=1 and the gateway listens on
// loopback only. The error names the config file and the field, never the key.
func checkExampleKeys(f *File, cfg map[string]any, path string) error {
	var fields []string
	if ks, ok := cfg["keys"].(map[string]any); ok {
		for k := range ks {
			if slices.Contains(ExampleKeys, k) {
				fields = append(fields, "config.keys")
				break
			}
		}
	}
	if slices.Contains(ExampleKeys, f.VirtualKeyRouteKey) {
		fields = append(fields, "virtual_key_route_key")
	}
	if len(fields) == 0 {
		return nil
	}
	listen := os.Getenv("PROVANT_LISTEN")
	if listen == "" {
		listen = f.Listen
	}
	if listen == "" {
		listen = ":8096"
	}
	what := strings.Join(fields, " and ")
	if os.Getenv("PROVANT_ALLOW_EXAMPLE_KEYS") == "1" {
		if loopback(listen) {
			slog.Warn("the config uses an app key published in the provant repository; allowed only because PROVANT_ALLOW_EXAMPLE_KEYS=1 and the gateway listens on loopback",
				"config", path, "fields", what, "listen", listen)
			return nil
		}
		return fmt.Errorf("%s: %s holds an app key published in the provant repository; PROVANT_ALLOW_EXAMPLE_KEYS=1 allows that only on a loopback listen address, not %q (use a generated key: scripts/init.sh writes PROVANT_APP_KEY into .env, and the config names it as \"env:PROVANT_APP_KEY\")", path, what, listen)
	}
	return fmt.Errorf("%s: %s holds an app key published in the provant repository, which anyone can use; use a generated key (scripts/init.sh writes PROVANT_APP_KEY into .env, and the config names it as \"env:PROVANT_APP_KEY\")", path, what)
}
