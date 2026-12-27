package gateway

import (
	"crypto/rand"
	"encoding/base64"
	"os"
	"path/filepath"
	"testing"
)

func historyFixture(t *testing.T) *state {
	t.Helper()
	k := filepath.Join(t.TempDir(), "key")
	b := make([]byte, 32)
	rand.Read(b)
	if err := os.WriteFile(k, []byte(base64.StdEncoding.EncodeToString(b)), 0600); err != nil {
		t.Fatal(err)
	}
	ns := &state{file: &File{History: &HistoryConfig{Routes: []string{"r"}, KeyFile: k, TTL: 10}}, routes: map[string]bool{"r": true}}
	if err := ns.loadHistory(); err != nil {
		t.Fatal(err)
	}
	return ns
}

func TestHistoryConfig(t *testing.T) {
	ns := historyFixture(t)
	f := ns.file.History
	orig := ns.history.cipher
	for _, routes := range [][]string{nil, {"bad"}, {"r", "r"}} {
		f.Routes = routes
		if ns.loadHistory() == nil {
			t.Fatal("accepted invalid route list")
		}
	}
	f.Routes = []string{"r"}
	f.TTL = 0
	if ns.loadHistory() == nil {
		t.Fatal("accepted zero ttl")
	}
	f.TTL = 10
	ns.stateSecret, _ = readSecretFile(f.KeyFile)
	if ns.loadHistory() == nil {
		t.Fatal("reused state secret")
	}
	ns.stateSecret = ""
	if err := os.WriteFile(f.KeyFile, []byte("short"), 0600); err != nil {
		t.Fatal(err)
	}
	if ns.loadHistory() == nil || ns.history.cipher != orig {
		t.Fatal("invalid key accepted or active cipher lost")
	}
}

func TestHistoryCredentialBoundary(t *testing.T) {
	ns := historyFixture(t)
	p := filepath.Join(t.TempDir(), "credential")
	ns.file.Secrets = map[string]string{"k": p}
	prov := object{"url": "one", "key": "k"}
	dep := object{"provider": "p", "name": "n", "issuer": "a", "model": "m"}
	ns.cfg = object{"providers": object{"p": prov}, "deployments": []any{dep}}
	c := &call{ns: ns}
	sourceOf := func(model string) string {
		_, source, _ := c.identify(&target{Key: "k", Provider: "p", Deployment: "p/n", Model: model})
		return source
	}
	if sourceOf("m") != "" {
		t.Fatal("accepted unavailable principal")
	}
	write := func() {
		if err := os.WriteFile(p, []byte(rand.Text()), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write()
	source := sourceOf("m")
	if source == "" || sourceOf("m") != source {
		t.Fatal("stable binding changed")
	}
	dep["account_scope"] = "new"
	if sourceOf("m") == source {
		t.Fatal("operator scope change accepted")
	}
	delete(dep, "account_scope")
	prov["url"] = "two"
	if sourceOf("m") == source {
		t.Fatal("endpoint change accepted")
	}
	prov["url"] = "one"
	dep["issuer"] = "b"
	if sourceOf("m") == source {
		t.Fatal("issuer change accepted")
	}
	dep["issuer"] = "a"
	if sourceOf("other") != "" {
		t.Fatal("model change accepted")
	}
	write()
	if sourceOf("m") == source {
		t.Fatal("rotated principal accepted")
	}
}
