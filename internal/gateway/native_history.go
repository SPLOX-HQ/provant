package gateway

import (
	"bytes"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
)

// checkNativeKeys: a deployment with native history binds its seals to the provider key, so the key
// must be a file. The rest of what such a deployment needs is checked by the core.
func (ns *state) checkNativeKeys() error {
	for i, v := range arr(ns.cfg["deployments"]) {
		d := obj(v)
		key := str(obj(obj(ns.cfg["providers"])[str(d["provider"])])["key"])
		if d["reasoning_history"] == "native" && (key == "" || ns.file.Secrets[key] == "") {
			return fmt.Errorf("config.deployments[%d].reasoning_history: native requires a provider key file in secrets", i)
		}
	}
	return nil
}

// Pin once per attempt, including streams. Derive a separate key for this
// destination AND caller. A configured scope can only narrow the binding.
func (c *call) pinNative(t *target) error {
	var dep object
	for _, v := range arr(c.ns.cfg["deployments"]) {
		if d := obj(v); d["provider"] == t.Provider && t.Provider+"/"+str(d["name"]) == t.Deployment {
			dep = d
			break
		}
	}
	p := obj(obj(c.ns.cfg["providers"])[t.Provider])
	key, err := readFileBytes(c.ns.file.Secrets[t.Key])
	if err != nil || len(bytes.TrimSpace(key)) == 0 || p["key"] != t.Key || dep == nil || dep["model"] != t.Model {
		return errors.New("cannot bind native Responses deployment")
	}
	mac := hmac.New(sha256.New, []byte(c.ns.stateSecret))
	mac.Write([]byte("provant/responses/native/v1\x00"))
	if err := json.NewEncoder(mac).Encode([]any{
		t.Provider, p, c.ns.file.Cloud[t.Provider], key, dep["account_scope"], dep["issuer"],
		t.Deployment, t.Model, dep["name"], c.route, c.routeKey, c.historyScope(), c.who.accountID, c.who.userID,
		c.nativeCaller, c.raw["user"], c.raw["safety_identifier"],
	}); err != nil {
		return err
	}
	t.credential, t.native = key, newSealer(mac.Sum(nil))
	return nil
}
