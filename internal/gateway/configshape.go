package gateway

import (
	"bytes"
	"encoding/json"
	"fmt"
	"maps"
	"regexp"
	"slices"
	"sort"
	"strings"

	"github.com/SPLOX-HQ/provant/internal/core"
)

// shape says what a value of the config or billing section has to be. The core decides whether a
// section is valid, but its answer to a missing member or a wrong type names no place, and it reads
// some members of a wrong type as absent. So the shape is checked first. It names every such member,
// every setting the gateway could not honour, and every member the core would pass over.
type shape struct {
	is     string            // the value in words, with ok; "" for an object or an array
	ok     func(v any) bool  // whether v is one
	must   map[string]*shape // the members an object needs
	may    map[string]*shape // the members it can have besides
	each   *shape            // every value of an object whose names are free
	items  *shape            // every item of an array
	null   bool              // null stands for an absent member
	secret bool              // the names of the object are keys: a message shows their hash
	no     string            // the member is refused: why, and what to use instead
}

// refused is a setting the gateway cannot honour.
func refused(why string) *shape { return &shape{no: "is not supported: " + why, null: true} }

// orNull is s where null stands for an absent member.
func (s shape) orNull() *shape { s.null = true; return &s }

func mapOf(s *shape) *shape  { return &shape{each: s} }
func listOf(s *shape) *shape { return &shape{items: s} }

// oneOf is a text out of a list.
func oneOf(vs ...string) *shape {
	return &shape{is: "one of " + strings.Join(vs, ", "), ok: func(v any) bool {
		s, ok := v.(string)
		return ok && slices.Contains(vs, s)
	}}
}

// numberOf is the value of a JSON number of at least 0, as the core reads it: 5.0 and 1e3 are whole.
func numberOf(v any) (core.Rat, bool) {
	n, ok := v.(json.Number)
	if !ok {
		return core.Rat{}, false
	}
	r, ok := core.ParseAmount(json.RawMessage(n))
	return r, ok && !strings.HasPrefix(string(r.Num), "-")
}

func isWhole(v any) bool {
	r, ok := numberOf(v)
	return ok && r.Den == "1"
}

func isAmount(v any) bool {
	if m, ok := v.(map[string]any); ok {
		return isWhole(m["num"]) && isWhole(m["den"])
	}
	_, ok := numberOf(v)
	return ok
}

var (
	anything  = &shape{ok: func(any) bool { return true }}
	textShape = &shape{is: "a text", ok: func(v any) bool { _, ok := v.(string); return ok }}
	flagShape = &shape{is: "true or false", ok: func(v any) bool { _, ok := v.(bool); return ok }}
	whole     = &shape{is: "a whole number of at least 0", ok: isWhole}
	amount    = &shape{is: `a number of at least 0, or {"num": n, "den": n}`, ok: isAmount}

	tierShape = &shape{must: map[string]*shape{"above_input_tokens": whole, "in": amount, "out": amount},
		may: map[string]*shape{"cache_read": amount.orNull(), "cache_write": amount.orNull(), "reasoning": amount.orNull()}}
	priceShape = &shape{must: map[string]*shape{"in": amount, "out": amount, "cache_read": amount, "cache_write": amount},
		may: map[string]*shape{"reasoning": amount.orNull(), "tiers": listOf(tierShape)}}

	configShape = &shape{
		must: map[string]*shape{
			"version": whole,
			"providers": mapOf(&shape{must: map[string]*shape{"module": textShape, "key": textShape},
				may: map[string]*shape{"url": textShape, "project": textShape, "region": textShape, "data_collection": flagShape}}),
			"models": mapOf(&shape{must: map[string]*shape{"price": priceShape,
				"capabilities": {must: map[string]*shape{"tools": flagShape, "vision": flagShape, "reasoning": flagShape, "context": whole, "max_output": whole},
					may: map[string]*shape{"embeddings": flagShape}}},
				may: map[string]*shape{"bytes_per_token": amount.orNull(), "efforts": {ok: isEfforts,
					is: "an object of native names by effort (none, minimal, low, medium, high, xhigh, max)"}}}),
			"deployments": listOf(&shape{
				must: map[string]*shape{"model": textShape, "provider": textShape, "name": textShape, "issuer": textShape},
				may: map[string]*shape{"account_bound": flagShape, "request_tail": flagShape,
					"account_scope":     (shape{is: "a text that is not empty", ok: func(v any) bool { s, _ := v.(string); return s != "" }}).orNull(),
					"model_rule":        (shape{is: "any, exact, same_family or a list of model names", ok: isModelRule}).orNull(),
					"foreign_reasoning": oneOf("drop", "as_text", "as_reasoning").orNull(),
					"reasoning_history": oneOf("default", "native"),
					"provider_policy": {must: map[string]*shape{"only": listOf(textShape), "allow_fallbacks": flagShape},
						may: map[string]*shape{"order": listOf(textShape)}},
					"rpm": refused(noDeploymentRate), "tpm": refused(noDeploymentRate),
					"timeout":      refused("limits.upstream_timeout_seconds holds for every deployment"),
					"ttft_timeout": refused("limits.upstream_header_timeout_seconds holds for every deployment")}}),
			"routes": mapOf(&shape{must: map[string]*shape{"strategy": anything}, // the core names what is wrong in a strategy
				may: map[string]*shape{"stick": oneOf("chat", "turn", "request"), "on": listOf(textShape), "retries": whole.orNull()}}),
			"health": {must: map[string]*shape{"allowed_fails": whole, "cooldown_seconds": whole}},
			"keys": {secret: true, each: &shape{may: map[string]*shape{"routes": listOf(textShape), "tags": listOf(textShape), "expires": whole.orNull(),
				"rpm": refused(noAppKeyLimit), "tpm": refused(noAppKeyLimit), "budget": refused(noAppKeyLimit)}}},
		},
		may: map[string]*shape{"request_overrides": {may: map[string]*shape{"order": flagShape, "allow_fallbacks": flagShape, "sort": flagShape,
			"max_price": flagShape, "require_parameters": flagShape, "data_collection": flagShape}}},
	}

	limitsShape = listOf(&shape{must: map[string]*shape{"name": textShape, "amount": amount,
		"window": {is: `calendar_day, calendar_month, {"rolling_hours": n} or {"rolling_days": n}`, ok: isWindow}}})
	accountShape = &shape{may: map[string]*shape{"limits": limitsShape, "overdraft": amount.orNull(), "frozen": flagShape, "anchor": whole.orNull()}}
	userShape    = &shape{must: map[string]*shape{"plan": textShape}, may: map[string]*shape{"account": textShape, "limits": limitsShape,
		"rpm": whole.orNull(), "tpm": whole.orNull(), "frozen": flagShape, "anchor": whole.orNull()}}

	extras = map[string]*shape{"per_image": amount.orNull(), "per_request": amount.orNull(), "per_tool_call": mapOf(amount),
		"per_audio_second": refused("no provider reports seconds of audio, so it would never be charged")}
	pricesShape = mapOf(&shape{must: map[string]*shape{"tokens": priceShape}, may: extras})

	bookRates    = &shape{must: map[string]*shape{"input": whole, "cache_read": whole, "cache_write": whole, "output": whole, "reasoning": whole}}
	bookShape    = &shape{must: map[string]*shape{"unit": textShape, "round": oneOf("bucket", "total"), "routes": mapOf(bookRates)}, may: map[string]*shape{"merge_reasoning": flagShape}}
	walletShape  = &shape{must: map[string]*shape{"mode": oneOf("external"), "url": textShape, "secret_file": textShape}, may: map[string]*shape{"policy": oneOf("reserved", "postpaid"), "text_bound_overhead": mapOf(whole)}}
	billingShape = &shape{
		must: map[string]*shape{
			"unit": {is: `usd, tokens, requests or {"credits": amount}`, ok: isUnit},
			"plans": mapOf(&shape{may: map[string]*shape{"limits": limitsShape, "rpm": whole.orNull(), "tpm": whole.orNull(),
				"routes": listOf(textShape).orNull(), "overdraft": amount.orNull(), "prepaid": flagShape}}),
		},
		may: map[string]*shape{
			"price_books": mapOf(bookShape), "pricing_version": textShape, "settlement": walletShape,
			"accounts": mapOf(accountShape), "users": mapOf(userShape), "default_plan": textShape, "costs": mapOf(&shape{may: extras}),
			"keys":   {secret: true, each: &shape{must: map[string]*shape{"user": textShape}, may: map[string]*shape{"routes": listOf(textShape).orNull()}}},
			"prices": {may: map[string]*shape{"markup_percent": amount.orNull(), "models": pricesShape, "routes": pricesShape}},
		},
	}
)

const (
	noAppKeyLimit    = "limits belong to a plan, a user or a virtual key"
	noDeploymentRate = `a route with "on": ["rate_limited"] moves on when the provider answers 429`
)

var efforts = []string{"none", "minimal", "low", "medium", "high", "xhigh", "max"}

func isEfforts(v any) bool {
	m, ok := v.(map[string]any)
	for k, name := range m {
		_, text := name.(string)
		ok = ok && text && slices.Contains(efforts, k)
	}
	return ok
}

func isModelRule(v any) bool {
	if a, ok := v.([]any); ok {
		return !slices.ContainsFunc(a, func(x any) bool { _, ok := x.(string); return !ok })
	}
	return v == "any" || v == "exact" || v == "same_family"
}

func isWindow(v any) bool {
	m, _ := v.(map[string]any)
	return v == "calendar_day" || v == "calendar_month" || len(m) == 1 && (isWhole(m["rolling_hours"]) || isWhole(m["rolling_days"]))
}

func isUnit(v any) bool {
	m, _ := v.(map[string]any)
	return v == "usd" || v == "tokens" || v == "requests" || len(m) == 1 && isAmount(m["credits"])
}

// check adds to wrong what is not as s says, each with its path, and to unknown the paths of the
// members the core would pass over. Members are visited in the order of their names.
func (s *shape) check(v any, path string, wrong, unknown *[]string) {
	bad := func(p, why string) { *wrong = append(*wrong, p+" "+why) }
	if v == nil && s.null {
		return
	}
	if s.no != "" {
		bad(path, s.no)
		return
	}
	if s.ok != nil {
		if !s.ok(v) {
			bad(path, "must be "+s.is)
		}
		return
	}
	if s.items != nil {
		a, ok := v.([]any)
		if !ok {
			bad(path, "must be an array")
		}
		for i, x := range a {
			s.items.check(x, fmt.Sprintf("%s[%d]", path, i), wrong, unknown)
		}
		return
	}
	o, ok := v.(map[string]any)
	if !ok {
		bad(path, "must be an object")
		return
	}
	names := make([]string, 0, len(o)+len(s.must))
	for k := range o {
		names = append(names, k)
	}
	for k := range s.must {
		if _, ok := o[k]; !ok {
			names = append(names, k)
		}
	}
	sort.Strings(names)
	for _, k := range names {
		m, p := s.each, path+"."+k
		if s.secret {
			p = path + "." + keyLabel(k)
		}
		if m == nil {
			m = s.must[k]
		}
		if m == nil {
			m = s.may[k]
		}
		if x, there := o[k]; !there {
			bad(p, "is missing")
		} else if m == nil {
			*unknown = append(*unknown, p)
		} else {
			m.check(x, p, wrong, unknown)
		}
	}
}

// problems is what is wrong with a row of the admin API (raw), or "".
func (s *shape) problems(raw []byte) string {
	var v any
	d := json.NewDecoder(bytes.NewReader(raw))
	d.UseNumber()
	if err := d.Decode(&v); err != nil {
		return err.Error()
	}
	var wrong, unknown []string
	s.check(v, "", &wrong, &unknown)
	for i, w := range wrong {
		wrong[i] = strings.TrimPrefix(w, ".")
	}
	return strings.Join(wrong, "; ")
}

// checkSections checks the config and billing sections of the config file by their shapes.
func checkSections(config, billing json.RawMessage) (wrong, unknown []string) {
	for _, x := range []struct {
		name string
		raw  json.RawMessage
		s    *shape
	}{{"config", config, configShape}, {"billing", billing, billingShape}} {
		var v any
		d := json.NewDecoder(bytes.NewReader(x.raw))
		d.UseNumber()
		if d.Decode(&v) == nil {
			x.s.check(v, x.name, &wrong, &unknown)
		}
	}
	// A provider is reached by its URL, or by project and region.
	var c struct {
		Providers map[string]struct{ URL, Project, Region *string }
	}
	if json.Unmarshal(config, &c) == nil {
		for name, p := range c.Providers {
			if p.URL == nil && (p.Project == nil || p.Region == nil) {
				wrong = append(wrong, "config.providers."+name+" needs url, or project and region")
			}
		}
	}
	return append(wrong, fallbacksWithoutOn(config)...), unknown
}

// fallbacksWithoutOn names the routes that promise a fallback and could never make one: `on` lists
// the errors after which a route goes on to its next deployment, and without it there are none.
func fallbacksWithoutOn(config json.RawMessage) (wrong []string) {
	var c struct {
		Routes map[string]struct {
			Strategy any
			On       *json.RawMessage
		}
	}
	if json.Unmarshal(config, &c) != nil {
		return nil
	}
	seen := map[string]bool{}
	var falls func(v any) bool
	falls = func(v any) bool {
		switch v := v.(type) {
		case []any:
			return slices.ContainsFunc(v, falls)
		case map[string]any:
			for k, x := range v {
				if list, ok := x.([]any); ok && k == "fallback" && len(list) > 1 {
					return true
				}
				if name, ok := x.(string); ok && k == "ref" && !seen[name] {
					seen[name] = true
					x = c.Routes[name].Strategy
				}
				if falls(x) {
					return true
				}
			}
		}
		return false
	}
	for _, name := range slices.Sorted(maps.Keys(c.Routes)) {
		clear(seen)
		if r := c.Routes[name]; r.On == nil && falls(r.Strategy) {
			wrong = append(wrong, "config.routes."+name+`.on is missing: it lists the errors after which the fallback is tried, `+
				`such as ["rate_limited", "overloaded", "server_error", "timeout"]; [] means none`)
		}
	}
	return wrong
}

// keyLabel names an app key or a virtual key in a message: a reference (env:NAME, file:PATH) as it
// is, anything else by the start of its SHA-256, as `printf %s "$KEY" | sha256sum` shows it.
func keyLabel(k string) string {
	if strings.HasPrefix(k, "env:") || strings.HasPrefix(k, "file:") {
		return k
	}
	if !strings.HasPrefix(k, "sha256:") {
		k = KeyHash(k)
	}
	return k[:min(len(k), len("sha256:")+12)]
}

var (
	problemRe = regexp.MustCompile(`^Spec\.[A-Za-z]+\.([a-zA-Z]+)`)
	upperRe   = regexp.MustCompile(`[A-Z]`)
)

// problemWords is a problem of the core in words: `Spec.ConfigProblem.unknownRoute "x"` is
// `unknown route "x"`.
func problemWords(p string) string {
	m := problemRe.FindStringSubmatch(p)
	if m == nil {
		return p
	}
	return upperRe.ReplaceAllStringFunc(m[1], func(c string) string { return " " + strings.ToLower(c) }) + p[len(m[0]):]
}
