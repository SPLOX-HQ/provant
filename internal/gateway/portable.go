package gateway

// chatForm is the request's chat form, or a one-message request of the route when it has none.
func (c *call) chatForm() map[string]any {
	if c.readErr == nil {
		return c.req
	}
	return map[string]any{"model": c.route, "stream": c.raw["stream"] == true, "messages": []any{map[string]any{"role": "user", "content": "report"}}}
}

// keepsBlock tells whether the answer goes on with the gateway's block at its end: a pass-through
// Responses answer of a conversation its client keeps.
func (c *call) keepsBlock(t *target, passes bool) bool {
	return passes && c.kind == "responses" && t.native == nil && c.portable
}
