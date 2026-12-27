package gateway

import "github.com/SPLOX-HQ/provant/internal/core"

// callBounds is what the core allows a call to be held for (its command `bounds`): "hold" with the
// most tokens of each bucket, "missing" when the model has no ceiling and, when an earlier attempt
// holds an amount already, "reuse" or "conflict".
type callBounds struct {
	Verdict string
	Tokens  [5]int64
}

// bounds asks for them. in says what tightens or limits them: the body sent and the overhead of
// the deployment's contract, and the tokens held. Without either the bounds are the model's ceiling.
func bounds(engine *core.Core, model any, in object) (callBounds, error) {
	in["capabilities"] = obj(model)["capabilities"]
	var b callBounds
	if err := engine.RunJSON("bounds", in, &b); err != nil {
		return callBounds{}, err
	}
	return b, nil
}
