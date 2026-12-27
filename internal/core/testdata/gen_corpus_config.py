#!/usr/bin/env python3
"""Writes corpus_config.json: one case per behaviour, each with the answer it must give
(corpus_config_test.go asserts it in exec and in lib, beside exec == lib):

  - a config whose members are all sorted (json.dumps sort_keys: strategy members in sorted order)
    is read as the same config: route answers as for the config as written;
  - an unknown strategy member is refused by name;
  - a duplicate member in the input of load is refused (with its path);
  - a *_h call with a missing handle, and with a handle that is not a whole number, answers
    usage_error;
  - convert with den = 0 is refused;
  - meter_value "1_0" is refused (digit strings [0-9]+ only);
  - charge with a usage count of -1, 1.5, 1e30 or 2^53 answers usage_invalid, while 2^53 - 1 is
    charged;
  - 1e99999 inside tool-call arguments passes through unchanged (chat_routed, reply_routed and a
    stream session).

The wanted answers are what core/app answers, written here by running it once:
python3 testdata/gen_corpus_config.py ../../core/app (from internal/core). Each was read and checked
against the behaviour above before it was kept (see the "why" of each case).
"""
import base64, json, subprocess, sys

APP = sys.argv[1] if len(sys.argv) > 1 else "../../core/app"
f = json.load(open("../gateway/testdata/features.json"))
cfg = json.loads(json.dumps(f["config"]).replace("MOCK_URL", "http://127.0.0.1:9"))
bill = dict(f["billing"])
bill["users"] = {"bob": {"plan": "pro", "anchor": 0}}
T = 1796083200 + 3600
KEY = f["config"]["keys"][0] if isinstance(f["config"].get("keys"), list) else None


def run(cmd, raw):
    p = subprocess.run([APP, cmd], input=raw.encode(), capture_output=True)
    if p.returncode != 0:  # as core.Call words it: core <cmd>: exit status <n>: <stderr>
        return "ERR core %s: exit status %d: %s" % (cmd, p.returncode, p.stderr.decode().strip())
    return "OUT " + p.stdout.decode()


def session(lines):
    """What core.Call answers for each line of one `app session`: a JSON string line is the string
    (and a newline), any other line is itself (and a newline)."""
    p = subprocess.run([APP, "session"], input=("\n".join(lines) + "\n").encode(), capture_output=True)
    out = []
    for l in p.stdout.decode().splitlines():
        out.append("OUT " + (json.loads(l) if l.startswith('"') else l) + "\n")
    return out


calls, sessions, streams = [], [], []


def call(name, why, cmd, inp=None, raw=None, check=None):
    raw = raw if raw is not None else json.dumps(inp)
    want = run(cmd, raw)
    if check is not None and check not in want:
        raise SystemExit("case %s: %r not in %s" % (name, check, want[:400]))
    calls.append({"name": name, "why": why, "cmd": cmd, "input": raw, "want": want, "check": check or ""})


# ---- strategy members by name, in any order
def route_q(c, model):
    return {"config": c, "secret": "s3cret", "key": "sk-app-e2e", "request": {"model": model,
            "messages": [{"role": "user", "content": "hello"}]}, "attempts": [], "health": [], "now": T, "random": 7}

for model in ["default", "smart", "fallback"]:
    as_written = run("route", json.dumps(route_q(cfg, model)))
    sorted_raw = json.dumps(route_q(cfg, model), sort_keys=True)
    call("route %s, config sorted" % model, "every member sorted (strategy members too): the answer for the config as written",
         "route", raw=sorted_raw)
    assert calls[-1]["want"] == as_written, (model, calls[-1]["want"], as_written)
    assert calls[-1]["want"].startswith("OUT send"), calls[-1]["want"]
bad = json.loads(json.dumps(cfg))
bad["routes"]["cheap"]["strategy"]["bogus"] = 1
call("route, unknown strategy member", "refused by name", "route", route_q(bad, "cheap"),
     check='route cheap: unknown member "bogus" in a strategy')
bad2 = json.loads(json.dumps(cfg))
bad2["routes"]["default"]["strategy"]["first"][0]["otherwise"] = []
call("route, member of another form", "a guard has no otherwise: refused by name", "route", route_q(bad2, "default"),
     check='unknown member')

# ---- duplicate members in load input; handles
# Registry lines: [cmd, input text]; core.Call(cmd, input) sends each as one `app session` line.
sessions.append({"name": "load with a duplicate member", "why": "refused with its path, no handle",
                 "lines": [["load", '{"config": {"version": 1, "routes": {}, "routes": {}}}'],
                           ["load", '{"config": %s, "billing": {"units": [], "billing": 1, "billing": 2}}' % json.dumps(cfg)]]})
sessions.append({"name": "handle missing or not a whole number", "why": "usage_error for each",
                 "lines": [["admit_h", '{}'], ["charge_h", '{"handle": 1.5}'], ["route_h", '{"handle": "0"}'],
                           ["ledger_step_h", '{"handle": -1}'], ["usage_view_h", '{"handle": null}'], ["unload", '{}'],
                           ["unload", '{"handle": 2.5}'], ["admit_h", '{"handle": 1e99999}']]})
for s in sessions:
    s["want"] = session(['{"cmd": %s, "input": %s}' % (json.dumps(c), i) for c, i in s["lines"]])
    for w in s["want"]:
        assert "usage_error" in w, (s["name"], w)

# ---- convert, meter_value
unit = {"credits": {"num": 1, "den": 100}}
call("convert den 0", "refused: ledger_error zero_denominator (amount)", "convert",
     {"unit": unit, "amount": {"num": 3, "den": 0}, "direction": "to_unit"}, check="zero_denominator")
call("convert credits den 0", "refused: a unit of den 0 is not_convertible", "convert",
     {"unit": {"credits": {"num": 1, "den": 0}}, "amount": {"num": 3, "den": 2}, "direction": "to_usd"}, check="not_convertible")
call("convert den 2", "answered", "convert", {"unit": unit, "amount": {"num": 3, "den": 2}, "direction": "to_unit"}, check="OUT ")
for v, ok in [("1_0", False), ("+1", False), ("1e3", False), (" 1", False), ("", False), ("10", True), ("007", True)]:
    call("meter_value num %r" % v, "digit strings [0-9]+ only", "meter_value",
         {"amount": {"num": v, "den": "3"}, "unit": "usd"}, check="OUT " if ok else "ERR core meter_value: exit status 2")

# ---- charge: usage counts outside 0..2^53
c0 = json.load(open("testdata/corpus.json"))
charge_in = None
for x in c0["calls"]:
    if x["cmd"] == "charge":
        try:
            j = json.loads(x["input"])
        except ValueError:
            continue
        if isinstance(j.get("response"), dict) and "usage" in j["response"]:
            charge_in = j
            break
assert charge_in is not None
usage_raw = {"-1": "-1", "1.5": "1.5", "1e30": "1e30", "2^53": "9007199254740992", "1e99999": "1e99999",
             "2^53-1": "9007199254740991", "0": "0"}
for label, lit in usage_raw.items():
    j = json.loads(json.dumps(charge_in))
    j["response"]["usage"] = {"input_tokens": 7, "output_tokens": 0}
    raw = json.dumps(j).replace('"output_tokens": 0', '"output_tokens": ' + lit)
    ok = label in ("2^53-1", "0")
    call("charge output_tokens %s" % label, "usage_invalid outside 0..2^53" if not ok else "charged",
         "charge", raw=raw, check='"charged"' if ok else "usage_invalid")

# ---- 1e99999 in tool-call arguments
args = '{"x":1e99999,"y":[-2.5E-10000,1e+010000]}'
msgs = [{"role": "user", "content": "go"},
        {"role": "assistant", "content": None, "tool_calls": [{"id": "call_1", "type": "function",
         "function": {"name": "f", "arguments": args}}]},
        {"role": "tool", "tool_call_id": "call_1", "content": "done"}]
for dep in ["mockanth/claude-big", "mockoai/gpt-small"]:
    call("chat_routed %s, 1e99999 in arguments" % dep, "the arguments' numbers pass as written", "chat_routed",
         {"config": cfg, "deployment": dep, "request": {"model": "default", "max_tokens": 16, "messages": msgs,
          "tools": [{"type": "function", "function": {"name": "f", "parameters": {"type": "object"}}}]}},
         check="1e99999")
anth_answer = '{"id":"msg_1","type":"message","role":"assistant","model":"claude-big","content":[{"type":"tool_use","id":"toolu_1","name":"f","input":{"x":1e99999,"y":[-2.5E-10000]}}],"stop_reason":"tool_use","usage":{"input_tokens":5,"output_tokens":3}}'
call("reply_routed anthropic, 1e99999 in tool input", "the tool input's numbers pass as written into the arguments",
     "reply_routed", raw='{"config": %s, "deployment": "mockanth/claude-big", "request": {"model": "default", "messages": [{"role": "user", "content": "go"}]}, "response": %s}' % (json.dumps(cfg), anth_answer),
     check="1e99999")
oai_answer = '{"id":"chatcmpl-9","object":"chat.completion","created":1,"model":"gpt-small","choices":[{"index":0,"message":{"role":"assistant","content":null,"tool_calls":[{"id":"call_2","type":"function","function":{"name":"f","arguments":"{\\"x\\":1e99999}"}}]},"finish_reason":"tool_calls"}],"usage":{"prompt_tokens":5,"completion_tokens":3,"total_tokens":8}}'
call("reply_routed chat, 1e99999 in arguments", "the arguments string passes as written", "reply_routed",
     raw='{"config": %s, "deployment": "mockoai/gpt-small", "request": {"model": "default", "messages": [{"role": "user", "content": "go"}]}, "response": %s}' % (json.dumps(cfg), oai_answer),
     check="1e99999")

# A stream: an Anthropic tool_use whose input_json_delta carries 1e99999.
def sse(ev, data):
    return "event: %s\ndata: %s\n\n" % (ev, json.dumps(data, separators=(",", ":")))
events = (sse("message_start", {"type": "message_start", "message": {"id": "msg_1", "type": "message", "role": "assistant",
          "model": "claude-big", "content": [], "usage": {"input_tokens": 5, "output_tokens": 0}}})
          + sse("content_block_start", {"type": "content_block_start", "index": 0, "content_block": {"type": "tool_use", "id": "toolu_1", "name": "f", "input": {}}})
          + sse("content_block_delta", {"type": "content_block_delta", "index": 0, "delta": {"type": "input_json_delta", "partial_json": '{"x":1e99'}})
          + sse("content_block_delta", {"type": "content_block_delta", "index": 0, "delta": {"type": "input_json_delta", "partial_json": '999}'}})
          + sse("content_block_stop", {"type": "content_block_stop", "index": 0})
          + sse("message_delta", {"type": "message_delta", "delta": {"stop_reason": "tool_use"}, "usage": {"output_tokens": 3}})
          + sse("message_stop", {"type": "message_stop"}))
first = json.dumps({"config": cfg, "deployment": "mockanth/claude-big", "request": {"model": "default", "stream": True, "max_tokens": 16,
                    "messages": [{"role": "user", "content": "go"}]}, "state": ""})
lines = [first, json.dumps({"bytes": base64.b64encode(events.encode()).decode()}), json.dumps({"end": "clean"})]
p = subprocess.run([APP, "stream"], input=("\n".join(lines) + "\n").encode(), capture_output=True)
streams.append({"name": "anthropic stream, 1e99999 in input_json_delta", "why": "the arguments deltas pass as written",
                "lines": lines, "want": p.stdout.decode()})
assert "1e99" in p.stdout.decode() and "999" in p.stdout.decode(), p.stdout.decode()[:800]

json.dump({"calls": calls, "sessions": sessions, "streams": streams}, open("testdata/corpus_config.json", "w"), indent=1)
print("corpus_config.json: %d calls, %d sessions, %d streams" % (len(calls), len(sessions), len(streams)))
