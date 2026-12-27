#!/usr/bin/env python3
"""Writes corpus.json: inputs for every core command and whole stream sessions, used by
corpus_test.go to check that the exec and lib backends answer byte-identical output.

Run from internal/core: python3 testdata/gen_corpus.py ../../core/app
(the binary is used only to chain answers, e.g. a charge record into ledger_step)."""
import base64, json, subprocess, sys

APP = sys.argv[1]
f = json.load(open("../gateway/testdata/e2e.json"))
cfg = json.loads(json.dumps(f["config"]).replace("MOCK_URL", "http://127.0.0.1:9"))
bill = f["billing"]
bill = dict(bill)
bill["users"] = {"alice": {"plan": "free", "anchor": 0}, "bob": {"plan": "pro", "anchor": 0},
                 "dave": {"plan": "prepaid", "anchor": 0}}
bill["keys"] = {"kh1": {"user": "bob", "routes": ["default"]}}
T = 1796083200 + 3600

def run(cmd, inp):
    p = subprocess.run([APP, cmd], input=json.dumps(inp).encode(), capture_output=True)
    return p.stdout.decode()

calls = []
def add(cmd, inp, raw=None):
    calls.append({"cmd": cmd, "input": raw if raw is not None else json.dumps(inp)})

profile = {"module": "anthropic/anthropic", "issuer": "anthropic", "account": "a", "model": "claude-big",
           "model_family": "claude", "account_bound": False, "model_rule": "any",
           "efforts": {"low": "low", "high": "high"}, "foreign_reasoning": "drop", "hide_provider": False,
           "context_limit": 200000}
req = {"model": "default", "messages": [{"role": "user", "content": "hello"}], "max_tokens": 50}
anth = {"id": "msg_1", "type": "message", "role": "assistant", "model": "claude-big",
        "content": [{"type": "text", "text": "hi there"}], "stop_reason": "end_turn",
        "usage": {"input_tokens": 1200, "output_tokens": 30}}
big = dict(anth, usage={"input_tokens": 3000000, "output_tokens": 500})

add("chat", {"profile": profile, "request": req})
add("chat", {"profile": profile, "request": {"model": "x"}})
add("reply", {"profile": profile, "request": req, "response": anth})
add("chat_routed", {"config": cfg, "deployment": "mockanth/claude-big", "request": req})
add("chat_routed", {"config": cfg, "deployment": "mockoai/gpt-small", "request": dict(req, stream=True)})
add("chat_routed", {"config": cfg, "deployment": "nope/x", "request": req})
add("reply_routed", {"config": cfg, "deployment": "mockanth/claude-big", "request": req, "response": anth, "state": ""})
def rq(model, **kw):
    q = {"config": cfg, "secret": "s3cret", "key": "sk-app-e2e", "request": dict(req, model=model), "attempts": [],
         "health": [], "now": T, "random": 7}
    q.update(kw)
    return q
for r in ["default", "cheap", "fallback", "missing"]:
    add("route", rq(r))
add("route", rq("fallback", attempts=[{"deployment": "mockoai/fail-small", "class": "server_error", "message": "boom"}], random=1))
add("route", rq("default", health=[{"deployment": "mockanth/claude-big", "failures": [T - 5, T - 3], "paused_until": T + 30}]))
add("usage", {"config": cfg, "deployment": "mockanth/claude-big", "response": anth})
add("explain", {"config": cfg, "route": "default", "properties": []})
add("explain", {"config": cfg, "route": "fallback", "properties": [{"price_in_at_most": 1}]})
adm = {"route_query": rq("default"), "billing": bill, "user": {"id": "bob"}, "counters": [], "balance": None,
       "requests": 0, "tokens": 0}
add("admit", adm)
add("admit", dict(adm, user={"id": "zed"}))
add("admit", dict(adm, user={"key": "kh1"}))
add("admit", dict(adm, user={"id": "dave"}))
add("admit", dict(adm, user={"id": "bob"}, requests=10000))
add("admit", dict(adm, user={"id": "alice"}, counters=[{"scope": "user", "limit": "month", "start": 1796083200,
                                                         "spent": {"num": 101, "den": 1}}]))
chg = {"config": cfg, "billing": bill, "user": {"id": "bob"}, "route": "default", "deployment": "mockanth/claude-big",
       "response": anth, "request_id": "r1", "time": T, "labels": [["team", "x"]]}
add("charge", chg)
add("charge", dict(chg, response=big, request_id="r2"))
add("charge", dict(chg, user={"id": "dave"}, request_id="r3"))
add("convert", {"unit": {"credits": {"num": 1, "den": 100}}, "amount": {"num": 3, "den": 2}, "direction": "to_unit"})
add("convert", {"unit": {"credits": {"num": 1, "den": 100}}, "amount": 5, "direction": "to_usd"})
add("convert", {"unit": "tokens", "amount": 5, "direction": "to_usd"})
for k in ["calendar_day", "calendar_month", {"rolling_hours": 5}, {"rolling_days": 7}, {"rolling_hours": 0}]:
    add("window_of", {"kind": k, "anchor": 1000, "now": T})

settings = {"balance_low": {"num": 5, "den": 1}, "usage_recorded": True}
empty = {"records": [], "counters": [], "balances": [], "ops": [], "marks": []}
recs = [json.loads(run("charge", c))["charged"] for c in
        [chg, dict(chg, response=big, request_id="r2"), dict(chg, user={"id": "dave"}, request_id="r3")]]
for rec in recs:
    add("ledger_step", {"config": cfg, "billing": bill, "settings": settings, "slice": empty,
                        "event": {"charged": {"record": rec, "time": T}}})
st = json.loads(run("ledger_step", {"config": cfg, "billing": bill, "settings": settings, "slice": empty,
                                    "event": {"charged": {"record": recs[1], "time": T}}}))["ledger_stepped"]
add("ledger_step", {"config": cfg, "billing": bill, "settings": settings, "slice": st["slice"],
                    "event": {"charged": {"record": recs[1], "time": T}}})
add("ledger_step", {"config": cfg, "billing": bill, "settings": settings, "slice": empty,
                    "event": {"balance_op": {"op_id": "op1", "owner": {"scope": "user", "id": "dave"}, "amount": {"num": 10, "den": 1}}}})
add("ledger_step", {"config": cfg, "billing": bill, "settings": settings, "slice": empty,
                    "event": {"refused": {"request_id": "r9", "user": "alice", "route": "default", "refusal": {"unknown_user": "alice"}}}})
add("ledger_step", {"config": cfg, "billing": bill, "settings": settings, "slice": empty,
                    "event": {"balance_op": {"op_id": "", "owner": {"scope": "user", "id": "dave"}, "amount": {"num": 1, "den": 1}}}})
counters = [w["upsert_counter"] for w in st["writes"] if "upsert_counter" in w]
uv = {"config": cfg, "billing": bill, "user": {"id": "bob"}, "counters": counters, "balance": None, "now": T}
add("usage_view", uv)
add("usage_view", dict(uv, user={"id": "dave"}, counters=[], balance={"num": -3, "den": 2}))
add("usage_view", dict(uv, user={"id": "nobody"}))
add("usage_view", dict(uv, user={"key": "kh1"}))
# Malformed and error inputs (usage errors: exit 2, stderr).
add("admit", None, raw="{")
add("charge", None, raw="")
add("ledger_step", {"config": cfg})
add("usage_view", None, raw="[]")
add("window_of", {"kind": "fortnight", "now": 1})
add("nonsense", {"a": 1})
add("route", None, raw='{"config": 1}')
add("chat", None, raw="\xff\xfe not json")

sse = ["event: message_start\ndata: " + json.dumps({"type": "message_start", "message": dict(anth, content=[], usage={"input_tokens": 12, "output_tokens": 1})}) + "\n\n",
       "event: content_block_start\ndata: " + json.dumps({"type": "content_block_start", "index": 0, "content_block": {"type": "text", "text": ""}}) + "\n\n",
       "event: content_block_delta\ndata: " + json.dumps({"type": "content_block_delta", "index": 0, "delta": {"type": "text_delta", "text": "Hel"}}) + "\n\n",
       "event: content_block_delta\ndata: " + json.dumps({"type": "content_block_delta", "index": 0, "delta": {"type": "text_delta", "text": "lo"}}) + "\n\n",
       "event: content_block_stop\ndata: " + json.dumps({"type": "content_block_stop", "index": 0}) + "\n\n",
       "event: message_delta\ndata: " + json.dumps({"type": "message_delta", "delta": {"stop_reason": "end_turn"}, "usage": {"output_tokens": 5}}) + "\n\n",
       "event: message_stop\ndata: " + json.dumps({"type": "message_stop"}) + "\n\n"]
def b64(x):
    return base64.b64encode(x.encode()).decode()
first = json.dumps({"config": cfg, "deployment": "mockanth/claude-big", "request": dict(req, stream=True), "state": ""})
whole = "".join(sse)
streams = [
    [first] + [json.dumps({"bytes": b64(c)}) for c in sse] + [json.dumps({"end": "clean"})],
    [first] + [json.dumps({"bytes": b64(whole[i:i + 17])}) for i in range(0, len(whole), 17)] + [json.dumps({"end": "clean"})],
    [first, json.dumps({"bytes": b64(sse[0])}), json.dumps({"end": "cut"})],
    [first, json.dumps({"error": {"status": 529, "body": {"type": "error", "error": {"type": "overloaded_error", "message": "busy"}}}})],
    [json.dumps({"profile": profile, "request": dict(req, stream=True)})] + [json.dumps({"bytes": b64(c)}) for c in sse] + [json.dumps({"end": "clean"})],
    [first, json.dumps({"bytes": b64(sse[0])}), "not json", json.dumps({"end": "clean"})],
    [first, json.dumps({"bytes": "!!!"})],
    ["{bad first line"],
    [json.dumps({"config": cfg, "deployment": "mockanth/claude-big", "request": {"model": "default"}, "state": ""})],
]
json.dump({"calls": calls, "streams": streams}, open("testdata/corpus.json", "w"), indent=0)
print(len(calls), "calls,", len(streams), "streams")
