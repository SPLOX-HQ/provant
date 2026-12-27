#!/usr/bin/env python3
"""Writes corpus_commands.json: inputs for embeddings, Responses to chat targets and meter values,
and charge of an embeddings answer, with their errors, and stream sessions with
"client": "responses". corpus_test.go reads it beside corpus.json; corpus_baseline_test.go compares
the answers to both with the recorded ones (baseline_answers.json).

Run from internal/core: python3 testdata/gen_corpus_commands.py
(no binary needed: every input is written out here)."""
import base64, json

f = json.load(open("../gateway/testdata/features.json"))
cfg = json.loads(json.dumps(f["config"]).replace("MOCK_URL", "http://127.0.0.1:9"))
bill = dict(f["billing"])
bill["users"] = {"alice": {"plan": "free", "anchor": 0}, "bob": {"plan": "pro", "anchor": 0, "rpm": 2},
                 "dave": {"plan": "prepaid", "anchor": 0}}
bill["keys"] = {"kh1": {"user": "bob", "routes": ["embed", "cheap"]}}
T = 1796083200 + 3600

calls = []
def add(cmd, inp, raw=None):
    calls.append({"cmd": cmd, "input": raw if raw is not None else json.dumps(inp)})

# ---- embeddings_routed
def er(dep, **req):
    r = {"model": "embed", "input": "hello"}
    r.update(req)
    return {"config": cfg, "deployment": dep, "request": r}
add("embeddings_routed", er("mockoai/text-embed"))
add("embeddings_routed", er("mockoai/text-embed", input=["a", "b"], dimensions=256, encoding_format="base64", user="alice"))
add("embeddings_routed", er("mockoai/text-embed", input=[1, 2, 3]))
add("embeddings_routed", er("mockoai/text-embed", input=[[1, 2], [3]]))
add("embeddings_routed", er("mockoai/text-embed", encoding_format="float", dimensions=None))
add("embeddings_routed", er("mockoai/gpt-small"))                       # a model without embeddings
add("embeddings_routed", er("mockanth/claude-big"))
add("embeddings_routed", er("mockresp/resp-small"))
add("embeddings_routed", er("nope/x"))                                   # unknown deployment
add("embeddings_routed", er("mockoai/text-embed", stream=True))          # a member it refuses
add("embeddings_routed", er("mockoai/text-embed", input=[]))
add("embeddings_routed", er("mockoai/text-embed", dimensions=0))
add("embeddings_routed", er("mockoai/text-embed", encoding_format="hex"))
add("embeddings_routed", {"config": {"version": 1}, "deployment": "x", "request": {"input": "a"}})
add("embeddings_routed", {"config": cfg, "deployment": "mockoai/text-embed"})  # usage error

# ---- route_embeddings / admit_embeddings
def rq(model, **kw):
    q = {"config": cfg, "secret": "s3cret", "key": "sk-app-e2e", "request": {"model": model, "input": "hello world"},
         "attempts": [], "health": [], "now": T, "random": 7}
    q.update(kw)
    return q
for r in ["embed", "cheap", "resp", "missing"]:
    add("route_embeddings", rq(r))
add("route_embeddings", rq("embed", attempts=[{"deployment": "mockoai/text-embed", "class": "overloaded", "message": "busy"}]))
add("route_embeddings", rq("embed", health=[{"deployment": "mockoai/text-embed", "failures": [T - 5], "paused_until": T + 30}]))
add("route_embeddings", None, raw='{"config": 1}')
adm = {"route_query": rq("embed"), "billing": bill, "user": {"id": "bob"}, "counters": [], "balance": None,
       "requests": 0, "tokens": 0}
add("admit_embeddings", adm)
add("admit_embeddings", dict(adm, user={"id": "zed"}))
add("admit_embeddings", dict(adm, user={"key": "kh1"}))
add("admit_embeddings", dict(adm, user={"id": "dave"}))
add("admit_embeddings", dict(adm, requests=2))
add("admit_embeddings", dict(adm, route_query=rq("cheap")))
add("admit_embeddings", dict(adm, user={"id": "alice"}, counters=[{"scope": "user", "limit": "month", "start": 1796083200,
                                                                   "spent": {"num": 101, "den": 1}}]))
add("admit_embeddings", None, raw="{")

# ---- charge of an embeddings answer (input tokens only)
emb_answer = {"object": "list", "data": [{"object": "embedding", "index": 0, "embedding": [0.125, -0.5, 0.25]}],
              "model": "text-embed", "usage": {"prompt_tokens": 7, "total_tokens": 7}}
chg = {"config": cfg, "billing": bill, "user": {"id": "bob"}, "route": "embed", "deployment": "mockoai/text-embed",
       "response": emb_answer, "request_id": "e1", "time": T, "labels": [["team", "x"]]}
add("charge", chg)
add("charge", dict(chg, response=dict(emb_answer, usage={"prompt_tokens": 3000000, "total_tokens": 3000000}), request_id="e2"))
add("charge", dict(chg, user={"id": "dave"}, request_id="e3"))
add("usage", {"config": cfg, "deployment": "mockoai/text-embed", "response": emb_answer})

# ---- responses_read
def rr(**req):
    r = {"model": "cheap"}
    r.update(req)
    return {"request": r}
add("responses_read", rr(input="hi"))
add("responses_read", rr(instructions="be brief", input="hi", max_output_tokens=300, stream=True,
                          reasoning={"effort": "low"}, temperature=0.5, user="alice"))
add("responses_read", rr(input=[{"role": "user", "content": [{"type": "input_text", "text": "look"},
                                                            {"type": "input_image", "image_url": "https://x/y.png"}]},
                                {"type": "function_call", "call_id": "c1", "name": "f", "arguments": "{}"},
                                {"type": "function_call_output", "call_id": "c1", "output": "42"}],
                          tools=[{"type": "function", "name": "f", "parameters": {"type": "object"}}], tool_choice="auto"))
add("responses_read", rr(input="hi", store=False, include=[], reasoning={"summary": "auto"}))
add("responses_read", rr(input="hi", include=["message.output_text.logprobs", "reasoning.encrypted_content"]))
add("responses_read", rr(input="hi", previous_response_id="resp_1"))
add("responses_read", rr(input="hi", tools=[{"type": "web_search"}]))
add("responses_read", rr(input="hi", metadata={"a": "b"}))
add("responses_read", rr(input="hi", store=True))
add("responses_read", rr(input="hi", text={"format": {"type": "json_schema"}}))
add("responses_read", rr(input=5))
add("responses_read", rr(input=[{"type": "item_reference", "id": "x"}]))
add("responses_read", None, raw='{"request": 1}')
add("responses_read", None, raw='{}')

# ---- responses_reply
cc = {"id": "chatcmpl-1", "object": "chat.completion", "created": 0, "model": "gpt-small",
      "choices": [{"index": 0, "message": {"role": "assistant", "content": "hey"}, "finish_reason": "stop"}],
      "usage": {"prompt_tokens": 3, "completion_tokens": 2, "total_tokens": 5}}
add("responses_reply", {"status": 200, "headers": [], "body": cc})
add("responses_reply", {"status": 200, "headers": [["x-a", "b"]], "body": dict(cc, choices=[{"index": 0, "message": {
    "role": "assistant", "content": None, "tool_calls": [{"id": "c1", "type": "function", "function": {"name": "f", "arguments": "{}"}}]},
    "finish_reason": "tool_calls"}])})
add("responses_reply", {"status": 200, "headers": [], "body": dict(cc, choices=[{"index": 0, "message": {"role": "assistant",
    "content": "cut"}, "finish_reason": "length"}])})
add("responses_reply", {"status": 429, "headers": [], "body": {"error": {"message": "slow down", "type": "rate_limited"}}})
add("responses_reply", {"status": 200, "body": cc})                      # usage error: no headers? (as the core reads it)
add("responses_reply", None, raw='{"status": "x"}')

# ---- dialect_of
for d in ["mockoai/gpt-small", "mockanth/claude-big", "mockresp/resp-small", "mockoai/text-embed", "nope/x"]:
    add("dialect_of", {"config": cfg, "deployment": d})
add("dialect_of", {"config": {"version": 1}, "deployment": "x"})
add("dialect_of", {"config": cfg})

# ---- meter_value
cent = {"credits": {"num": 1, "den": 100}}
add("meter_value", {"amount": {"num": "3", "den": "8"}, "unit": cent, "carry": {"num": "5", "den": "8"}, "rounding": "floor"})
add("meter_value", {"amount": {"num": "3", "den": "800"}, "unit": cent, "carry": {"num": "5", "den": "8"}})
add("meter_value", {"amount": {"num": "3", "den": "800"}, "unit": cent, "carry": None})
add("meter_value", {"amount": {"num": 3, "den": 800}, "unit": cent})
add("meter_value", {"amount": {"num": "7", "den": "2"}, "unit": "usd", "carry": {"num": "1", "den": "2"}})
add("meter_value", {"amount": {"num": "123456789012345678901234567890", "den": "7"}, "unit": cent,
                    "carry": {"num": "6", "den": "7"}})
add("meter_value", {"amount": {"num": "1", "den": "1"}, "unit": "tokens"})
add("meter_value", {"amount": {"num": "1", "den": "0"}, "unit": cent})
add("meter_value", {"amount": {"num": "1", "den": "2"}, "unit": cent, "carry": {"num": "1", "den": "0"}})
add("meter_value", {"amount": {"num": "1", "den": "2"}, "unit": cent, "rounding": "ceil"})
add("meter_value", {"amount": {"num": "-1", "den": "2"}, "unit": cent})
add("meter_value", None, raw="[]")

# ---- stream sessions with "client": "responses"
def b64(x):
    return base64.b64encode(x.encode()).decode()
def chunk(**d):
    base = {"id": "chatcmpl-u1", "object": "chat.completion.chunk", "created": 1, "model": "gpt-small"}
    base.update(d)
    return "data: " + json.dumps(base) + "\n\n"
chat_sse = [chunk(choices=[{"index": 0, "delta": {"role": "assistant", "content": ""}, "finish_reason": None}]),
            chunk(choices=[{"index": 0, "delta": {"content": "Hel"}, "finish_reason": None}]),
            chunk(choices=[{"index": 0, "delta": {"content": "lo"}, "finish_reason": None}]),
            chunk(choices=[{"index": 0, "delta": {}, "finish_reason": "stop"}]),
            chunk(choices=[], usage={"prompt_tokens": 12, "completion_tokens": 2, "total_tokens": 14}),
            "data: [DONE]\n\n"]
anth = {"id": "msg_1", "type": "message", "role": "assistant", "model": "claude-big", "content": [],
        "stop_reason": None, "usage": {"input_tokens": 12, "output_tokens": 1}}
anth_sse = ["event: message_start\ndata: " + json.dumps({"type": "message_start", "message": anth}) + "\n\n",
            "event: content_block_start\ndata: " + json.dumps({"type": "content_block_start", "index": 0, "content_block": {"type": "text", "text": ""}}) + "\n\n",
            "event: content_block_delta\ndata: " + json.dumps({"type": "content_block_delta", "index": 0, "delta": {"type": "text_delta", "text": "Hi"}}) + "\n\n",
            "event: content_block_stop\ndata: " + json.dumps({"type": "content_block_stop", "index": 0}) + "\n\n",
            "event: message_delta\ndata: " + json.dumps({"type": "message_delta", "delta": {"stop_reason": "end_turn"}, "usage": {"output_tokens": 5}}) + "\n\n",
            "event: message_stop\ndata: " + json.dumps({"type": "message_stop"}) + "\n\n"]
req = {"model": "cheap", "messages": [{"role": "user", "content": "hello"}], "max_tokens": 50, "stream": True}
def first(dep, **kw):
    x = {"config": cfg, "deployment": dep, "request": req, "state": "", "client": "responses"}
    x.update(kw)
    return json.dumps(x)
whole = "".join(chat_sse)
profile = {"module": "anthropic/anthropic", "issuer": "anthropic", "account": "a", "model": "claude-big",
           "model_family": "claude", "account_bound": False, "model_rule": "any",
           "efforts": {"low": "low", "high": "high"}, "foreign_reasoning": "drop", "hide_provider": False,
           "context_limit": 200000}
streams = [
    [first("mockoai/gpt-small")] + [json.dumps({"bytes": b64(c)}) for c in chat_sse] + [json.dumps({"end": "clean"})],
    [first("mockoai/gpt-small")] + [json.dumps({"bytes": b64(whole[i:i + 23])}) for i in range(0, len(whole), 23)] + [json.dumps({"end": "clean"})],
    [first("mockanth/claude-big", request=dict(req, model="default"))] + [json.dumps({"bytes": b64(c)}) for c in anth_sse] + [json.dumps({"end": "clean"})],
    [first("mockoai/gpt-small"), json.dumps({"bytes": b64(chat_sse[0] + chat_sse[1])}), json.dumps({"end": "cut"})],
    [first("mockoai/gpt-small"), json.dumps({"error": {"status": 503, "body": {"error": {"message": "busy", "type": "server_error"}}}})],
    [json.dumps({"profile": profile, "request": dict(req, model="x"), "client": "responses"})] + [json.dumps({"bytes": b64(c)}) for c in anth_sse] + [json.dumps({"end": "clean"})],
    [first("mockoai/gpt-small", client="chat")] + [json.dumps({"bytes": b64(c)}) for c in chat_sse] + [json.dumps({"end": "clean"})],
    [first("mockoai/gpt-small", request={"model": "cheap"})],
]
json.dump({"calls": calls, "streams": streams}, open("testdata/corpus_commands.json", "w"), indent=0)
print(len(calls), "calls,", len(streams), "streams")
