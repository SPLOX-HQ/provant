#!/usr/bin/env python3
"""Writes corpus_accounting.json: one case per behaviour, each with the answer core/app gives and the
property that answer shows (corpus_accounting_test.go asserts the answer byte for byte in exec and in
lib, and the property on it):

  - a stream session's report line ({"report": ...}) in each phase: streaming, completed,
    interrupted, failed; the session goes on after it (report lines mid-stream and after each end);
  - charge with the client's request: reported (no estimate, the record of the whole raw stream);
    input-only, output-only and both sides estimated; the max_tokens cap; bytes_per_token 2 against
    the default 4; noAnswer for an HTTP error and for a stream that failed before content; a whole
    body with no usage (both sides estimated); charge without request never estimates;
  - bytes_per_token 0 and a zero denominator refused at load, naming models.<name>.bytes_per_token;
  - request members passed, translated and refused for each module; n=2 refused; values that ask
    for nothing passed;
  - Anthropic cache usage and Gemini thoughts usage in OpenAI's meaning;
  - reply stamps chatcmpl-<id> and resp_<id>, with created = time.

The wanted answers are what core/app answers, written here by running it once:
python3 testdata/gen_corpus_accounting.py ../../core/app (from internal/core). Each case's "check" is
the property the answer must show: a list of texts it must hold ("+text") or must not hold
("-text"); the generator refuses to write a case whose answer does not show it.
"""
import base64, json, math, subprocess, sys

APP = sys.argv[1] if len(sys.argv) > 1 else "../../core/app"
f = json.load(open("../gateway/testdata/features.json"))
cfg = json.loads(json.dumps(f["config"]).replace("MOCK_URL", "http://127.0.0.1:9"))
bill = dict(f["billing"])
bill["users"] = {"bob": {"plan": "pro", "anchor": 0}}
T = 1796083200 + 3600

# Providers of every dialect beside the features config's (OpenAI chat, Anthropic, Responses).
# A model without reasoning, on Anthropic: its requests have no thinking, so sampling members pass.
cfg["models"]["plain"] = {"capabilities": {"tools": True, "vision": False, "reasoning": False, "context": 200000,
                                           "max_output": 8192}, "efforts": {"none": "none"},
                         "price": {"in": 1, "out": 5, "cache_read": 0.1, "cache_write": 1.25}}
cfg["deployments"].append({"model": "plain", "provider": "mockanth", "name": "claude-plain", "issuer": "anthropic"})
cfg["providers"].update({
    "mockgem": {"module": "gemini/ai_studio", "url": "http://127.0.0.1:9", "key": "mock"},
    "mockcoh": {"module": "cohere", "url": "http://127.0.0.1:9", "key": "mock"},
    "mockoll": {"module": "ollama", "url": "http://127.0.0.1:9", "key": "mock"},
    "mockbed": {"module": "bedrock_converse", "url": "http://127.0.0.1:9", "key": "mock"},
})
cfg["deployments"] += [
    {"model": "plain", "provider": "mockgem", "name": "gem-small", "issuer": "google"},
    {"model": "plain", "provider": "mockcoh", "name": "coh-small", "issuer": "cohere"},
    {"model": "plain", "provider": "mockoll", "name": "oll-small", "issuer": "meta"},
    {"model": "plain", "provider": "mockbed", "name": "bed-small", "issuer": "amazon"},
]
MODULES = {"chat": "mockoai/gpt-small", "anthropic": "mockanth/claude-big", "gemini": "mockgem/gem-small",
           "responses": "mockresp/resp-small", "cohere": "mockcoh/coh-small", "ollama": "mockoll/oll-small",
           "bedrock_converse": "mockbed/bed-small"}


def run(cmd, raw):
    p = subprocess.run([APP, cmd], input=raw.encode(), capture_output=True)
    if p.returncode != 0:  # as core.Call words it: core <cmd>: exit status <n>: <stderr>
        return "ERR core %s: exit status %d: %s" % (cmd, p.returncode, p.stderr.decode().strip())
    return "OUT " + p.stdout.decode()


def holds(answer, check):
    for c in check:
        if c.startswith("+") and c[1:] not in answer:
            return False
        if c.startswith("-") and c[1:] in answer:
            return False
    return True


calls, streams = [], []


def call(name, why, cmd, inp=None, raw=None, check=()):
    raw = raw if raw is not None else json.dumps(inp)
    want = run(cmd, raw)
    if not holds(want, check):
        raise SystemExit("case %s: %r does not hold in %s" % (name, check, want[:600]))
    calls.append({"name": name, "why": why, "cmd": cmd, "input": raw, "want": want, "check": list(check)})
    return want


def b64(s):
    return json.dumps({"bytes": base64.b64encode(s.encode()).decode()})


def stream(name, why, lines, check=()):
    p = subprocess.run([APP, "stream"], input=("\n".join(lines) + "\n").encode(), capture_output=True)
    want = p.stdout.decode()
    if p.returncode != 0 or not holds(want, check):
        raise SystemExit("stream %s: %r does not hold in %s" % (name, check, want[:900]))
    streams.append({"name": name, "why": why, "lines": lines, "want": want, "check": list(check)})
    return want


def report_of(out):
    """The last stream_report of what a session wrote."""
    rs = [json.loads(l)["stream_report"] for l in out.splitlines() if l.startswith('{"stream_report"')]
    return rs[-1]


def sse(data, event=None):
    head = "event: %s\n" % event if event else ""
    return head + "data: %s\n\n" % (data if isinstance(data, str) else json.dumps(data, separators=(",", ":")))


def chunk(content=None, finish=None, usage=None):
    d = {"id": "up-1", "object": "chat.completion.chunk", "created": 1, "model": "gpt-small",
         "choices": [{"index": 0, "delta": ({"content": content} if content is not None else {}), "finish_reason": finish}]}
    if usage is not None:
        d = {"id": "up-1", "object": "chat.completion.chunk", "created": 1, "model": "gpt-small", "choices": [],
             "usage": usage}
    return sse(d)


REQ = {"model": "default", "stream": True, "max_tokens": 64, "messages": [{"role": "user", "content": "say hello to the world"}]}
REQ_BYTES = len("say hello to the world".encode())  # 22: the request's text bytes


def first(dep, req, **extra):
    d = {"config": cfg, "deployment": dep, "request": req, "state": ""}
    d.update(extra)
    return json.dumps(d)


REPORT = json.dumps({"report": True})

# ---------------------------------------------------------------- stream reports, each phase
oai_text = chunk("Hello") + chunk(" world, again")  # 5 + 13 = 18 content bytes
oai_end = chunk(finish="stop") + chunk(usage={"prompt_tokens": 9, "completion_tokens": 4, "total_tokens": 13}) + sse("[DONE]")
s_completed = stream("openai: report while streaming, then completed with usage",
                     "the report mid-stream holds the bytes forwarded so far, phase streaming; after the end, phase completed and the usage read",
                     [first(MODULES["chat"], dict(REQ, stream_options={"include_usage": True}), request_id="rq-c", time=T),
                      b64(oai_text), REPORT, b64(oai_end), json.dumps({"end": "clean"}), REPORT],
                     check=['+"forwarded":18,"phase":"streaming"', '+"phase":"completed"', '+"input":{"input":9',
                            '+"output":{"output":4', '+chatcmpl-rq-c', '+"created\\":%d' % T])
rep_completed = report_of(s_completed)

anth = (sse({"type": "message_start", "message": {"id": "msg_1", "type": "message", "role": "assistant", "model": "claude-big",
                                                    "content": [], "usage": {"input_tokens": 11, "output_tokens": 1}}}, "message_start")
        + sse({"type": "content_block_start", "index": 0, "content_block": {"type": "text", "text": ""}}, "content_block_start")
        + sse({"type": "content_block_delta", "index": 0, "delta": {"type": "text_delta", "text": "Bonjour le monde"}}, "content_block_delta"))
s_interrupted = stream("anthropic: cut after content",
                       "the input usage of message_start is read; the cut stream is interrupted, its output not reported",
                       [first(MODULES["anthropic"], REQ), b64(anth), REPORT, json.dumps({"end": "cut"}), REPORT, REPORT],
                       check=['+"phase":"streaming"', '+"phase":"interrupted"', '+"input":{"input":11', '+"output":null',
                              '+"forwarded":16'])
rep_interrupted = report_of(s_interrupted)

s_failed = stream("openai: an error before any content",
                  "the provider's error before content: the fallback, phase failed, nothing forwarded",
                  [first(MODULES["chat"], REQ), REPORT,
                   json.dumps({"error": {"status": 500, "body": {"error": {"message": "boom", "type": "server_error"}}}}), REPORT],
                  check=['+"forwarded":0,"phase":"streaming"', '+"fallback"', '+"forwarded":0,"phase":"failed"'])
rep_failed = report_of(s_failed)

s_errev = stream("openai: an error event after content",
                 "an error event after content: interrupted, the bytes forwarded kept",
                 [first(MODULES["chat"], REQ), b64(chunk("partial answer")),
                  b64(sse({"error": {"message": "overloaded", "type": "server_error"}})), REPORT, json.dumps({"end": "clean"}), REPORT],
                 check=['+"forwarded":14', '+"phase":"interrupted"'])

gem = sse({"candidates": [{"content": {"role": "model", "parts": [{"text": "Hallo Welt"}]}}],
           "usageMetadata": {"promptTokenCount": 6, "candidatesTokenCount": 2, "thoughtsTokenCount": 3, "totalTokenCount": 11}})
s_gem = stream("gemini: a usageMetadata chunk, then cut",
               "the input side read from the chunk's usageMetadata; cut, the output side not reported",
               [first(MODULES["gemini"], REQ), b64(gem), REPORT, json.dumps({"end": "cut"}), REPORT],
               check=['+"input":{"input":6', '+"phase":"interrupted"', '+"forwarded":10'])
rep_gem = report_of(s_gem)

resp_events = (sse({"type": "response.created", "response": {"id": "resp_up", "object": "response", "status": "in_progress", "output": []}}, "response.created")
               + sse({"type": "response.output_text.delta", "item_id": "msg_1", "output_index": 0, "content_index": 0, "delta": "Hi there"}, "response.output_text.delta"))
s_resp = stream("responses client from a chat target, stamped",
                "a Responses client's events carry resp_<request_id> and created_at = time; the report is the same",
                [first(MODULES["chat"], REQ, client="responses", request_id="rq-r", time=T + 5), b64(chunk("Hi there")), REPORT,
                 b64(chunk(finish="stop") + sse("[DONE]")), json.dumps({"end": "clean"}), REPORT],
                check=['+resp_rq-r', '+"created_at\\":%d' % (T + 5), '+"phase":"completed"', '+"forwarded":8', '-chatcmpl-'])
s_resp_up = stream("responses provider: report and cut",
                   "an OpenAI Responses provider's text deltas forwarded; cut without response.completed: interrupted, no usage",
                   [first(MODULES["responses"], REQ, client="responses", request_id="rq-p", time=T), b64(resp_events), REPORT,
                    json.dumps({"end": "cut"}), REPORT],
                   check=['+"forwarded":8', '+"phase":"interrupted"', '+resp_rq-p'])
rep_resp_cut = report_of(s_resp_up)

# ---------------------------------------------------------------- charge with the client's request
def charge_in(dep, answer, req=REQ, config=None, **extra):
    d = {"config": config or cfg, "billing": bill, "user": {"id": "bob"}, "route": "default", "deployment": dep,
         "request_id": "ch-1", "time": T, "labels": [["team", "x"]]}
    if req is not None:
        d["request"] = req
    d.update(answer)
    d.update(extra)
    return d


raw_stream = oai_text + oai_end
whole = call("charge with request, reported (report of a completed stream)",
             "the provider's counts: no estimated member, the record of the whole raw stream",
             "charge", charge_in(MODULES["chat"], {"report": rep_completed}),
             check=['+"charged"', '+"input":9', '+"output":4', '-estimated'])
same = call("charge of the whole raw stream (no request)", "the same record as the report's charge", "charge",
            charge_in(MODULES["chat"], {"stream": [raw_stream]}, req=None), check=['+"charged"', '-estimated'])
assert whole == same, (whole, same)
same2 = call("charge with request of the whole raw stream", "a whole stream is metered as its report: the same record",
             "charge", charge_in(MODULES["chat"], {"stream": [raw_stream]}), check=['+"charged"', '-estimated'])
assert same2 == whole, (same2, whole)

in_est = math.ceil(REQ_BYTES / 4)
call("charge with request, input estimated",
     "the report has the output side only: input = ceil(22 request text bytes / 4) = 6, estimated_parts [input]",
     "charge", charge_in(MODULES["chat"], {"report": {"usage": {"input": None, "output": {"output": 7, "reasoning": 0}},
                                                       "images": 0, "tool_calls": [], "forwarded": 40, "phase": "completed"}}),
     check=['+"input":%d,' % in_est, '+"output":7', '+"estimated":true', '+"estimated_parts":["input"]'])
call("charge with request, output estimated (anthropic cut)",
     "message_start's input reported (11); output = ceil(16 forwarded bytes / 4) = 4, estimated_parts [output]",
     "charge", charge_in(MODULES["anthropic"], {"report": rep_interrupted}),
     check=['+"input":11', '+"output":4', '+"estimated_parts":["output"]'])
call("charge with request, output estimated (gemini cut)",
     "usageMetadata's input reported (6); output = ceil(10 / 4) = 3", "charge",
     charge_in(MODULES["gemini"], {"report": rep_gem}), check=['+"input":6', '+"output":3', '+"estimated_parts":["output"]'])
both = {"usage": {"input": None, "output": None}, "images": 0, "tool_calls": [], "forwarded": 41, "phase": "interrupted"}
call("charge with request, both sides estimated",
     "nothing reported: input ceil(22/4) = 6, output ceil(41/4) = 11, estimated_parts [input, output]", "charge",
     charge_in(MODULES["chat"], {"report": both}),
     check=['+"input":6,', '+"output":11', '+"estimated_parts":["input","output"]'])
call("charge with request, responses provider cut",
     "the Responses provider's cut stream: both sides estimated", "charge",
     charge_in(MODULES["responses"], {"report": rep_resp_cut}), check=['+"output":2', '+"estimated_parts":["input","output"]'])
big = dict(both, forwarded=400)
call("charge with request, the max_tokens cap",
     "output = min(ceil(400/4), max_tokens 3) = 3", "charge",
     charge_in(MODULES["chat"], {"report": big}, req=dict(REQ, max_tokens=3)), check=['+"output":3', '+"estimated_parts"'])
call("charge with request, the smallest limit",
     "output = min(100, max_tokens 50, max_completion_tokens 20) = 20", "charge",
     charge_in(MODULES["chat"], {"report": big}, req=dict(REQ, max_tokens=50, max_completion_tokens=20)), check=['+"output":20'])
cfg2 = json.loads(json.dumps(cfg))
cfg2["models"]["small"]["bytes_per_token"] = 2
call("charge with request, bytes_per_token 2",
     "the model's bytes_per_token 2: input ceil(22/2) = 11, output ceil(41/2) = 21 (the default 4 gives 6 and 11)",
     "charge", charge_in(MODULES["chat"], {"report": both}, config=cfg2), check=['+"input":11,', '+"output":21'])
cfg3 = json.loads(json.dumps(cfg))
cfg3["models"]["small"]["bytes_per_token"] = {"num": 7, "den": 2}
call("charge with request, bytes_per_token 7/2",
     "a ratio: output ceil(41 * 2 / 7) = 12", "charge", charge_in(MODULES["chat"], {"report": both}, config=cfg3),
     check=['+"output":12'])
call("charge with request, the provider's error as the whole answer",
     "the provider answered its error before any content (the glue's input has no HTTP status: an error answer is "
     "given as the stream holding it): noAnswer, not charged", "charge",
     charge_in(MODULES["chat"], {"stream": [sse({"error": {"message": "boom", "type": "server_error"}})]}),
     check=['+"charge_error"', '-"charged"'])
call("charge with request, a stream that failed before content", "phase failed: noAnswer, not charged", "charge",
     charge_in(MODULES["chat"], {"report": rep_failed}), check=['+"charge_error"', '-"charged"'])
body_nousage = {"id": "chatcmpl-9", "object": "chat.completion", "created": 1, "model": "gpt-small",
                "choices": [{"index": 0, "message": {"role": "assistant", "content": "Hello, world! 12345"}, "finish_reason": "stop"}]}
call("charge with request, a whole body with no usage",
     "both sides estimated: input ceil(22/4) = 6, output ceil(19 content bytes / 4) = 5", "charge",
     charge_in(MODULES["chat"], {"response": body_nousage}, req=dict(REQ, stream=False)),
     check=['+"input":6,', '+"output":5', '+"estimated_parts":["input","output"]'])
bad = dict(body_nousage, usage={"prompt_tokens": -1, "completion_tokens": 3, "total_tokens": 2})
call("charge with request, a body whose usage is invalid",
     "usage the D1 core refused (-1): estimated, both parts", "charge",
     charge_in(MODULES["chat"], {"response": bad}, req=dict(REQ, stream=False)),
     check=['+"estimated_parts":["input","output"]'])
call("charge without request, a body with no usage", "no request: never estimates", "charge",
     charge_in(MODULES["chat"], {"response": body_nousage}, req=None), check=['+"charge_error"', '-estimated'])
anth_body = {"id": "msg_1", "type": "message", "role": "assistant", "model": "claude-big",
             "content": [{"type": "text", "text": "hi there"}], "stop_reason": "end_turn",
             "usage": {"input_tokens": 1200, "output_tokens": 30}}
call("charge with request, a whole body with usage", "the provider's counts win, no estimated member (charge's record)",
     "charge", charge_in(MODULES["anthropic"], {"response": anth_body}, req=dict(REQ, stream=False)),
     check=['+"input":1200', '+"output":30', '-estimated'])

# ---------------------------------------------------------------- bytes_per_token at load
# (A config load accepts gives a handle through the registry, whose id depends on what it saw before:
# the accepted values are shown by the charges above, which check the config first as load does.)
for label, v in [("0", 0), ("num 0", {"num": 0, "den": 3}), ("den 0", {"num": 4, "den": 0})]:
    c = json.loads(json.dumps(cfg))
    c["models"]["small"]["bytes_per_token"] = v
    call("load, bytes_per_token %s" % label, "refused naming models.small.bytes_per_token", "load",
         {"config": c, "billing": bill}, check=['+models.small.bytes_per_token', '+invalid_config'])
    call("charge with request, bytes_per_token %s" % label, "the charge checks the config first: refused the same way",
         "charge", charge_in(MODULES["chat"], {"report": both}, config=c), check=['+models.small.bytes_per_token', '+invalid_config'])

# ---------------------------------------------------------------- request members per dialect
BASE = {"model": "default", "messages": [{"role": "user", "content": "hello"}], "max_tokens": 32}


def routed(name, why, module, extra, check):
    req = dict(BASE)
    req.update(extra)
    call("chat_routed %s: %s" % (module, name), why, "chat_routed",
         {"config": cfg, "deployment": MODULES[module], "request": req}, check=check)


ROUTED_OK = '+OUT /'
REFUSED = ['+400', '+"type":"unsupported_feature"', '+"rule":"unsupported_for_target"']
routed("seed, response_format, logprobs, n 1 passed", "the standard members reach an OpenAI-chat target as sent", "chat",
       {"seed": 7, "response_format": {"type": "json_object"}, "logprobs": True, "top_logprobs": 2, "n": 1,
        "presence_penalty": 0.5, "frequency_penalty": 0.25, "temperature": 0.3, "top_p": 0.9, "stop": ["END"]},
       [ROUTED_OK, '+"seed":7', '+"response_format":{"type":"json_object"}', '+"logprobs":true', '+"top_logprobs":2',
        '+"presence_penalty":0.5', '+"temperature":0.3', '+"stop":["END"]'])
routed("n 2 refused", "n above 1: refused by name", "chat", {"n": 2}, ['+400', '+"param":"n"'])
routed("an unknown member refused", "a member no target carries: unsupported_for_target naming it", "chat",
       {"best_of": 3}, ['+400', '+"param":"best_of"'])
call("chat_routed anthropic: temperature, top_p, stop translated", "Anthropic (no thinking): temperature, top_p, stop_sequences",
     "chat_routed", {"config": cfg, "deployment": "mockanth/claude-plain",
                     "request": dict(BASE, temperature=0.3, top_p=0.9, stop=["END", "STOP"])},
     check=[ROUTED_OK, '+"temperature":0.3', '+"top_p":0.9', '+"stop_sequences":["END","STOP"]'])
routed("temperature with thinking refused", "Anthropic with thinking on: a temperature other than 1 is refused by name",
       "anthropic", {"temperature": 0.3}, REFUSED + ['+"param":"temperature"'])
routed("logprobs refused", "Anthropic cannot carry logprobs: 400 naming it, no upstream request", "anthropic",
       {"logprobs": True}, REFUSED + ['+"param":"logprobs"'])
routed("seed refused", "Anthropic cannot carry seed", "anthropic", {"seed": 3}, REFUSED + ['+"param":"seed"'])
routed("values that ask for nothing passed", "null, n 1, logprobs false, an empty stop: nothing asked, nothing refused",
       "anthropic", {"seed": None, "n": 1, "logprobs": False, "stop": []}, [ROUTED_OK, '-unsupported'])
routed("n 2 refused", "n above 1: refused for every dialect", "anthropic", {"n": 2}, ['+400', '+"param":"n"'])
routed("temperature, top_p, stop, seed translated", "Gemini: generationConfig temperature, topP, stopSequences, seed",
       "gemini", {"temperature": 0.3, "top_p": 0.9, "stop": ["END"], "seed": 5},
       [ROUTED_OK, '+"generationConfig"', '+"temperature":0.3', '+"topP":0.9', '+"stopSequences":["END"]', '+"seed":5'])
routed("logprobs refused", "Gemini cannot carry logprobs", "gemini", {"logprobs": True}, REFUSED + ['+"param":"logprobs"'])
routed("n 2 refused", "n above 1", "gemini", {"n": 2}, ['+400', '+"param":"n"'])
routed("response_format translated", "Responses: text.format", "responses",
       {"response_format": {"type": "json_object"}, "temperature": 0.2}, [ROUTED_OK, '+"text":{"format":{"type":"json_object"}}'])
routed("logprobs refused", "a Responses target cannot carry logprobs", "responses", {"logprobs": True},
       REFUSED + ['+"param":"logprobs"'])
routed("n 2 refused", "n above 1", "responses", {"n": 2}, ['+400', '+"param":"n"'])
routed("seed and penalties translated", "Cohere: seed, the penalties", "cohere",
       {"seed": 11, "presence_penalty": 0.5, "temperature": 0.4}, [ROUTED_OK, '+"seed":11', '+"presence_penalty":0.5'])
routed("logprobs refused", "Cohere cannot carry logprobs", "cohere", {"logprobs": True}, REFUSED + ['+"param":"logprobs"'])
routed("n 2 refused", "n above 1", "cohere", {"n": 2}, ['+400', '+"param":"n"'])
routed("seed and response_format translated", "Ollama: options.seed, format", "ollama",
       {"seed": 13, "response_format": {"type": "json_object"}, "temperature": 0.4},
       [ROUTED_OK, '+"seed":13', '+"format":"json"'])
routed("logprobs refused", "Ollama cannot carry logprobs", "ollama", {"logprobs": True}, REFUSED + ['+"param":"logprobs"'])
routed("n 2 refused", "n above 1", "ollama", {"n": 2}, ['+400', '+"param":"n"'])
routed("temperature, top_p, stop translated", "Bedrock Converse: inferenceConfig temperature, topP, stopSequences",
       "bedrock_converse", {"temperature": 0.3, "top_p": 0.9, "stop": ["END"]},
       [ROUTED_OK, '+"temperature":0.3', '+"topP":0.9', '+"stopSequences":["END"]'])
routed("seed refused", "Bedrock Converse cannot carry seed", "bedrock_converse", {"seed": 3}, REFUSED + ['+"param":"seed"'])
routed("n 2 refused", "n above 1", "bedrock_converse", {"n": 2}, ['+400', '+"param":"n"'])
routed("two different end users refused", "user and safety_identifier differ: invalid_request, param user", "chat",
       {"user": "u1", "safety_identifier": "u2"}, ['+400', '+"param":"user"'])
routed("the smaller limit", "max_tokens 32 and max_completion_tokens 16: the smaller, 16", "anthropic",
       {"max_completion_tokens": 16}, [ROUTED_OK, '+"max_tokens":16'])
call("responses_read reasoning.summary accepted", "the chat request without it", "responses_read",
     {"request": {"model": "default", "input": "hi", "reasoning": {"summary": "auto"}}},
     check=['+"chat"', '-reasoning', '-"error"'])
call("responses_read text.format json_schema", "the chat request with response_format", "responses_read",
     {"request": {"model": "default", "input": "hi", "text": {"format": {"type": "json_schema", "name": "x",
                                                                         "schema": {"type": "object"}}}}},
     check=['+"chat"', '+"response_format"', '+json_schema'])

# ---------------------------------------------------------------- client usage in OpenAI's meaning, stamps
anth_cache = dict(anth_body, usage={"input_tokens": 100, "output_tokens": 20, "cache_read_input_tokens": 300,
                                    "cache_creation_input_tokens": 50})
call("reply_routed anthropic, cache usage in OpenAI's meaning",
     "prompt_tokens = 100 + 300 + 50 = 450, cached_tokens 300, total 470; stamped chatcmpl-rq-a, created = time",
     "reply_routed", {"config": cfg, "deployment": MODULES["anthropic"], "request": dict(BASE), "response": anth_cache,
                      "request_id": "rq-a", "time": T + 7},
     check=['+"prompt_tokens":450', '+"cached_tokens":300', '+"completion_tokens":20', '+"total_tokens":470',
            '+"id":"chatcmpl-rq-a"', '+"created":%d' % (T + 7)])
gem_body = {"candidates": [{"content": {"role": "model", "parts": [{"text": "Hallo"}]}, "finishReason": "STOP"}],
            "usageMetadata": {"promptTokenCount": 6, "candidatesTokenCount": 2, "thoughtsTokenCount": 3, "totalTokenCount": 11}}
call("reply_routed gemini, thoughts in OpenAI's meaning",
     "completion_tokens = 2 + 3 thoughts = 5, reasoning_tokens 3, total 11", "reply_routed",
     {"config": cfg, "deployment": MODULES["gemini"], "request": dict(BASE), "response": gem_body, "request_id": "rq-g", "time": T},
     check=['+"completion_tokens":5', '+"reasoning_tokens":3', '+"total_tokens":11', '+"id":"chatcmpl-rq-g"'])
call("charge of the same anthropic body", "billing unchanged: the ledger's counts are the provider's (input 100, cache 300/50)",
     "charge", charge_in(MODULES["anthropic"], {"response": anth_cache}, req=None),
     check=['+"input":100', '+"cache_read":300', '+"cache_write":50'])
call("reply_routed, a responses client's stamp", "client responses: the chat reply is stamped resp_<request_id>",
     "reply_routed", {"config": cfg, "deployment": MODULES["chat"], "request": dict(BASE), "client": "responses",
                      "response": dict(body_nousage, usage={"prompt_tokens": 3, "completion_tokens": 2, "total_tokens": 5}),
                      "request_id": "rq-x", "time": T + 9},
     check=['+resp_rq-x', '+%d' % (T + 9)])
call("reply_routed, no stamp given", "absent request_id and time: chatcmpl-1 and 0", "reply_routed",
     {"config": cfg, "deployment": MODULES["anthropic"], "request": dict(BASE), "response": anth_body},
     check=['+"id":"chatcmpl-1"', '+"created":0'])

json.dump({"calls": calls, "streams": streams}, open("testdata/corpus_accounting.json", "w"), indent=1)
print("corpus_accounting.json: %d calls, %d streams" % (len(calls), len(streams)))
