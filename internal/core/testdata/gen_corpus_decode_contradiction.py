#!/usr/bin/env python3
"""Writes corpus_decode_contradiction.json: OpenAI Responses streams whose deltas contradict their
closing event, and the same streams without the contradiction, each with the answer of core/app and
the property that answer shows (corpus_decode_contradiction_test.go asserts the answer byte for byte
in exec and in lib, and the property on it):

  - decodeStream (the one-shot `reply_routed` of a whole stream, "stream": [...]) refuses, with the
    malformed error "a stream whose events do not add up as they arrive", a stream whose shown
    tool-call argument deltas {"a":1} response.completed closes with {"a":2} (call 0), and one whose
    text deltas "Hello" it closes as "Goodbye" (call 2);
  - the same streams without the contradiction decode (calls 1 and 3);
  - the stream sessions (`app stream`, the path the gateway streams through) of the same two
    tool-call streams: the contradicting one ends with the malformed error event (stream 0), the
    agreeing one completes (stream 1).

  python3 testdata/gen_corpus_decode_contradiction.py ../../core/app   (from internal/core)

Each case's "check" is the property the answer must show ("+text" it holds, "-text" it does not
hold); the generator refuses to write a case whose answer does not show it.
"""
import base64, json, subprocess, sys

APP = sys.argv[1] if len(sys.argv) > 1 else "../../core/app"
f = json.load(open("../gateway/testdata/features.json"))
cfg = json.loads(json.dumps(f["config"]).replace("MOCK_URL", "http://127.0.0.1:9"))
DEP = "mockresp/resp-small"  # an OpenAI Responses deployment of the features config
MALFORMED = "a stream whose events do not add up as they arrive"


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


def call(name, why, cmd, inp, check):
    raw = json.dumps(inp)
    want = run(cmd, raw)
    if not holds(want, check):
        raise SystemExit("case %s: %r does not hold in %s" % (name, check, want[:600]))
    calls.append({"name": name, "why": why, "cmd": cmd, "input": raw, "want": want, "check": list(check)})


def stream(name, why, lines, check):
    p = subprocess.run([APP, "stream"], input=("\n".join(lines) + "\n").encode(), capture_output=True)
    want = p.stdout.decode()
    if p.returncode != 0 or not holds(want, check):
        raise SystemExit("stream %s: %r does not hold in %s" % (name, check, want[:900]))
    streams.append({"name": name, "why": why, "lines": lines, "want": want, "check": list(check)})


def sse(data, event):
    return "event: %s\ndata: %s\n\n" % (event, json.dumps(dict(data, type=event), separators=(",", ":")))


USAGE = {"input_tokens": 9, "output_tokens": 4, "total_tokens": 13}
CREATED = sse({"response": {"id": "resp_up", "object": "response", "status": "in_progress", "output": []}}, "response.created")


def completed(item):
    return sse({"response": {"id": "resp_up", "object": "response", "created_at": 1, "status": "completed",
                             "model": "resp-small", "output": [item], "usage": USAGE}}, "response.completed")


def tool_events(deltas, final):
    """A function call whose argument deltas are `deltas` and that response.completed closes with `final`."""
    fc = {"type": "function_call", "id": "fc_1", "call_id": "call_1", "name": "get_weather", "arguments": "",
          "status": "in_progress"}
    done = dict(fc, arguments=final, status="completed")
    ev = [CREATED, sse({"output_index": 0, "item": fc}, "response.output_item.added")]
    ev += [sse({"item_id": "fc_1", "output_index": 0, "delta": d}, "response.function_call_arguments.delta") for d in deltas]
    ev += [sse({"item_id": "fc_1", "output_index": 0, "arguments": "".join(deltas)}, "response.function_call_arguments.done"),
           sse({"output_index": 0, "item": done}, "response.output_item.done"), completed(done)]
    return ev


def text_events(deltas, final):
    """A message whose text deltas are `deltas` and that response.completed closes with the text `final`."""
    msg = {"type": "message", "id": "msg_1", "role": "assistant", "status": "in_progress", "content": []}
    done = dict(msg, status="completed", content=[{"type": "output_text", "text": final, "annotations": []}])
    ev = [CREATED, sse({"output_index": 0, "item": msg}, "response.output_item.added")]
    ev += [sse({"item_id": "msg_1", "output_index": 0, "content_index": 0, "delta": d}, "response.output_text.delta") for d in deltas]
    ev += [sse({"output_index": 0, "item": done}, "response.output_item.done"), completed(done)]
    return ev


TOOLS = [{"type": "function", "function": {"name": "get_weather", "parameters": {"type": "object"}}}]
REQ = {"model": "default", "stream": True, "max_tokens": 64, "tools": TOOLS,
       "messages": [{"role": "user", "content": "weather in Berlin?"}]}


def whole(ev):
    return {"config": cfg, "deployment": DEP, "request": REQ, "stream": ev, "state": ""}


contra = tool_events(['{"a":', '1}'], '{"a":2}')
agree = tool_events(['{"a":', '2}'], '{"a":2}')
call("contradicting tool-call arguments refused",
     "argument deltas {\"a\":1} that response.completed closes with {\"a\":2}: the malformed error",
     "reply_routed", whole(contra), ['+' + MALFORMED, '+"error"', '-"tool_calls"'])
call("agreeing tool-call arguments decode",
     "the same stream with deltas {\"a\":2}: the turn",
     "reply_routed", whole(agree), ['+"tool_calls"', '+get_weather', '-' + MALFORMED])
call("contradicting text refused",
     "text deltas \"Hello\" that response.completed closes as \"Goodbye\": the malformed error",
     "reply_routed", whole(text_events(["Hel", "lo"], "Goodbye")), ['+' + MALFORMED, '-Goodbye'])
call("agreeing text decodes",
     "the same stream closed as \"Hello\": the turn",
     "reply_routed", whole(text_events(["Hel", "lo"], "Hello")), ['+Hello', '-' + MALFORMED])


def b64(s):
    return json.dumps({"bytes": base64.b64encode(s.encode()).decode()})


first = json.dumps({"config": cfg, "deployment": DEP, "request": REQ, "state": "", "request_id": "rq-1", "time": 1796086800})
stream("session of the contradicting stream",
       "the deltas {\"a\": then 1} are forwarded, then the malformed error event at the closing step; phase interrupted",
       [first, b64("".join(contra)), json.dumps({"end": "clean"}), json.dumps({"report": True})],
       ['+' + MALFORMED, '+"phase":"interrupted"', '-"phase":"completed"'])
stream("session of the agreeing stream",
       "the agreeing stream through a session: the same pieces but the second delta",
       [first, b64("".join(agree)), json.dumps({"end": "clean"}), json.dumps({"report": True})],
       ['+2}', '+\\"finish_reason\\":\\"tool_calls\\"', '+"phase":"completed"', '-' + MALFORMED])

json.dump({"calls": calls, "streams": streams}, open("testdata/corpus_decode_contradiction.json", "w"), indent=1)
print("corpus_decode_contradiction.json: %d calls, %d streams" % (len(calls), len(streams)))
