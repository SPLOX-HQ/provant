#!/usr/bin/env python3
"""Writes corpus_session_contradiction.json: stream sessions that read back what they forwarded, each
with the answer core/app gives, the property that answer shows, and whether the stream contradicts
itself (corpus_session_contradiction_test.go asserts the answer byte for byte in exec and in lib, and
the property on it):

  - a stream session (`app stream`: stream_start, then stream_step lines; the path the gateway
    streams every request through) of an OpenAI Responses stream reads back, at its closing step,
    what it forwarded. When the forwarded deltas contradict the closing event, the session answers
    the malformed error event ("a stream whose events do not add up as they arrive") instead of the
    completed event's parts, with no fallback, and its report says `interrupted` (core/docs/LAWS.md,
    SessionReadsBack and SessionContradicts):
      stream 0: tool-call argument deltas {"a":1} that response.completed closes with {"a":2},
                the whole stream in one feed;
      stream 1: the same stream fed one event at a time (another cut, the same answer);
      stream 2: text deltas "Hello" that response.completed closes as "Goodbye";
  - the same session completes when the deltas agree with the close (SessionAgrees):
      stream 3: argument deltas {"a": 1} closed by {"a":1} (whitespace only: the arguments are
                compared as lenient JSON);
      stream 4: a reasoning summary shown as "think A" and closed as "think B" (reasoning is not
                compared), the text agreeing;
  - sessions of the other stream formats complete (no contradiction can be seen: they do not close
    by repeating their content): stream 5 an OpenAI chat stream with a tool call, stream 6 an
    Anthropic stream (text and a tool call), stream 7 a Gemini stream.

Each stream is fed as `app stream` lines and ends with {"end": "clean"} and {"report": true}.

  python3 testdata/gen_corpus_session_contradiction.py ../../core/app   (from internal/core)

Each case's "check" is the property the answer must show ("+text" it holds, "-text" it does not
hold); the generator refuses to write a case whose answer does not show it.
"""
import base64, json, subprocess, sys

APP = sys.argv[1] if len(sys.argv) > 1 else "../../core/app"
f = json.load(open("../gateway/testdata/features.json"))
cfg = json.loads(json.dumps(f["config"]).replace("MOCK_URL", "http://127.0.0.1:9"))
cfg["providers"]["mockgem"] = {"module": "gemini/ai_studio", "url": "http://127.0.0.1:9", "key": "mock"}
cfg["deployments"].append({"model": "small", "provider": "mockgem", "name": "gem-small", "issuer": "google"})
RESP, CHAT, ANTH, GEM = "mockresp/resp-small", "mockoai/gpt-small", "mockanth/claude-big", "mockgem/gem-small"
MALFORMED = "a stream whose events do not add up as they arrive"

streams = []


def answer(app, lines):
    p = subprocess.run([app, "stream"], input=("\n".join(lines) + "\n").encode(), capture_output=True)
    if p.returncode != 0:
        raise SystemExit("%s stream: exit %d: %s" % (app, p.returncode, p.stderr.decode()[:400]))
    return p.stdout.decode()


def holds(ans, check):
    for c in check:
        if c.startswith("+") and c[1:] not in ans:
            return False
        if c.startswith("-") and c[1:] in ans:
            return False
    return True


def stream(name, why, lines, check, contradicts):
    want = answer(APP, lines)
    if not holds(want, check):
        raise SystemExit("stream %s: %r does not hold in %s" % (name, check, want[-1500:]))
    streams.append({"name": name, "why": why, "lines": lines, "want": want, "check": list(check), "contradicts": contradicts})


def sse(data, event):
    return "event: %s\ndata: %s\n\n" % (event, json.dumps(dict(data, type=event), separators=(",", ":")))


def b64(s):
    return json.dumps({"bytes": base64.b64encode(s.encode()).decode()})


USAGE = {"input_tokens": 9, "output_tokens": 4, "total_tokens": 13}
CREATED = sse({"response": {"id": "resp_up", "object": "response", "status": "in_progress", "output": []}}, "response.created")


def completed(items):
    return sse({"response": {"id": "resp_up", "object": "response", "created_at": 1, "status": "completed",
                             "model": "resp-small", "output": items, "usage": USAGE}}, "response.completed")


def tool_events(deltas, final):
    """A function call whose argument deltas are `deltas` and that response.completed closes with `final`."""
    fc = {"type": "function_call", "id": "fc_1", "call_id": "call_1", "name": "get_weather", "arguments": "",
          "status": "in_progress"}
    done = dict(fc, arguments=final, status="completed")
    ev = [CREATED, sse({"output_index": 0, "item": fc}, "response.output_item.added")]
    ev += [sse({"item_id": "fc_1", "output_index": 0, "delta": d}, "response.function_call_arguments.delta") for d in deltas]
    ev += [sse({"item_id": "fc_1", "output_index": 0, "arguments": "".join(deltas)}, "response.function_call_arguments.done"),
           sse({"output_index": 0, "item": done}, "response.output_item.done"), completed([done])]
    return ev


def text_events(deltas, final, reasoning=None):
    """A message whose text deltas are `deltas` and that response.completed closes with the text
    `final`; with reasoning = (shown, closed), a reasoning item before it whose summary deltas show
    `shown` and whose closed item says `closed`."""
    ev, items, i = [CREATED], [], 0
    if reasoning:
        shown, closed = reasoning
        rs = {"type": "reasoning", "id": "rs_1", "summary": []}
        rdone = dict(rs, summary=[{"type": "summary_text", "text": closed}])
        ev += [sse({"output_index": 0, "item": rs}, "response.output_item.added"),
               sse({"item_id": "rs_1", "output_index": 0, "summary_index": 0, "delta": shown}, "response.reasoning_summary_text.delta"),
               sse({"output_index": 0, "item": rdone}, "response.output_item.done")]
        items.append(rdone)
        i = 1
    msg = {"type": "message", "id": "msg_1", "role": "assistant", "status": "in_progress", "content": []}
    done = dict(msg, status="completed", content=[{"type": "output_text", "text": final, "annotations": []}])
    ev += [sse({"output_index": i, "item": msg}, "response.output_item.added")]
    ev += [sse({"item_id": "msg_1", "output_index": i, "content_index": 0, "delta": d}, "response.output_text.delta") for d in deltas]
    items.append(done)
    ev += [sse({"output_index": i, "item": done}, "response.output_item.done"), completed(items)]
    return ev


TOOLS = [{"type": "function", "function": {"name": "get_weather", "parameters": {"type": "object"}}}]
REQ = {"model": "default", "stream": True, "max_tokens": 64, "tools": TOOLS,
       "messages": [{"role": "user", "content": "weather in Berlin?"}]}
END = [json.dumps({"end": "clean"}), json.dumps({"report": True})]


def first(dep):
    return json.dumps({"config": cfg, "deployment": dep, "request": REQ, "state": "", "request_id": "rq-1", "time": 1796086800})


def whole(dep, ev):
    return [first(dep), b64("".join(ev))] + END


def each(dep, ev):
    return [first(dep)] + [b64(e) for e in ev] + END


ERR = ['+' + MALFORMED, '+"phase":"interrupted"', '+data: [DONE]', '-"phase":"completed"', '-fallback']
contra = tool_events(['{"a":', '1}'], '{"a":2}')
stream("tool-call argument contradiction, one feed",
       "argument deltas {\"a\":1} that response.completed closes with {\"a\":2}: the deltas forwarded, then the malformed error event at the closing step, no fallback, phase interrupted",
       whole(RESP, contra),
       ERR + ['+\\\\\\"a\\\\\\":', '+1}', '-\\"finish_reason\\":\\"tool_calls\\"', '-\\"arguments\\":{\\"a\\":2}'], True)
stream("tool-call argument contradiction, one event per feed",
       "the same stream cut into one feed per event: the same pieces and the malformed error event at response.completed",
       each(RESP, contra),
       ERR + ['+\\\\\\"a\\\\\\":', '+1}', '-\\"finish_reason\\":\\"tool_calls\\"'], True)
stream("text contradiction",
       "text deltas \"Hel\", \"lo\" that response.completed closes as \"Goodbye\": the deltas forwarded, then the malformed error event of the read-back",
       each(RESP, text_events(["Hel", "lo"], "Goodbye")),
       ERR + ['+Hel', '-Goodbye'], True)
stream("argument deltas agree but for white space",
       "argument deltas {\"a\": 1} closed by {\"a\":1}: the arguments agree as JSON, so the session completes",
       each(RESP, tool_events(['{"a": ', '1}'], '{"a":1}')),
       ['+\\"finish_reason\\":\\"tool_calls\\"', '+"phase":"completed"', '+data: [DONE]', '-' + MALFORMED], False)
stream("reasoning differs, text agrees",
       "a reasoning summary shown as \"think A\" and closed as \"think B\", the text \"Hello\" agreeing: reasoning is not compared, so the session completes",
       each(RESP, text_events(["Hel", "lo"], "Hello", reasoning=("think A", "think B"))),
       ['+Hel', '+\\"finish_reason\\":\\"stop\\"', '+"phase":"completed"', '+data: [DONE]', '-' + MALFORMED], False)


def chat_chunk(delta, finish=None, usage=None):
    c = {"id": "chatcmpl-up", "object": "chat.completion.chunk", "created": 1, "model": "gpt-small",
         "choices": [{"index": 0, "delta": delta, "finish_reason": finish}]}
    if usage:
        c["usage"] = usage
    return "data: %s\n\n" % json.dumps(c, separators=(",", ":"))


chat = [chat_chunk({"role": "assistant", "content": None, "tool_calls": [{"index": 0, "id": "call_1", "type": "function",
                                                                          "function": {"name": "get_weather", "arguments": ""}}]}),
        chat_chunk({"tool_calls": [{"index": 0, "function": {"arguments": '{"a":'}}]}),
        chat_chunk({"tool_calls": [{"index": 0, "function": {"arguments": "1}"}}]}),
        chat_chunk({}, "tool_calls", {"prompt_tokens": 9, "completion_tokens": 4, "total_tokens": 13}), "data: [DONE]\n\n"]
stream("chat stream session",
       "an OpenAI chat stream with a tool call",
       each(CHAT, chat), ['+\\"finish_reason\\":\\"tool_calls\\"', '+"phase":"completed"', '-' + MALFORMED], False)


def anth(event, data):
    return "event: %s\ndata: %s\n\n" % (event, json.dumps(dict(data, type=event), separators=(",", ":")))


anthropic = [anth("message_start", {"message": {"id": "msg_up", "type": "message", "role": "assistant", "model": "claude-big",
                                                 "content": [], "stop_reason": None, "stop_sequence": None,
                                                 "usage": {"input_tokens": 9, "output_tokens": 1}}}),
             anth("content_block_start", {"index": 0, "content_block": {"type": "text", "text": ""}}),
             anth("content_block_delta", {"index": 0, "delta": {"type": "text_delta", "text": "Hel"}}),
             anth("content_block_delta", {"index": 0, "delta": {"type": "text_delta", "text": "lo"}}),
             anth("content_block_stop", {"index": 0}),
             anth("content_block_start", {"index": 1, "content_block": {"type": "tool_use", "id": "toolu_1", "name": "get_weather", "input": {}}}),
             anth("content_block_delta", {"index": 1, "delta": {"type": "input_json_delta", "partial_json": '{"a":1}'}}),
             anth("content_block_stop", {"index": 1}),
             anth("message_delta", {"delta": {"stop_reason": "tool_use", "stop_sequence": None}, "usage": {"output_tokens": 4}}),
             anth("message_stop", {})]
stream("Anthropic stream session",
       "an Anthropic stream with text and a tool call",
       each(ANTH, anthropic), ['+Hel', '+"phase":"completed"', '-' + MALFORMED], False)

gem = ["data: %s\n\n" % json.dumps(x, separators=(",", ":")) for x in [
    {"candidates": [{"content": {"role": "model", "parts": [{"text": "Hel"}]}, "index": 0}]},
    {"candidates": [{"content": {"role": "model", "parts": [{"text": "lo"}]}, "finishReason": "STOP", "index": 0}],
     "usageMetadata": {"promptTokenCount": 9, "candidatesTokenCount": 4, "totalTokenCount": 13}}]]
stream("Gemini stream session",
       "a Gemini stream",
       each(GEM, gem), ['+Hel', '+"phase":"completed"', '-' + MALFORMED], False)

json.dump({"streams": streams}, open("testdata/corpus_session_contradiction.json", "w"), indent=1)
print("corpus_session_contradiction.json: %d streams" % len(streams))
