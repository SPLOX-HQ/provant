"""Check both CLI paths against caller overrides and malformed administrative input."""
import json
from copy import deepcopy
from pathlib import Path
from subprocess import run
from sys import argv

app = Path(argv[1]).resolve()
policy = {"only": ["a", "b/fp8"], "order": ["a", "b/fp8"], "allow_fallbacks": True}
config = {
    "version": 1,
    "providers": {"p": {"module": "chat/reasoning_details/always", "url": "https://unit.invalid/v1", "key": "k"}},
    "models": {"m": {
        "capabilities": {"tools": True, "vision": True, "reasoning": True, "context": 500, "max_output": 100},
        "price": {"in": 1, "out": 1, "cache_read": 1, "cache_write": 1}, "efforts": {"high": "high"},
    }},
    "deployments": [{"model": "m", "provider": "p", "name": "x/y", "issuer": "i", "provider_policy": policy},
                    {"model": "m", "provider": "p", "name": "other", "issuer": "i"}],
    "routes": {"public": {"strategy": {"deployment": "p/x/y"}}},
    "health": {"allowed_fails": 3, "cooldown_seconds": 30}, "keys": {"k": {"routes": ["public"]}},
}

def check(cmd, value):
    return run([app, cmd], input=json.dumps(value), text=True, capture_output=True, timeout=10)


def reply(text, expected):
    path, data = text.strip().split("\n")
    assert path == "/chat/completions", text[:120]
    obj = json.loads(data)
    assert obj.get("provider") == expected, obj.get("provider")
    assert obj["messages"][0]["content"] == "test"
    return obj


for stream in (False, True):
    req = {"model": "public", "stream": stream, "messages": [{"role": "user", "content": "test"}],
           "provider": {"only": ["not-configured"], "allow_fallbacks": False}}
    ask = {"request": req, "deployment": "p/x/y"}
    expected = reply(check("chat_routed", {**ask, "config": config}).stdout, policy)
    assert expected["model"] == "x/y" and expected["stream"] == stream
    other = {**ask, "deployment": "p/other"}
    reply(check("chat_routed", {**other, "config": config}).stdout, None)
    lines = [{"cmd": "load", "input": {"config": config}}]
    for q in (ask, other):
        lines.append({"cmd": "chat_routed_h", "input": {"handle": 0, **q, "provider_policy": {"only": ["fake"]}}})
    result = run([app, "session"], input="".join(json.dumps(x) + "\n" for x in lines), text=True,
                 capture_output=True, check=True, timeout=10)
    replies = list(map(json.loads, result.stdout.splitlines()))
    assert reply(replies[1], policy) == expected
    reply(replies[2], None)

for invalid in [None, [], {}, {"only": ["a"]}, {**policy, "only": []}, {**policy, "order": []},
                {**policy, "order": ["outside"]}, {**policy, "only": ["a", "a"]},
                {**policy, "order": ["a", "a"]}, {**policy, "only": [""]}, {**policy, "allow_fallbacks": 1},
                {**policy, "extra": True}, {**policy, "order": None}]:
    c = deepcopy(config)
    c["deployments"][0]["provider_policy"] = invalid
    assert check("load", {"config": c}).returncode != 0, invalid
    assert check("chat_routed", {**ask, "config": c}).returncode != 0, invalid
c = deepcopy(config)
c["providers"]["p"]["module"] = "responses/openai"
assert check("load", {"config": c}).returncode != 0
print("endpoint_policy: per-deployment, stream, session, hostile overrides, 14 invalid profiles")
