"""Synthetic price_books wire tests. Run with python3 core/tests/price_books.py core/app."""
import json
from pathlib import Path
from random import Random
from subprocess import run
from sys import argv

app = Path(argv[1]).resolve() if len(argv) > 1 else Path(__file__).resolve().parents[1] / "app"
M = 1_000_000
MAX = 2**63 - 1


def book(rates, mode):
    return {"rates": rates, "round": mode}


def expected(usage, rates, mode):
    raw = [u * r for u, r in zip(usage, rates, strict=True)]
    if mode == "output_bucket":
        raw = raw[:3] + [sum(raw[3:])]
    if mode == "total":
        raw = [sum(raw)]
    return sum(-(-n // M) for n in raw)


def check(usage, books):
    data = {"usage": usage, "books": books}
    result = run([app, "price_books"], input=json.dumps(data), text=True, capture_output=True, check=True)
    out = json.loads(result.stdout)
    want = [expected(usage, b["rates"], b["round"]) for b in books]
    assert out == {"amounts": want}, (data, out, want)
    assert all(type(v) is int for v in out["amounts"]), out
    return data, out


ones = [1] * 5
pair = [book(ones, mode) for mode in ("bucket", "total")]
check(ones, [book(ones, "output_bucket")])
check([0] * 5, [])
check([0] * 5, pair)
data, out = check(ones, pair + pair[:1])
assert out["amounts"] == [5, 1, 5]
check([0, M - 1, M, M + 1, 2 * M], pair)
check([3, 5, 7, 11, 13], [book([M * (i == j) for j in range(5)], "total") for i in range(5)])
check([MAX] * 5, [book([MAX] * 5, mode) for mode in ("total", "bucket")])

rng = Random(31)
for scale in (10, M, MAX):
    for _ in range(4):
        usage = [rng.randrange(scale) for _ in range(5)]
        books = [book([rng.randrange(scale) for _ in range(5)], rng.choice(("total", "bucket", "output_bucket")))
                 for _ in range(32)]
        check(usage, books)

bad = [{}, {"usage": ones}, {"usage": ones, "books": {}},
       {"usage": ones, "books": [pair[0], book(ones, "nearest")]},
       {"usage": ones, "books": [{"rates": ones}]}]
for v in [ones[:-1], ones + [1], [-1, 0, 0, 0, 0], [1, 2, 3, 4, 0.1], [1, 2, 3, "4", 5]]:
    bad.extend([{"usage": v, "books": pair}, {"usage": ones, "books": [book(v, "total")]}])
for x in bad:
    result = run([app, "price_books"], input=json.dumps(x), text=True, capture_output=True)
    assert result.returncode == 2 and not result.stdout, (x, result)

lines = [json.dumps({"cmd": "price_books", "input": x}) for x in (bad[0], data)]
result = run([app, "session"], input="\n".join(lines) + "\n", text=True, capture_output=True, check=True)
error, reply = map(json.loads, result.stdout.splitlines())
assert "usage_error" in error and json.loads(reply) == out
