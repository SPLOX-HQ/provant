# Performance

Provant adds about 7.5 ms to a request and keeps the books exact under load.

- **7.5 ms** added at 300 requests per second (median).
- **1,000 requests per second** through one process and one Postgres, without an error.
- **1,000 streams at once**, with 3.9 ms added to the first byte.
- **465,932 charged answers, 465,932 ledger rows** in a two-hour soak.

The provider is a mock with a fixed delay, so every figure is the gateway's own cost.
[Run the test](#run-the-test) on your hardware before you plan capacity.

## Results

One gateway and one Postgres with the shipped defaults, on a [6-core server](#test-setup).

**Requests without streaming**, 20 seconds at each rate, over 1,000 users:

| Requests per second | Errors | Added latency p50 | p95 | p99 | Gateway CPU |
|---:|---:|---:|---:|---:|---:|
| 100 | 0 | 7.6 ms | 9.9 ms | 12.8 ms | 0.31 cores |
| 300 | 0 | 7.5 ms | 16.1 ms | 41.4 ms | 0.75 cores |
| 600 | 0 | 9.0 ms | 19.2 ms | 43.3 ms | 1.30 cores |
| 1,000 | 0 | 11.3 ms | 32.2 ms | 82.6 ms | 2.07 cores |

*Added latency* is the measured time minus the mock's 800 ms. It includes the check of the key, the
limits and the balance, and the ledger write, which is committed before the answer goes out.

**Concurrent streams**, 1,000 open at once for one minute, each 200 events over 5 seconds:

| Completed | Errors | Added time to first byte p50 / p99 | Added time to the end p50 / p99 | Peak memory (RSS) |
|---:|---:|---:|---:|---:|
| 11,693 | 0 | 3.9 / 10.1 ms | 132 / 188 ms | 249 MiB |

**Soak**: two hours of 100 requests per second plus 150 stream slots, over 2,000 users
who run into their limits, with a config reload every minute:

| Check | Result |
|---|---|
| Requests | 1,224,000: 465,932 answered, 758,068 refused with 402 by the limits |
| Transport errors, cut streams, 5xx answers | 0 |
| Config reloads | 120, none failed |
| Added latency, requests without streaming | p50 10.6 ms, p99 28.9 ms |
| Ledger | one row for each charged answer, no duplicates |
| Counters | 2,262 compared with the spend report, exactly equal |
| Limit webhooks | 2,804 delivered, no duplicates, every signature valid |

### With an external wallet

With [`postpaid` settlement](SETTLEMENT.md), a billing service allows every call
before it is sent and debits it after the answer, over HTTP, in a Postgres database of its own on the same
server. 400 payers; requests of 4 to 60 kB, a third of them on `/v1/responses`; 80% are streams, and the
client leaves 5% of those. About a quarter of the calls are refused with 402, because the payer has nothing
left. The gateway has 3 cores (`GOMAXPROCS=3`).

| Calls per second | Calls | Debited | Added to the first event p50 / p99 | Added to the end of a stream p50 / p99 | Gateway CPU | Memory (RSS) |
|---:|---:|---:|---:|---:|---:|---:|
| 40, for ten minutes | 24,000 | 16,291 | 17 / 31 ms | 25 / 43 ms | 0.62 cores | 92 MiB |
| 60 | 3,600 | 2,540 | 16 / 30 ms | 25 / 42 ms | 0.81 cores | 89 MiB |
| 120 | 7,200 | 5,049 | 17 / 33 ms | 26 / 49 ms | 1.38 cores | 118 MiB |
| 200 | 12,000 | 8,306 | 19 / 98 ms | 31 / 152 ms | 2.19 cores | 157 MiB |
| 300 | 12,000 | 8,366 | 27 / 397 ms | 402 / 986 ms | 2.93 cores | 251 MiB |
| 15, requests of up to 600 kB | 900 | 654 | 53 / 119 ms | 79 / 164 ms | 0.78 cores | 118 MiB |

Three cores carry **200 calls per second**. At 300 they are full, and streams wait for one. A provider that
keeps its connection open after the last event does not slow the client down.

Each complete answer is debited once, with the sum its token counts and the price book give.

### When something fails

Load tests with injected failures confirm this behaviour:

| Failure | What happens to the calls |
|---|---|
| The gateway is asked to stop | Calls in flight finish and are debited. A stream still open when the drain time ends is cut and goes to review without a debit |
| The gateway is killed | Calls in flight end without a debit and go to review after 26 hours |
| The billing service is down | Finished calls wait and are debited once when it is back. New calls get 503 |
| Postgres does not answer | New calls get 503. A stream whose charge cannot be committed ends with `charge_failed`, without a debit |
| The processor is overloaded | Answers slow down and some calls get 503. Every charged answer still has one ledger row, and waiting webhooks go out once the load falls |

### Memory

Memory settles after about 15 minutes. In the two-hour soak the process ended at 146 MiB (RSS). Under a
steady load, alert on RSS that keeps rising for more than an hour.

## Sizing

- **Rate.** Plan for up to 600 requests per second for each Postgres until you have measured your own.
  At 1,000 there was no error either, but the p99 added latency doubled. Higher rates were not
  measured.
- **Postgres is the first bound.** Every charge is a committed transaction. Give Postgres fast disks and
  CPU of its own before you add gateway replicas: replicas share the database, so they do not raise this
  bound.
- **CPU.** Count about 2 gateway cores for each 1,000 requests per second. Streams cost more: every
  event of a stream goes through the core. Scale on CPU and on p99 added latency.
- **Memory.** The streams here carry a few kilobytes each. A stream with a large answer or a large tool
  call costs far more. Size from the table in
  [OPERATIONS.md](OPERATIONS.md#memory-sizing), not from the 249 MiB above.
- **Spend reports.** A report by user over 93,435 ledger rows took 1.5 seconds. Keep the default
  `PROVANT_REPORT_CHUNK`: larger chunks take more memory and are not faster.

## Scope of the test

- **Long conversations.** In the first three tests each request is one short message. Large prompts, many
  tools and images cost more CPU and memory in the gateway; [the last row above](#with-an-external-wallet)
  shows how much more large prompts cost.
- **Several replicas, or SQLite.** The test runs one gateway on Postgres.
- **Real providers.** Their latency, rate limits and failures are not part of it.
- **A run longer than two hours.**

## Run the test

`make loadtest` runs everything and takes about 35 minutes. It needs Docker, the built core
(`make core`) and a machine with nothing else on it.

```bash
make loadtest
```

The results above were made with these settings:

```bash
SCENARIO=ramp RAMP_RUNS=1 RAMP=100,300,600,1000 STEP=20s ./scripts/loadtest.sh
SCENARIO=streams STREAMS=1000 ./scripts/loadtest.sh
SCENARIO=soak SOAK=2h LOAD_TIME_LIMIT=150m ./scripts/loadtest.sh
```

| Variable | Default | Meaning |
|---|---|---|
| `SCENARIO` | `all` | `ramp`, `streams`, `soak` or `all` |
| `RAMP`, `STEP`, `RAMP_RUNS` | 50 to 1500, `30s`, 3 | the rates, the time at each, and how often the ramp runs |
| `STREAMS`, `STREAMS_HOLD` | 2000, `60s` | concurrent streams, and how long they are held |
| `SOAK`, `SOAK_RPS`, `SOAK_STREAMS` | `15m`, 100, 150 | length, requests per second and stream slots of the soak |
| `DB_CONNS`, `GW_PROCS` | the gateway's own | `PROVANT_DB_MAX_CONNS` and `GOMAXPROCS` of the gateway |
| `LOAD_MEMORY_MAX`, `LOAD_TIME_LIMIT` | `8G`, `45m` | memory limit of the whole test, and the time after which it is stopped |
| `LOAD_PORT_BASE`, `LOAD_NAME_PREFIX` | ports 8097 to 8103, `provant-` | other ports and another container name, to run beside another copy |

Results are in `tmp/load/`: `results.md`, `results.json`, the gateway's log and its CPU profiles. The
soak ends with a list of checks. **`rss_flat` is a wide one**: it passes while memory grows by less than
10% plus 32 MiB, so read the RSS figures themselves.

## Test setup

| Item | Value |
|---|---|
| CPU | AMD Ryzen 5 3600: 6 cores, 12 threads |
| Memory | 62 GiB |
| System | Ubuntu 24.04.5 LTS, Go 1.26.12 |
| Database | Postgres 16 in Docker, `synchronous_commit=on`, 256 MB of shared buffers |
| Limits | the script's defaults: 6 cores and 8 GiB for the gateway, the mock and the load tool together |
| Provider | a mock: 800 ms for an answer; for a stream, the first event after 300 ms |

The gateway runs with its shipped defaults: the core linked into the process, 20 database connections,
16 ledger writers with no batch wait, and a one-second health cache. Two settings differ: the log level
is `warn` (the default `info` also writes a line for each request), and the profiling endpoint is on.
