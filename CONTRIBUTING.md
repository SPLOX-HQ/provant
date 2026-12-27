# Contributing to Provant

Thank you for helping. This page covers how to build and test Provant, how to change its core, and
what CI checks.

## Decisions belong to the core

Provant has two parts ([The core](docs/REFERENCE.md#the-core)):

- **The core** (`core/`) is a Lean program with a machine-checked specification. It makes every
  decision that touches money or routing: admission, the choice of target, translation to and from
  each provider format, stream sessions, usage and cost, charges and conversions, windows, and which
  ledger rows to write.
- **The Go gateway** (`cmd/`, `internal/`) moves bytes: HTTP, authentication, storage, the admin API,
  webhooks and the billing export. It writes exactly the rows the core returns and never decides a
  route or an amount itself.

So a change to how a request is routed, or to what it costs, is a [change to the
core](#change-the-core), not a new branch in Go. Go code names no provider or model outside the
provider adapters; `scripts/check-provider-names.sh` checks that.

## Build

You need Go (the version in `go.mod`), a C toolchain (gcc and binutils) and
[elan](https://github.com/leanprover/elan), which installs the Lean version that
`core/lean-toolchain` pins.

```sh
make core        # core/app and core/lib/libprovantcore.a from core/ (scripts/build-core.sh)
go build ./...   # the gateway links the core library through cgo
make build       # dist/provant (static, the core inside) and dist/mockupstream
```

The first `make core` compiles the whole core and takes a while. Later builds reuse its output under
`core/.lake/`. To build in Docker instead, with none of these tools installed, run
`docker compose -f docker-compose.mock.yml up -d --build` (see the
[quickstart](README.md#quickstart)).

## Test

```sh
make test                                                         # go vet and go test ./... on SQLite
PROVANT_TEST_DB=postgres://user:pass@host:5432/db go test ./...   # the same on Postgres
./scripts/test-core.sh                                            # the core's command line tests
./scripts/static-checks.sh                                        # gofmt, vet, tidy; staticcheck and govulncheck (it names the versions to install)
./scripts/acceptance.sh                                           # everything, end to end (long; needs Docker, jq and the Python package openai)
```

These use mock upstreams: none of them calls a real provider. [Tests](docs/REFERENCE.md#tests) in the
reference describes the full run and how to share a machine with it.

For a short history regression run `python3 scripts/history_client.py` after `make build`. It drives
three synthetic turns through the SDK and gateway, then checks the next provider requests and the
ledger. Use `ACCEPT_HISTORY_CLIENT=/absolute/path/to/runner` to include a trusted downstream
runtime in `make accept` as well. The executable receives the repository root as its only argument.
Both tests run with the shared library and the standalone core. Keep fixture data synthetic.

Two scripts do call real providers, with your credentials and at your cost. Run them by hand:
`scripts/smoke-real.sh` (Vertex Gemini, Anthropic, OpenRouter) and `scripts/live-check.sh` (Bedrock
Converse, Azure OpenAI).

`openapi.yaml` is generated from `internal/gateway/adminapi.go`, and a test fails when it is out of
date. After a change to the admin API, generate it again ([OpenAPI](docs/REFERENCE.md#openapi)) and
commit both files.

## Change the core

1. Edit the sources in `core/`. The specification is in `Spec/`, the implementation in `Impl/`, the
   laws in `Critic/Claims.lean` and their proofs in `Critic/Holds.lean`
   ([core/README.md](core/README.md)). If you change what `core/Main.lean` reads or prints,
   `corelib/Glue.lean`, which repeats that part for the library, needs the same change:
   `scripts/check-glue-copy.sh` compares the two.
2. Run `make core`, then `./scripts/test-core.sh` and `make test`.
3. Run `make proofs`. It checks every proof, that the two main theorems and the history reader
   theorem depend only on Lean's three standard axioms, and that the docs name exactly the laws
   that are proved. It needs about 10 GB of memory and takes about 15 to 25 minutes.

CI does not check the proofs of a pull request, only once a week and on demand. Say in your pull
request that `make proofs` passed.

## What CI checks

On every push and pull request (`.github/workflows/ci.yml`):

- the core and the gateway build, and `scripts/test-core.sh` passes;
- `scripts/static-checks.sh` has no finding;
- `go test ./...` passes on SQLite and on Postgres;
- `scripts/check-glue-copy.sh` and `scripts/check-provider-names.sh` pass;
- the docs match the code: `scripts/check-docs.sh` (links, migrations, database tables),
  `scripts/check-env-table.sh` (environment variables), `scripts/check-laws.sh` and
  `scripts/check-docs-claims.sh` (only what is proved is called proved).

`.github/workflows/proofs.yml` runs `make proofs`.

## Pull requests

- Keep a pull request to one change, with tests for it. Run `make test` and
  `./scripts/static-checks.sh` before you open it.
- Update the docs your change affects (README.md, docs/), and `openapi.yaml` if you change the admin
  API.
- Report security issues privately, not in an issue or a pull request: see [SECURITY.md](SECURITY.md).

By contributing you agree that your contribution is licensed under the Apache License 2.0
([LICENSE](LICENSE)).
