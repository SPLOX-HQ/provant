# The proved core

You do not have to take Provant's billing on trust: you can check it. The core decides everything that has a
right answer: which deployment a request goes to, what the provider is sent, what the client gets back, what
an answer costs, and whether a limit allows it. It is written in [Lean 4](https://lean-lang.org), where a
program and the proofs about it are checked by the same compiler.

Its functions take commands and return answers. They do no input or output of their own: the Go host
in [../internal/](../internal/) sends the requests, stores the data and passes in the time and the
random numbers.

## Build and check

Run these from the root of the repository. [CONTRIBUTING.md](../CONTRIBUTING.md) lists what has to
be installed.

```sh
make core      # core/app, a command line program, and core/lib/libprovantcore.a, a C library
make proofs    # checks every proof, the axioms they rest on, and the table of laws
```

`make core` builds the program only; the theorems below are checked by `make proofs`, which
needs several gigabytes of memory and a long time. The version of Lean is in
[lean-toolchain](lean-toolchain).

The tests in [tests/](tests/) run commands through the program, without a network:

```sh
python3 core/tests/turns.py core/app
python3 core/tests/price_books.py core/app
go test -count=1 ./core/tests
```

## What is where

| Path | What it holds |
|---|---|
| Spec.lean, [Spec/](Spec/) | the specification: for every command, the answer it must get |
| [Critic/](Critic/) | the laws, stated separately from the specification (Claims.lean), and their proofs (Holds.lean); further theorems on stored conversations, instructions and caching |
| Impl.lean, [Impl/](Impl/) | the program that runs, with the proof of each part |
| Final.lean | correctness of `Impl.run`: `Final.correct` |
| PriceBooks.lean | a separate gate for `price_books` and the abstract settlement model |
| Settle.lean | a separate gate for `settle`, the verdict on a call settled outside the gateway, and `receipt`, what its wallet confirms |
| Limits.lean, [Limits/](Limits/) | a separate gate for `retry_after_h`, `fields` and `bounds` |
| Forma.lean, [Forma/](Forma/) | what it means to be correct and to satisfy a list of laws |
| Main.lean | the command line program: reads JSON commands, prints JSON answers |
| [../corelib/](../corelib/) | the same for the C library, and its entry points |
| Bench.lean | a program that measures the time per command |
| [tests/](tests/) | synthetic command and wire tests |
| [scripts/](scripts/) | checks the statements and coverage of the correctness theorems in the binary and the library |
| [docs/](docs/) | the documents below |

## What is proved, and what is not

`Critic.holds` proves that the specification satisfies the 145 laws in [docs/LAWS.md](docs/LAWS.md).
`Final.correct` proves that `Impl.run` answers what its specification says.

The separate `price_books` entry point has its own gate in [PriceBooks.lean](PriceBooks.lean).
It checks exact amounts, rounding and the effects of abstract operations on one reservation.
`settle` and `receipt` have their gate in [Settle.lean](Settle.lean): when a call is debited, reviewed
or cancelled, and what of it a wallet has confirmed.
[Limits.lean](Limits.lean) is the gate of `retry_after_h`, `fields` and `bounds`: the wait a client is
told, the values a request may supply and the most a reserved call is held for.
See [Sale price books](docs/SPEC.md#sale-price-books) for the assumptions. These results do not
extend the 145 laws or verify the wallet or storage. `make proofs` checks all the gate results
against Lean's three standard axioms.

Not proved are, in short:

- speed, and the use of memory and stack;
- the code around the function: reading commands and printing answers, the C interface, the Go host;
- the Lean compiler and its runtime;
- that providers behave as they document, and that no two histories share a SHA-256 hash;
- whatever no law states. 33 of the 145 laws check fixed cases only.

The [full list](docs/LAWS.md#what-is-not-proved) gives the details.

## Documents

- [docs/SPEC.md](docs/SPEC.md): what the core answers, by subject. Start here.
- [docs/DESIGN.md](docs/DESIGN.md): why, and the provider documentation behind the rules.
- [docs/LAWS.md](docs/LAWS.md): every proved law, and how far it reaches.
- [docs/IMPLEMENTATION.md](docs/IMPLEMENTATION.md): how the program is built, and how to change it.
