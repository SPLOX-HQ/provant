# Implementation of the core

The specification ([SPEC.md](SPEC.md)) is a Lean function, `Spec.answer`, written to be read. The
program is another Lean function, `Impl.run`, written to be fast and to run in a small stack.
`Final.correct` (Final.lean) states that the program answers what the specification says:

- for every input, `Impl.run i = Spec.answer i`, except for nine commands (`Input.handle?`,
  Spec/Handle.lean) when they get a handle that `load` did not make;
- for these it states one thing only: `charge_h` never answers a record marked as estimated. The
  binary and the library never pass such a handle.

Final.lean also proves the equality for the views the readers and printers take of an answer
(`visible_eq`, `routeView_eq`, `billingView_eq`, `ledgerView_eq`, `reportView_eq`, `extraView_eq`,
`streamView_eq`), and that JSON text is read and printed as the specification says (`text_eq`).

`price_books` is a separate pure entry point. `PriceBooks.correct` characterizes the exact output
of `Impl.priceBooks` by `Spec.PriceBooks.Prices`. [Calculation.lean](../PriceBooks/Calculation.lean)
proves the ceiling rule and monotonicity. [Safety.lean](../PriceBooks/Safety.lean) uses that same
calculation in the [abstract settlement model](SPEC.md#sale-price-books). The coverage check
requires the original core modules under `Final.correct` and the price book modules under
`PriceBooks.correct`, in both the executable and the Lean exports of the library.

`settle` and `receipt` are others: `Settle.correct` checks `Impl.Settle.verdict` and
`Impl.Settle.receipt` against Spec/Settle.lean, and the coverage check requires its modules under that
theorem. So does `Limits.correct` for `retry_after_h`,
`fields` and `bounds`: it checks the functions of Impl/Limits against Spec/Limits.lean.

## Layers

| Files | What they hold |
|---|---|
| Impl/*.lean | the readable program, `Impl.run0` (Impl/Core.lean): one file per component, each with an equality theorem to its part of the specification |
| Impl/Prim/ | loops that replace recursive definitions of `Spec` |
| Impl/PrimI/ | loops that replace recursive definitions of `Impl` |
| Impl/Mirror/, Impl/MirrorI/ | copies of the definitions of `Spec` and `Impl` that lie between `run0` and a loop, with each callee replaced by its loop version |
| Impl.lean | `Impl.run`, which is `run0R`, the copy of `run0` |
| Impl/PriceBooks.lean | sale prices for `price_books`, checked by the separate gate in PriceBooks.lean |
| Impl/Settle.lean | the answers of `settle` and `receipt`, checked by the separate gate in Settle.lean |
| Impl/Limits/ | the answers of `retry_after_h`, `fields` and `bounds`, checked by the separate gate in Limits.lean |
| Main.lean | the binary `app`: reads commands, calls `Impl.run`, `Impl.priceBooks` or a function of Impl/Settle or Impl/Limits, prints answers. The glue is not covered by a theorem |
| [../../corelib/](../../corelib/) | the same readers and printers for the in-process library. Not covered by a theorem |

The naming rule is one letter: `fR` is the loop version or the copy of `f`, and `fR_eq : @fR = @f`
is its theorem. Some modules have two files of copies: Mirror/Gemini.lean holds those that the loops
of Prim/Gemini.lean call, Mirror/GeminiB.lean those that call the loops.

The proof is a chain. Each `fR_eq` rewrites with the equalities of the functions it calls, up to
`run0R_eq` (Impl/MirrorI/Core.lean), so `Impl.run = Impl.run0`. `Final.run_eq` then goes through the
commands one by one and replaces each component by its specification:

| Component | Theorems |
|---|---|
| Encode.lean, Seal.lean, Sha256.lean | `encode_eq`, `hashFrom_eq`, `ofChars_eq` |
| Decode.lean | `decode_eq`, `decodeStream_eq`, `mapError_eq`, `transportError_eq` |
| Client.lean, Routed.lean | `readClient_eq`, `whole_eq`, `errorReply_eq`, `streamPieces_eq`; `unroute_eq`, `routedWhole_eq`, `routedStream_eq` |
| Stream.lean, Lines.lean | `streamFeed_eq`, `streamClose_eq`, `respFeed_eq`, `respClose_eq`, `streamDecode_eq` |
| Router.lean, Explain.lean, Usage.lean | `route_eq`, `checkFast_eq`, `explain_eq`, `usage_eq` |
| Billing.lean, BillingCheck.lean, Answer.lean | `admit_eq`, `charge_eq`, `convert_eq`, `checkFastB_eq`, `chargeAnswer_eq`, `streamReport_eq` |
| Ledger.lean, Report.lean | `ledgerStep_eq`, `usageView_eq`, `report_eq`, `reportMerge_eq` |
| ResponsesApi.lean, Embeddings.lean | `readF_eq`, `replyF_eq`; `embeddingsRouted_eq`, `routeEmbeddings_eq`, `admitEmbeddings_eq`, `meterValue_eq` |
| Handle.lean | `load_eq` and one theorem per command through a handle (`routeH_eq`, `admitH_eq`, `chargeH_eq`, ...) |
| Text.lean, Json.lean, Num.lean | `readJson_eq`, `showJson_eq`, `compactB_eq`, `val_eq`, `numText_eq` |

## Handles

`load` checks a configuration and its billing section once and answers a `Spec.Handle`: the parsed
configuration, the same configuration with the shorthand forms of its routes replaced by the basic
ones, and the billing section. A command through a handle skips those checks. That is sound because
a handle that `load` made has passed them: `made_check`, `made_checkB` and `made_basis`
(Impl/Handle.lean).

The handle stays a Lean value. The binary (`app session`) and the library keep handles in a table
from number to value, and only the number leaves the process. A number that is not in the table
answers `{"unknown_handle": true}`.

## Reading and printing JSON

There are three readers. They differ in what they accept and in where they are used.

1. **The strict reader**, `Impl.readJson` (Impl/Text.lean), reads commands, request bodies and whole
   answers. It works on positions in the string, without a list of characters. Open arrays and
   objects are frames on the heap, so neither the number of items nor the nesting costs stack.
   `readJson_eq` states that it equals `Spec.readJson` on every text.
2. **The lenient reader**, `readJsonR` (Impl/Prim/Lenient.lean), reads the data of stream events and
   tool-call arguments. It also takes texts that JSON does not allow: raw control characters in a
   string, leading zeros in a number. It first tries the strict reader and only runs its own machine
   when that one refuses. This changes nothing but the speed: `readJson_strict` states that a text
   the strict reader accepts has the same value in the lenient one, and `readJsonR_eq` that the pair
   equals `Spec.Stream.Lenient.readJson` on every text. Arguments that begin with `[` cannot be an
   object and are refused without being read (`readObjR_eq`).
3. **The library's command reader** is C code in internal/core/lib.c. It hands numbers with an
   exponent beyond 18 or with many digits, and values nested deeper than 2,000 levels, to the strict
   reader. It is
   not covered by a theorem; tests compare it with the strict reader on the same texts. The library
   prints billing answers in C as well. The binary `app` uses only the proved reader and printer.

Numbers keep their written value. A literal with an exponent of 50 or more stays as text and is
refused where its value is needed. Digit strings are valued and printed by halves (Impl/Num.lean),
because one digit at a time is quadratic.

## Stack

A function that calls itself once per item can exhaust the stack of a thread on a large input. The
program therefore has no recursion whose depth grows with the size of a request, an answer, a
stream, a ledger or a table. Each of them is a tail call, a fold into an array, or a machine whose
frames are on the heap:

- JSON: reading, printing, lists of items and members, counting a key, comparing two values;
- requests and answers: messages, parts, tool results, tool definitions, call ids, digests of
  histories;
- streams: bytes of a feed, lines, events, frames, deltas shown;
- tables: rows of the health table, rows and currencies of a report, windows of a charge record.

These recursions remain, each with a bound:

- Strategies and conditions of a configuration recurse as deep as they are nested. Main.lean and
  corelib/Glue.lean read them with a limit of 1,000 levels and refuse deeper ones.
- Splitting digit strings and merge sorts recurse to the logarithm of their input.
- `Impl.Text` keeps the recursive reader for the case that its loop runs out of its step budget. It
  cannot: every step reads a character.

The absence of stack overflow is an argument from the shape of the code and from tests with a small
stack. It is not a theorem: the equalities above speak about values only.

## Costs

Also not theorems. In words, with n for the size of the input:

- Reading, printing and hashing a history take linear space and time. `Impl.tableGo` feeds
  each turn up to the last needed prefix once. Finalization uses a snapshot, shared across the
  parts of that turn. `tailAt` appends the same fixed-size instruction frame to each candidate's
  snapshot. `table_covers` proves the table has an entry for every seal from the target module
  and issuer. `hashAt_good` and `tailAt_good` prove both lookups agree with the independent
  specification. See `tests/prefix_digest.py` for the synthetic regression benchmark. A request of
  a million small parts can take more than ten times its own size in memory.
- Checking a configuration is linear in its size, with one exception: the search for a route that
  reaches itself follows every path of references (`cyclicL`, Impl/Prim/Config.lean). Routes that
  share referenced routes over many levels make it grow exponentially with the depth. It runs only
  when a configuration is checked.
- A command through a handle costs what the request and the route cost, not the configuration.
- A stream session holds one state. On the chat wire a text part is kept by its length only, so text
  does not add to it. Kept whole: reasoning, tool-call arguments, every part on the Responses wire,
  and every part of an OpenAI Responses provider, because their last events repeat them.
- The state is updated in place, provided nothing else refers to it. For this the binary takes the
  state out of its reference before each feed (Main.lean, `stream`). An event that cannot fail also
  lets go of the state before it (`safe` and `safe_ok`, Impl/Prim/StreamItem.lean). Without that,
  text or arguments kept whole would be copied at every delta.
- The bytes of a feed are read by index (`goB`, Impl/PrimI/Lines.lean), and an event's data by the
  strict reader first. Together they make the cost per event of a long stream.
- `charge` reads an answer once, where the specification reads it three times (`chargeCheckedR_eq`,
  Impl/Prim/Billing.lean).

## Changing something

1. **What the core answers.** Start in [SPEC.md](SPEC.md) and the file of `Spec/` it names. Change
   the definition, then the laws in Critic/Claims.lean that speak about it. `Critic.holds` shows
   which laws no longer hold.
2. **The readable program.** Change the component in Impl/ until its equality theorem holds again.
   If the component calls the specification's function directly, nothing is needed here.
3. **The copies.** If the changed definition has a copy in Impl/Mirror or Impl/MirrorI, change the
   copy in the same way. The build fails at its `fR_eq` until both agree. A new recursive definition
   that follows the input needs a loop in Impl/Prim or Impl/PrimI and a copy of every definition
   that calls it.
4. **A new command.** Add the constructor to `Input` and, if needed, to `Obs` (Spec/Types.lean), a
   case to `Spec.answer` (Spec.lean), to `run0` and `run0R`, and to `Final.run_eq`. Then add the
   reader and printer to Main.lean and corelib/Glue.lean; `scripts/check-glue-copy.sh` compares the
   two.
5. **Only the speed.** Change a loop in Impl/Prim or Impl/PrimI and prove its `fR_eq` again. No
   other file changes.

Then run `make proofs`, build with `make core`, and run the tests in [../tests/](../tests/).
