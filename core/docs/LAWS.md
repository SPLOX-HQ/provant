# Laws

These are the promises behind Provant's billing, routing and translation, 145 in all. Each is stated in plain
words, with its scope and the theorem that proves it, so you can check any of them yourself with `make proofs`.

Critic/Claims.lean states 145 properties of the core's answers, separately from the definitions of
the specification. `Critic.holds` (Critic/Holds.lean) proves all of them for `Spec.spec`, and
`Final.correct` (Final.lean) proves that `Impl.run` gives the answers of the specification.
[SPEC.md](SPEC.md) describes the subjects the laws speak about. The separate `price_books`
command and abstract settlement model have a different gate, `PriceBooks.correct` in
[PriceBooks.lean](../PriceBooks.lean), `settle` and `receipt` have `Settle.correct` in
[Settle.lean](../Settle.lean), and `retry_after_h`, `fields` and `bounds` have `Limits.correct` in
[Limits.lean](../Limits.lean); they do not add rows to this table. See
[Sale price books](SPEC.md#sale-price-books) for their scope.

**Scope.** A law can be proved and still say little, if it speaks about few inputs. The column
"Scope" says how far each one reaches:

- **all inputs** (43 laws): every input the sentence speaks about;
- **a restriction** (69 laws): every input within the restriction that is named, such as "handles
  made by `load`";
- **fixed cases** (33 laws): only the inputs that are written out in Critic/Claims.lean. The proof
  of such a law is a check of these cases.

The example configuration, the target profiles (at least one for each protocol) and all lists are
written out in Critic/Claims.lean.

**Names.** The table uses the Lean names of commands. `decodeStream` reads a whole stream at once; a
session reads it piece by piece, as a client gets it. `charge` needs the token counts a provider
reported, while `chargeAnswer` also estimates missing ones; the JSON command `charge` uses the
latter when it is given the client's request. A name ending in `H` is the form of a command that
works through a handle. The last column names the theorems within the namespace `Critic`.

## What is not proved

The theorems are about a function in Lean, from a command to an answer. They do not cover:

**The code around that function**

- **Speed, memory and stack.** [IMPLEMENTATION.md](IMPLEMENTATION.md) gives the reasons why large
  inputs are handled safely, and tests check it. No theorem says so.
- **Reading commands and printing answers as JSON.** Main.lean does it for the binary and
  corelib/Glue.lean for the library. The library also reads commands and prints billing answers with
  C code (internal/core/lib.c). Tests compare that code with the proved JSON reader and printer.
- **The C interface and the Go host**: corelib/Export.lean, internal/core, and all code that sends,
  stores, repeats or waits.
- **Lean itself**: the kernel that checks the proofs, the compiler, the runtime, and the C compiler
  behind them.

**Assumptions about the world**

- **Providers.** The core follows their documentation. Whether a provider accepts a request, or a
  block it issued earlier, is not proved.
- **SHA-256.** Two histories with the same hash count as the same history. That nobody finds two
  such histories is assumed.
- **Checksums of Bedrock streams.** Neither the core nor the host compares the CRC values in the
  binary frames with the data. The core relies on the connection for that.

**What the laws leave open**

- **Fixed cases.** 33 of the 145 laws check fixed cases only. Among them are the laws on how each
  parameter is written for each provider (55 to 63), on the usage a client sees (65), on instructions
  inside a conversation and automatic caching (140, 141), and on keeping a chat on its deployment (142).
- **What counts as usage.** The laws state how an amount follows from what was metered (145), and which
  token counts are charged (42, 43 and 83). For images and server-side tool calls no law states how they
  are counted from an answer. An estimated count is an estimate: its price is exact, the count is not.
- **Weighted routes.** Laws 85 and 86 count over all 2³² random numbers: each of n options gets its
  share up to n numbers. They say nothing about real traffic, which depends on the numbers the host
  draws and on conversations that keep their deployment.
- **Spending above a limit.** No law bounds it. [Billing](SPEC.md#billing) says how it can happen.
- **Streams.** Law 130 compares a session with the whole stream for one request, and not for Bedrock
  Converse. For a client of the Responses API the laws state the order of the first and last event
  (16), not that the deltas add up to the text in the last event.

## The laws

| # | Law | What it says | Scope | Theorem |
|---:|---|---|---|---|
| 1 | `CommandsDeterministic` | A command never has two different answers. | the commands for embeddings and the Responses API, `streamStartAs`, `dialectOf`, `meterValue`, and their handle forms | `P2.commandsDeterministic` |
| 2 | `CommandsTotal` | A command always has an answer. | the same commands as law 1 | `P2.commandsTotal` |
| 3 | `EmbeddingsRoutedPreserves` | An embeddings request goes to `/embeddings` with the deployment's model name. `input`, `dimensions` and `encoding_format` are as the client sent them. | deployments of OpenAI-compatible providers | `P7.embeddingsRoutedPreserves` |
| 4 | `EmbeddingsNeedCapability` | A provider request for embeddings is written only for a deployment whose model has the capability `embeddings`. | all inputs | `P7.embeddingsNeedCapability` |
| 5 | `EmbeddingsRefused` | For a deployment whose model lacks `embeddings`, the answer is an error with status 400, or the error of an invalid configuration. | all inputs | `P7.embeddingsRefused` |
| 6 | `EmbeddingsAccepted` | A plain embeddings request to a model with `embeddings` is translated, unless the configuration is invalid. | requests with `model` and one string as `input`; OpenAI-compatible providers | `P7.embeddingsAccepted` |
| 7 | `UnknownDeployment` | A deployment id the configuration does not have is answered as unknown, with the id, unless the configuration is invalid. | `dialectOf`: all inputs; `embeddingsRouted`: requests with `model` and one string as `input` | `P7.unknownDeployment` |
| 8 | `EmbeddingsTargetAllowed` | Neither the router nor admission sends an embeddings request to a deployment whose model lacks `embeddings`. | all inputs | `P6.embeddingsTargetAllowed` |
| 9 | `EmbeddingsChargeInputOnly` | The charge of an embeddings answer meters its input tokens and nothing else. For a model without price tiers the cost is the input price times the tokens, divided by a million, exactly. | OpenAI embeddings answers whose total equals the prompt count; the cost only for models without price tiers | `P7.embeddingsChargeInputOnly` |
| 10 | `HandleForms` | Through a handle, the embeddings commands and `dialectOf` answer what they answer with the loaded configuration. Without a billing section, `admitEmbeddingsH` answers `noBilling`. | handles made by `load` | `P7.handleForms` |
| 11 | `DialectOfModule` | `dialectOf` answers the protocol of the deployment's provider, unless the configuration is invalid. | all inputs | `P7.dialectOfModule'` |
| 12 | `ResponsesReadSound` | A Responses request becomes a chat request: `input` is the user message, `instructions` the system message before it, `max_output_tokens` becomes `max_tokens`, `model` stays. Nothing is added. | every text and number in three shapes of request: `model` with `input`, then with `instructions`, then with `max_output_tokens` | `P3.readSound` |
| 13 | `ResponsesReadRefuses` | `previous_response_id` is refused with status 400 and named in `param`. A `web_search` tool and a request that is not a JSON object are refused with status 400. | requests with `model`, a text as `input` and one of these members; every request that is not an object | `P3.readRefuses` |
| 14 | `ResponsesReplyText` | The Responses answer has status 200 and the chat answer's id, creation time, text and token counts. | chat answers with one choice that is text | `P3.replyText` |
| 15 | `ResponsesReplyError` | An answer with status 400 or above is passed on unchanged. | all inputs | `P2.responsesReplyError` |
| 16 | `ResponsesStreamOrder` | The first event of a Responses stream is `response.created`. It is never repeated, and nothing follows `response.completed`. | streams in which no step falls back | `P8.responsesStreamOrder` |
| 17 | `StreamWire` | Starting a stream for a chat client is the same as the plain start. The state remembers which protocol the client speaks. | all inputs | `P2.streamWire` |
| 18 | `MeterValueExact` | The whole number plus the new remainder equals the converted amount plus the old remainder, exactly. The new remainder is below 1 and in lowest terms. | units with a value in dollars; denominators above 0 | `P4.meterValueExact` |
| 19 | `MeterValueErrors` | An amount or a remainder with denominator 0 is refused by name, the amount first. Tokens, requests and credits of value 0 are answered as not convertible. | denominator 0: only units with a value in dollars | `P4.meterValueErrors` |
| 20 | `MeterValueNoDrift` | Over any sequence of amounts that starts with remainder 0, the whole numbers add up to the exact total, rounded down. | units with a value in dollars; denominators above 0 | `P4.meterValueNoDrift` |
| 21 | `Determined` | A command never has two different answers. | every command except the thirteen of `takesHandle` | `Q1.determined` |
| 22 | `ConvertZeroDenominator` | An amount with denominator 0 is refused by name, by `convert` and by `meterValue`. | `convert`: all inputs; `meterValue`: units with a value in dollars | `Q1.convertZeroDenominator` |
| 23 | `ConvertExact` | `convert` is exact and answers in lowest terms. Dollars stay as they are; an amount in credits is the dollars divided by the value of a credit. | units with a value in dollars; denominators above 0 | `Q1.convertExact` |
| 24 | `ConvertNoValue` | Tokens, requests and credits of value 0 have no value in dollars: `convert` answers not convertible. | denominators above 0 | `Q1.convertNoValue` |
| 25 | `UsageInvalidChat` | A prompt count that is not a whole number below 2⁵³ is refused by `usage` and `charge` with the path `usage.prompt_tokens`, unless the configuration, the billing section or the user is refused first. A wrong completion count is refused by `usage` with its path. | OpenAI chat answers; names without `/`; the completion count only on the example configuration | `Q2.usageInvalidChat` |
| 26 | `UsageBoundedChat` | A token count that is reported or charged is the value in the provider's answer, below 2⁵³; null counts as 0. `usage` accepts any two valid counts, with the exact cost in lowest terms. | OpenAI chat answers with only the two counts, on the example configuration | `Q2.usageBoundedChat` |
| 27 | `UsageInvalidAnthropic` | A wrong input count is refused with the path `usage.input_tokens`, a wrong cache-read count with `usage.cache_read_input_tokens`, whatever the cache-write and output counts are. | Anthropic answers on the example configuration | `Q2.usageInvalidAnthropic` |
| 28 | `ChargeExact` | The charge record holds the counts of the answer and its cost; `12.0` is read as 12. | fixed cases: two OpenAI chat answers on the example configuration | `Q3.chargeExact` |
| 29 | `UsageEveryModule` | If an answer with the counts 10 and 5 is read, the same answer with a wrong input or output count is refused by `usage` and `charge`, and one with a valid input count is read and charged as its value. | fixed cases: one answer for each of nine deployments, 17 wrong and 6 valid counts | `Q3.usageEveryModule` |
| 30 | `UsageStreams` | If a stream with the input count 10 is read, the same stream with a wrongly written count is refused by `usage`, and one with a valid count is read as its value. | fixed cases: one OpenAI and one Anthropic stream, 15 wrong and 8 valid spellings | `Q3.usageStreams` |
| 31 | `InvalidBeforeInconsistent` | An invalid count is reported before an inconsistent one: if more cached than prompt tokens make an answer inconsistent, the same answer with a wrong completion count is refused as invalid, with the path of that count. | fixed cases: one OpenAI chat answer | `Q3.invalidBeforeInconsistent` |
| 32 | `UsageHandleForms` | The example configuration and billing section load. Through their handle, `usageH` and `chargeH` refuse an invalid prompt count with the path `usage.prompt_tokens`. | the example configuration and billing section, every invalid prompt count | `Q2.usageHandleForms` |
| 33 | `NumLitRead` | A number in tool-call arguments whose written exponent is 50 or more is kept as its text, and any other is read as a number: `1e3` is 1000, and `1e49` is still a number. | fixed cases: 17 number literals in one tool call, whole and streamed, from OpenAI and Anthropic | `Q3.numLitRead` |
| 34 | `NumLitCarried` | A number kept as text is carried on unchanged: in the arguments and tool schemas of a chat request, in the answer and the stream a client gets, and through the Responses translation. It does not change the usage read from a stream. | fixed cases: four number literals in one tool call and one tool schema, OpenAI and Anthropic | `Q3.numLitCarried` |
| 35 | `NumLitNoValue` | Such a number as `max_tokens`, `temperature` or `top_p` is refused with status 400 and the member's name. | fixed cases: four number literals, one OpenAI and one Anthropic target | `Q3.numLitNoValue` |
| 36 | `LargeAccepted` | Tool-call arguments nested 100 deep, an array of 100 elements, an object of 30 members and a conversation of 201 messages are translated as a small request is. | fixed cases: these requests on one OpenAI and one Anthropic target | `Q3.largeAccepted` |
| 37 | `AccountingCases` | The answers listed in `accountingAllowed` are allowed, those in `accountingForbidden` are not. | fixed cases: the listed pairs | `Accounting.accountingCases` |
| 38 | `AccountingDeterministic` | A command never has two different answers. | `streamReport`, `chargeAnswer` and `chargeAnswerH` | `Accounting.accountingDeterministic` |
| 39 | `AccountingTotal` | A command always has an answer. | `streamReport`, `chargeAnswer` and `chargeAnswerH` | `Accounting.accountingTotal` |
| 40 | `AccountingKinds` | `streamReport` answers a report. `chargeAnswer` answers a charge, a charge error, or the error of an invalid configuration or billing section. | all inputs | `Accounting.accountingKinds` |
| 41 | `StreamReportsRead` | A stream report states the usage read so far, the bytes of content shown and the phase, before the first byte, between feeds and after the end. | fixed cases: eleven sessions, OpenAI and Anthropic | `Accounting.streamReportsRead` |
| 42 | `ReportedWins` | A side of the usage that a stream report holds is charged with exactly its counts and is not marked as estimated. A side it lacks is marked as estimated. | charges from a stream report, on deployments of a text model | `Accounting.reportedWins` |
| 43 | `EstimateFormula` | A missing input count is charged as the bytes of the messages' text divided by the model's bytes per token (4 if not set), rounded up. A missing output count is charged as the bytes shown to the client, divided the same way, but at most the request's output limit. The cache and reasoning counts of an estimated side are 0. | charges from a stream report of a plain chat request, on deployments of a text model | `Accounting.estimateFormula` |
| 44 | `EstimateBounded` | An estimated output, reasoning included, is at most the request's output limit. | requests without a repeated member whose output limits are whole numbers of at least 1 | `Accounting.estimateBounded` |
| 45 | `EstimateMonotone` | Of two stream reports that differ only in the bytes shown, the one with more bytes never gives fewer output tokens, a lower cost or a lower charge. | all inputs | `Accounting.estimateMonotone` |
| 46 | `SamePriceFormula` | Apart from the mark, an estimated record is the record `charge` gives for an answer that reports the same counts: the same cost, charge and windows. | OpenAI-compatible deployments of a text model; records with an estimated side, counts below 2⁵³, and no cache, reasoning, image, audio or tool counts | `Accounting.samePriceFormula` |
| 47 | `CompleteUnchanged` | An answer that `charge` charges gets the same record from `chargeAnswer`, whatever the client's request was. | every whole answer that `charge` charges; for streams, four fixed examples | `Accounting.completeUnchanged` |
| 48 | `ChargeNotEstimated` | No record of `charge` or `chargeH` is marked as estimated. | all inputs | `Accounting.chargeNotEstimated` |
| 49 | `ChecksAsCharge` | `chargeAnswer` refuses an invalid configuration, billing section, user, key or deployment exactly when `charge` does, with the same answer. | all inputs | `Accounting.checksAsCharge` |
| 50 | `NoAnswerNotCharged` | A stream that failed before anything was shown is answered as `charge` answers an HTTP error. An HTTP error and a broken connection are answered as `charge` answers them. | all inputs | `Accounting.noAnswerNotCharged` |
| 51 | `IncompleteCharged` | If the checks of `charge` pass, every stream that did not fail is charged: after a disconnect, after a cut, and when it is complete, with or without usage. | plain chat requests to a text model, reports without images or tool calls | `Accounting.incompleteCharged` |
| 52 | `WholeEstimated` | An answer whose usage `charge` refuses as missing, invalid or inconsistent is charged with both sides estimated. | plain chat requests to OpenAI-compatible deployments of a text model; one fixed answer with any `usage` or none | `Accounting.wholeEstimated` |
| 53 | `AnswerHandleForms` | Through a handle, `chargeAnswerH` answers what `chargeAnswer` answers with the loaded configuration. Without a billing section it answers `noBilling`. | handles made by `load` | `Accounting.answerHandleForms` |
| 54 | `BytesPerTokenChecked` | A `bytes_per_token` of 0 is refused with its path by `load`, `charge` and `chargeAnswer`, a denominator of 0 by `load`. `load` accepts any positive amount. | the example configuration, with every `bytes_per_token` but 0/0 | `Accounting.bytesPerTokenChecked` |
| 55 | `ParamsNeverDropped` | A member that asks for something is written into the provider's request or refused with status 400 and its name. The same holds for the members of a Responses request. | fixed cases: 13 chat members with one value each on 15 target profiles, `user` not among them; 12 members of a Responses request | `Accounting.paramsNeverDropped` |
| 56 | `ParamsPassedThrough` | A chat target gets the standard members as the client sent them. | fixed cases: one OpenAI profile, 13 members with one value each | `Accounting.paramsPassedThrough` |
| 57 | `ParamsTranslated` | Each target gets the parameters under its own names: Anthropic `stop` as `stop_sequences` and, on its own API, the end user as `metadata.user_id`; Gemini the members of `generationConfig`; Responses a JSON `response_format` as `text.format`; Mistral `seed` as `random_seed`. | fixed cases: one value for each member, on Anthropic, Gemini, Responses and Mistral profiles | `Accounting.paramsTranslated` |
| 58 | `ParamsRefusedForm` | An unknown member, `n` above 1, and members the protocol has no place for (`seed` on Anthropic, `logprobs` on Gemini and so on) are refused with status 400, the rule `unsupported_for_target` and the member's name. | fixed cases, one value for each member: the unknown member and `n` on 15 target profiles, the others on the nine of Anthropic, Gemini, Responses and Mistral. `stop` on Responses is not among them | `Accounting.paramsRefusedForm` |
| 59 | `NothingNeverRefused` | A member whose value asks for nothing is accepted: null, `n` 1, `logprobs` false, the response format `text`, `parallel_tool_calls` true, an empty `logit_bias` or `stop`, a penalty of 0. | fixed cases: eleven member and value pairs on 15 target profiles | `Accounting.nothingNeverRefused` |
| 60 | `ParamsMalformed` | A malformed value of a member is refused with status 400, the type `invalid_request` and the member's name. | fixed cases: ten member and value pairs on one OpenAI profile | `Accounting.paramsMalformed` |
| 61 | `OutputLimitSmaller` | Of `max_tokens` and `max_completion_tokens` the smaller is sent, whichever stands first, under the name the target uses. | fixed cases: the limits 7 and 9, on one OpenAI, one Anthropic and one Gemini profile | `Accounting.outputLimitSmaller` |
| 62 | `EndUserConflict` | `user` and `safety_identifier` with different values are refused with status 400, naming `user`. The same value twice is one end user. | fixed cases: two names on 15 target profiles; the same name twice on one OpenAI profile | `Accounting.endUserConflict` |
| 63 | `ResponsesParams` | A JSON `text.format` of a Responses request becomes `response_format`, with its name, schema and `strict`. `reasoning.summary` and `reasoning.generate_summary` are accepted. | fixed cases: five requests | `Accounting.responsesParams` |
| 64 | `LogprobsPassedBack` | The provider's `logprobs` stand in the client's answer. | fixed cases: one OpenAI answer | `Accounting.logprobsPassedBack` |
| 65 | `UsageOpenAI` | The usage a client sees is counted as OpenAI does: `prompt_tokens` includes cache reads and writes, `completion_tokens` includes reasoning, `total_tokens` is their sum. | fixed cases: one answer each of Anthropic, Gemini, OpenAI chat and Responses, and one Anthropic stream | `Accounting.usageOpenAI` |
| 66 | `ReplyStamp` | The client's answer carries the id and the creation time the host gives. | every id and time, on three fixed answers (Anthropic, Gemini, Responses) | `Accounting.replyStamp` |
| 67 | `UsageCost` | The cost `usage` answers is the sum of each count times its price in the tier that applies, exact and in lowest terms. That tier is the highest whose threshold is below the input, cached parts included. | the amount is not stated for reasoning tokens in a price tier without a reasoning price | `H4.usageCost` |
| 68 | `StepLocal` | A ledger step on only the rows its event touches gives the same writes, webhooks and headers as a step on the whole state. The writes touch only those rows and turn the old state into the new one, and a row is inserted only where none was. | states without a repeated key | `Spec.LL.stepLocal` |
| 69 | `CountersAreSums` | After any sequence of events that starts from the empty state, each counter is the sum of the charges that name its window, and each balance is its top-ups and corrections minus the charges that name it. No key appears twice. | all inputs | `Spec.LL.countersAreSums` |
| 70 | `ReportSums` | The groups of a report divide the rows of the period by key, in ascending order, each with the exact sums of its rows. The total is the sums of all rows of the period. | all inputs | `ReportHandles.reportSums` |
| 71 | `ReportAdditive` | The totals of two adjoining periods add up to the total of both: requests, tokens, cost and the charge in every unit. | the totals, not the groups | `ReportHandles.reportAdditive` |
| 72 | `ReportCounter` | Over the period of a limit's window, the report's group for the owner holds the exact sum of the charges of that owner's rows, in each unit. | all inputs | `ReportHandles.reportCounter` |
| 73 | `ReportDeterministic` | `report` has exactly one answer, and it does not depend on the order of the rows. | all inputs | `ReportHandles.reportDeterministic`, `ReportOrdering.reportDeterministic` |
| 74 | `ReportMalformed` | Rows without a denominator of 0 are reported. A row of the period with one is refused. | all inputs | `ReportHandles.reportMalformed` |
| 75 | `MergeIsConcat` | Merging the reports of parts of the rows gives the same answer as one report over all rows, however the rows are split and ordered. | all inputs | `ReportUnits.mergeIsConcat`, `ReportOrdering.mergeIsConcat`, `ReportCounting.mergeIsConcat` |
| 76 | `MergeAssoc` | Merging some parts first, and the rest with the result, gives the same as merging all at once. | all inputs | `ReportUnits.mergeAssoc` |
| 77 | `MergeComm` | The order of the parts does not change the merged report. | all inputs | `ReportUnits.mergeComm`, `ReportCounting.mergeComm` |
| 78 | `MergeUnit` | Merging nothing gives the empty report. The empty report changes nothing, and a report merged alone is itself. | all inputs | `ReportUnits.mergeUnit`, `ReportCounting.mergeUnit` |
| 79 | `MergeUnits` | Charges are added per unit, in every group and in the total. Different units are never added together. | all inputs | `ReportUnits.mergeUnits` |
| 80 | `LoadShape` | `load` answers a handle with exactly the documents given, or the error of a check. An error of the billing section occurs only if there is one. | all inputs | `ReportHandles.loadShape` |
| 81 | `LoadErrors` | `load` finds the same error in a configuration as `usage`, and the same in a billing section as `charge`. The configuration is checked first. | all inputs | `ReportHandles.loadErrors` |
| 82 | `HandleAgrees` | Through a handle every command answers what its plain form answers with the loaded documents. Without a billing section the billing commands answer `noBilling`. | handles made by `load` | `ReportHandles.handleAgrees` |
| 83 | `BadCount` | A count that is not a whole number below 2⁵³ is refused by `usage` and `charge`, as input and as output. A null count is not refused as invalid. A whole number below 2⁵³ is read and charged as its value, however it is written. | every count, in one answer for each of the nine deployments of the example configuration | `BC.badCount` |
| 84 | `RouteDetermined` | `route` always has an answer, and never two different ones. | all inputs | `WD.routeDetermined` |
| 85 | `WeightedFair` | With at least one usable option, every random number picks a usable one. Of the 2³² random numbers, the count that picks an option differs from its exact share, among the options still usable, by at most the number of options. | every list of positive weights, in the one weighted route of a fixed configuration | `WeightedEx.weightedFair` |
| 86 | `WeightedFairAfterFailures` | The same holds after options have failed in this request. The choice is the same whatever the stick rule, the retries or an enclosing fallback, and also if the failures are listed in reverse. | every list of positive weights, in the five weighted routes of a fixed configuration | `WD.weightedFairAfterFailures` |
| 87 | `NoFailedChoice` | A weighted choice never picks an option that has failed or is paused while a usable one is left. | every list of positive weights, in the five weighted routes of a fixed configuration | `WD.noFailedChoice` |
| 88 | `ExhaustedNode` | If no option is usable and at least one has failed, the attempts are used up; the answer has their number and the last error. Inside a fallback the next option is taken instead. If nothing failed and all options are paused, there is no target. | every list of positive weights, in the five weighted routes of a fixed configuration | `WD.exhaustedNode` |
| 89 | `RetriesFirst` | A retryable error whose class is not in `on` is tried again on the same deployment, at most `retries` times; then the attempts are used up. An error that is not retryable ends the request. After an error whose class is in `on`, another deployment is chosen. | every random number, on five fixed histories | `WD.retriesFirst` |
| 90 | `WeightedExamples` | Listed random numbers pick the expected option: equal weights divide the range equally, the share of a paused or tried option is spread over the others, and nested weights do the same inside their part. | fixed cases: listed weights and random numbers | `WF.weightedExamples021`, `WD.weightedExamples` |
| 91 | `WeightedFailExamples` | Listed random numbers pick the expected option after a failure: with weights 1, 1, 1 and the third option failed, each of the others gets half of the range. | fixed cases: listed weights, failures and random numbers; some parts for every random number | `WD.weightedFailExamples` |
| 92 | `AdmitFollows` | The decision of an admitted request is the one `route` gives. | every list of weights, in the five weighted routes of a fixed configuration | `WD.admitFollows` |
| 93 | `HandleFollows` | The weighted example configurations load. Through a handle, `routeH` and `admitH` answer what `route` and `admit` answer. | handles made by `load`; that a configuration loads only for the weighted examples | `WD.handleFollows` |
| 94 | `Deterministic` | A command never has two different answers. | inputs without a handle, or with one made by `load` | `ReportCounting.deterministic` |
| 95 | `Total` | A command always has an answer. | all inputs | `ReportCounting.total` |
| 96 | `ReportShape` | `report` answers a report or names an amount with denominator 0, nothing else. | all inputs | `ReportCounting.reportShape` |
| 97 | `MergeShape` | `reportMerge` answers a report or names an amount with denominator 0, nothing else. | all inputs | `ReportCounting.mergeShape` |
| 98 | `ReportNothing` | A report over no rows has no groups and a total of zero, whatever the period and the grouping are. | all inputs | `ReportCounting.reportNothing` |
| 99 | `MergeNothing` | Merging no parts gives no groups and a total of zero. | all inputs | `ReportCounting.mergeNothing` |
| 100 | `ReportOrdered` | The groups of a report stand in ascending order of their keys, and no key appears twice. | all inputs | `ReportCounting.reportOrdered` |
| 101 | `MergeOrdered` | The groups of a merged report stand in ascending order of their keys, and no key appears twice. | all inputs | `ReportCounting.mergeOrdered` |
| 102 | `ReportZeroCost` | A row of the period whose cost has denominator 0 is refused with the path `rows[0].record.cost`. | a single row, whose cost alone has denominator 0 | `ReportCounting.reportZeroCost` |
| 103 | `MergeZeroCost` | A part whose total cost has denominator 0 is refused with the path `parts[0].total.cost`. | a single part without groups | `ReportCounting.mergeZeroCost` |
| 104 | `ReportCounts` | The total counts every row of the period exactly once, the groups share these rows between them, and no group is empty. | all inputs | `ReportOrdering.reportCounts`, `ReportCounting.reportCounts` |
| 105 | `ReportOrderFree` | The order of the rows changes no answer of `report`. | rows without a denominator of 0 (an error names the first such row) | `ReportOrdering.reportOrderFree`, `ReportCounting.reportOrderFree` |
| 106 | `MergeDeterministic` | `reportMerge` never has two different answers. | all inputs | `ReportUnits.mergeDeterministic` |
| 107 | `ReportAnswers` | `report` answers every input, however large, with a report or the error of a denominator 0. If every row is well formed, it is a report. | all inputs | `ReportOrdering.reportAnswers` |
| 108 | `MergeAnswers` | `reportMerge` answers every list of parts, however long, with a report or the error of a denominator 0. If every amount is well formed, it is a report. | all inputs | `ReportOrdering.mergeAnswers` |
| 109 | `ReportZeroDen` | A row of the period whose cost has denominator 0 makes `report` an error, whatever the other rows are. | all inputs | `ReportOrdering.reportZeroDen` |
| 110 | `MergeZeroDen` | The first amount with denominator 0 makes `reportMerge` an error that names it. If there is none, the answer is a report. | all inputs | `ReportUnits.mergeZeroDen`, `ReportOrdering.mergeZeroDen` |
| 111 | `MergeCounts` | A merged report counts every part once: its requests and its input and output tokens are the sums over the parts, and so are the requests of its groups. | of the token counts, input and output only (law 114 states all of them) | `ReportOrdering.mergeCounts` |
| 112 | `ReportReplicate` | The report of n copies of one row of the period has n requests, n times the tokens and the cost of the row, and one group that equals the total. | copies of one row without a denominator of 0 | `ReportOrdering.reportReplicate` |
| 113 | `MergeOrderFree` | The order of the parts changes no answer of `reportMerge`. | parts without a denominator of 0 | `ReportOrdering.mergeOrderFree` |
| 114 | `MergeSums` | A merged report has exactly the keys of its parts. The requests, tokens and cost of each group and of the total are the exact sums over the parts. | all inputs | `ReportUnits.mergeSums` |
| 115 | `MergeTotal` | `reportMerge` always has an answer. | all inputs | `ReportUnits.mergeTotal` |
| 116 | `UnitExact` | From dollars to credits `convert` divides by the value of a credit, and back it multiplies by it, exactly and in lowest terms; there and back gives the first amount. Dollars stay as they are. Tokens, requests and credits of value 0 are not convertible. | amounts and credit values with a positive denominator | `UX.unitExact` |
| 117 | `Windows` | The window of a moment and its end follow from the moment, the kind of window and the anchor alone: a calendar day or month in UTC, or the window of N hours or days, laid end to end from the anchor. A rolling window of length 0 is no window. | all inputs | `UX.windows` |
| 118 | `DowngradeAllowed` | Whatever deployment `admit` sends to belongs to the requested route, which the key allows; it has the capabilities the request needs, is healthy, and is sent with its configured profile. | all inputs | `HB2.admitTargetAllowed` |
| 119 | `ExplainComplete` | The deployments the router sends a request to, one attempt after another, lie on a path that `explain` lists. A request whose attempts are used up is one whole path of the list. | attempts that follow the router's own choices; requests without a `provider` member; errors whose retry flag follows their class | `H3.explainComplete` |
| 120 | `Stateless` | A request to an OpenAI Responses endpoint says `store: false`, has no `previous_response_id` and, on OpenAI and Azure, asks for encrypted reasoning. A request to Gemini Interactions says `store: false` and has no `previous_interaction_id`. | requests written by `encode`, for Responses and Gemini Interactions targets | `SL.stateless` |
| 121 | `StreamChunking` | How a text stream is cut into pieces does not change how it is read. | streams read whole by `decodeStream`, not sessions | `SL.streamChunking` |
| 122 | `ArgsReadback` | A client sends the assistant message of an answer back, with the arguments of its tool calls written with other white space. The provider gets the same request as from the turn that was decoded. | always in the conversation `Hello`, the answer, `Go on.`; answers with at least one part | `AR.argsReadback` |
| 123 | `ArgsReadbackStream` | The same holds for the message a client puts together from the pieces of a stream. | always in the conversation `Hello`, the answer, `Go on.`; turns that some whole answer gives as well | `AF.argsReadbackStream` |
| 124 | `ArgsExamples` | The arguments of a tool call may come back compact, spaced or with their members in another order. Other values, text that is not JSON and an additional member are refused with status 400 if the message carries `provant`. | fixed cases: two Anthropic answers and one Anthropic stream, each with one tool call | `AX3.argsExamples` |
| 125 | `StreamLongEvents` | A large event gives its text once, a finish reason and `[DONE]`, however the stream is cut: a Gemini event with a thought signature, and a Responses stream whose last event repeats the whole text. | every text of ASCII letters and digits, in one Gemini and one Responses event shape | `SLR.streamLongEvents` |
| 126 | `WrongAnswersRefused` | Listed wrong answers are not allowed: a long text doubled, one character short or cut off, an error in place of a good answer, and valid weights or a configured deployment refused. | fixed cases: eight listed wrong answers | `NR.wrongAnswersRefused` |
| 127 | `TargetAllowed` | Whatever deployment `route` sends to belongs to the requested route, which the key allows. It has the capabilities the request needs, fits the client's `order` and `data_collection`, and is sent with its configured profile, endpoint, key name and timeouts. | the context window is compared with each text alone (four bytes per token) and with the images alone (1,600 tokens each), not with their sum | `H3.targetAllowed` |
| 128 | `ChatRoutedIsChat` | `chatRouted` answers what `chat` answers for the request without the member `provider`. The route state in a message changes nothing. | requests without a `route` member anywhere and with no `provider` member but one added last; that the route state changes nothing, for two fixed conversations | `H4.chatRoutedIsChat` |
| 129 | `ReplyRoutedIsReply` | `replyRouted` is `reply` with the route state added: the status is the same, an answer with status 200 carries the state, and a stream differs at most in its last piece. | requests without a `provider` member, and without a `route` member anywhere | `H5.replyRoutedIsReply` |
| 130 | `SessionReadsBack` | A session and `decodeStream` agree on the same bytes, however they are cut. The session shows the error of a malformed stream exactly when `decodeStream` refuses the stream as malformed; if content was shown before, session and report end `interrupted`. A session that ends `completed` is one that `decodeStream` does not refuse as malformed, and its message, sent back by the client, gives the same provider request as the decoded turn. | not Bedrock Converse or Gemini Interactions; all but the last part only for streams without the text of the gateway's own error and without a `\u` escape; always for the request `Hello` | `SessionShows.sessionReadsBack` |
| 131 | `SessionContradicts` | If the end of a stream contradicts what was shown (other arguments, another name, id or text), `decodeStream` refuses the stream. The session shows what the deltas held and nothing of the end, then the error and `[DONE]`. It ends `interrupted`, without a fallback. | every Responses provider and every cut, on ten fixed streams | `CorpusRuns.sessionContradicts` |
| 132 | `SessionAgrees` | If the end of a stream repeats what was shown, the session shows text and arguments once, without an error or a fallback, and ends `completed`. | every Responses provider and every cut, on four fixed streams | `AgreeingStreams.sessionAgrees` |
| 133 | `SessionRefusals` | Listed wrong readings are not allowed: a stream that contradicts itself read as one of its two versions, and a consistent stream refused as malformed. | fixed cases: thirteen listed wrong answers | `CorpusRuns.sessionRefusals` |
| 134 | `ReasoningItemOut` | The Responses answer of a chat answer with a sealed block begins with a reasoning item that has an id, a summary and `encrypted_content`. No output item has a member `provant`. | every text and every sealed block that is an object, in one shape of chat answer | `HistoryItems.reasoningItemOut` |
| 135 | `ReasoningItemRoundTrip` | That reasoning item, sent back before the assistant's message, is read as the same message with the block in `provant`. | sealed blocks without a number literal kept as text, in one shape of conversation | `HistoryItems.roundtrip` |
| 136 | `ReasoningItemForeign` | A reasoning item of another provider is read as the message's unsigned `reasoning_content`: its summary, never its encrypted content. | fixed cases: one request | `HistoryItems.reasoningItemForeign` |
| 137 | `LeadingSystemMerged` | A system and a developer message at the start of a conversation are one system prompt, joined by a blank line. | fixed cases: the texts `A` and `B` on 15 target profiles | `HistoryItems.leadingSystemMerged` |
| 138 | `AgentRequestRead` | A Responses request captured from Pydantic AI, with two leading system messages, an earlier reasoning item, `reasoning.summary` and a tool call, is read into a chat request. | fixed cases: one request | `HistoryItems.agentRequestRead` |
| 139 | `AsReasoning` | With `foreign_reasoning: as_reasoning`, a chat target with a plain reasoning field gets the client's unsigned reasoning text in that field. Every other target answers as with `drop`. | fixed cases: one request, on two profiles with plain-text reasoning and 15 target profiles | `HistoryItems.asReasoning` |
| 140 | `MidSystemProjection` | Anthropic gets an instruction from the middle of a conversation at the end of its user turn; chat and Responses targets get it at its place. It never separates a tool call from its result. An instruction with no user turn to attach to is refused for Anthropic. | fixed cases: six requests | `CachePlacement.midSystemProjection` |
| 141 | `DirectCache` | A request to Anthropic's own endpoint without a cache mark gets one at the top level. A mark set by the client turns this off; four marks are accepted, five are refused. Vertex and Bedrock targets get no automatic mark. | fixed cases: six requests | `CachePlacement.directCache` |
| 142 | `StickRule` | `stick: chat` keeps a chat on its first deployment, `turn` keeps it there for a tool result only, `request` never. A chat whose deployment is paused goes to another one, whatever the rule. | fixed cases: one configuration with two deployments, the three rules, a tool result and a new user message, the deployment healthy and paused | `StickCases.stickRule` |
| 143 | `HistoryAccounted` | Every member at the top level of every message in a forwarded chat request belongs to that role's field list, including its documented exceptions. An unknown field cannot be silently ignored. | all inputs | `History.accounted` |
| 144 | `PlainReasoning` | Either spelling of the same unsigned reasoning or both together give the same answer on every profile. When forwarded to either plain-field profile with `as_reasoning`, the target gets the exact string in its own field. | every nonempty string, one three-message conversation shape; the field on the wire is checked on two profiles | `History.plainReasoning` |
| 145 | `ChargeAmount` | Both amounts of a charge are exact fractions. The cost is each token count times the price in the tier that applies, plus the prices for images, audio, tool calls and the request; an embeddings answer, or a stream given to `charge` whole, may be priced by its tokens alone. The customer pays by the price of the route; without one, by the price of the model; without either, the cost plus the markup, in USD or credits. In the units `tokens` and `requests` without a price, it is the count. The record names which of these applied. | all inputs | `ClientAmounts.chargeAmount` |

## Further theorems

`make proofs` checks these as well. They are not part of `Critic.Laws`.

| File | What it proves |
|---|---|
| Critic/Turns.lean | Appending turns leaves the hashes of earlier turns, and so their seals, valid. After a switch to another model and back, the first model's blocks are accepted again. Seals made under different account scopes are never mixed. |
| Critic/Holds.lean, at its end (`restore`, `replay_append`, `fallback`) | A conversation read from its stored messages has the original turns in order, whichever deployment is chosen and whatever was tried before. |
| Critic/Transitions.lean | Over any sequence of retries, added turns and edits, a target gets the blocks that fit the current history. The deployments chosen before play no part. No tool call of an answer, whole or streamed, has an id that the conversation already has. |
| Critic/MovingTail.lean | With `request_tail`, exactly the blocks that fit the history, or the history with the last instruction added, are sent, in their original order. Without the setting nothing changes. An edited history is not accepted, provided its hash differs. |
| Critic/CachePlacement.lean, Critic/CacheWire.lean | Moving instructions for Anthropic keeps the order of everything else. A request to Anthropic's own endpoint has one to four cache marks; a mark set by the client prevents any change. Requests to other hosts are not changed. DeepSeek's endpoint gets no message that has a tool call and no thinking block. |
| Critic/GeminiProjection.lean | An instruction added to a user turn for Gemini keeps every part of that turn, and comes after the tool results. |
| Critic/PlainHistory.lean (`read_keeps`) | In any successfully read Chat history, every assistant message without a private block that carries nonempty reasoning under either spelling, or both agreeing, yields that exact unsigned thought at the same source index. This includes reasoning-only replies. The theorem ends before the destination policy is applied. |
