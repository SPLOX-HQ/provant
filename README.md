![Provant, a self-hosted AI gateway](docs/assets/social-preview.png)

# The AI gateway for products that sell AI

**Switch models and providers in the middle of a conversation, with each model's signed reasoning kept
intact. Charge every customer by your prices, to the last digit. The core that decides both is written in
Lean, with machine-checked proofs.**

Your app calls one OpenAI-compatible API. Provant picks the provider, checks what the customer may
still spend, and records two amounts for every answer: what it cost you and what the customer pays.

One binary · Postgres or SQLite · Apache-2.0 · [Quickstart](#quickstart) · [Reference](docs/REFERENCE.md)

## One request, both sides of the bill

```python
client.responses.create(
    model="smart",   # your name for a model, any provider behind it
    user="alice",    # your customer
    input="Explain SELECT 1",
)
```

Chat Completions works too, with the same routing and the same bill.

The answer carries the bill in its headers:

| Header | What it means |
|---|---|
| `X-Provant-Cost: 3/800` | The provider charges you $0.00375 |
| `X-Provant-Charge: 9/20` | Alice pays 0.45 credits, or $0.0045: your cost plus 20% |
| `X-Provant-Limit-Remaining: 1991/20` | She has 99.55 of her 100 monthly credits left |

Amounts are exact fractions, not rounded decimals. Every total is the sum of its ledger rows, to the
last digit.

## Switch models, keep the reasoning

Reasoning models sign their thinking. If a signed block is changed, moved or mixed with another
provider's, the provider can reject the whole conversation. Provant keeps them right, and you can check the proofs
([Turns](core/Critic/Turns.lean), [Transitions](core/Critic/Transitions.lean)):

- each provider gets back exactly its own signed blocks that fit the conversation, unaltered and in order;
- this holds through retries, new turns and a switch to another model and back;
- blocks never cross between providers, or between accounts you keep apart.

If a stream contradicts itself, the client gets an error instead of a wrong answer.

## What you get

- **Exact charges.** The provider's token counts times your price. If a provider reports no counts,
  they are estimated by a fixed rule, and the charge is marked as estimated.
- **Your own prices.** Set a price per model, and it stays the same when you switch the provider
  behind it. Or add a markup to your cost.
- **Plans, limits and balances.** Daily, monthly and rolling limits, prepaid balances, limits shared
  by a team. A customer close to a limit can get a cheaper model instead of an error.
- **Any provider behind one name.** Fallbacks, and automatic pauses for failing providers. Your app
  keeps its code, key and model name, and a conversation goes on after the switch.
- **Routing by your rules.** Split traffic by weight, or choose by price, latency, input size, app key
  or how much of a limit the customer has used. Rules nest, so one route can combine them all.
- **Routing by a decision model.** A small model of your choice reads the last user message and names the
  branch: code goes to one model, small talk to a cheaper one. If it does not answer, your default applies.
  [All strategies](docs/REFERENCE.md#routes)
- **Broken streams are billed too.** When a customer closes a stream or a provider drops it, the part
  that was sent is charged, once. With your own wallet, unclear calls are
  [never debited by a guess](docs/SETTLEMENT.md#how-each-call-ends).
- **Fits the billing you have.** Provant can ask your own wallet before each call and debit it after
  the answer. It can also export to Stripe and Metronome (Beta) and send signed webhooks.

## How Provant compares

| | Provant 0.1.0 | LiteLLM 1.115.1 | Bifrost 2.9.2 |
|---|---|---|---|
| Signed reasoning after a switch between Claude and OpenAI and back | All kept | All kept | Lost in most setups |
| Gemini signatures through the Responses API | All kept | Some lost | Some lost when streaming |
| Finished answers missing from the ledger after a crash | 0 of 4,346 | 16 of 4,346 | 0 of 4,346, but budgets 10 to 88 answers too low |
| Ledger row and counters written in one transaction | Yes | No | No |
| The same `Idempotency-Key` sent twice | Charged once | Charged twice | Charged twice |
| The provider breaks off a stream | Charged, marked as an estimate | Charged, not marked | Recorded without a cost |
| The provider reports no usage (whole answer) | Charged, marked as an estimate | Recorded at $0 | Recorded without a cost |
| Prepaid customer balances | Built in | Not found | Not found |
| Your own wallet, asked before a call and debited after it | Built in | With your own Python hook | Not found |
| Machine-checked proofs of routing and billing | [145 laws in Lean](core/docs/LAWS.md) | None found | None found |

Tested on 27 December 2026 against mock providers, with the best settings we found in each project's
documentation. The crash is a SIGKILL under load, three times per gateway. The row on
transactions and the last three rows come from reading code and documentation; our own wallet was tested.
The rows on charges describe Provant's own billing. With an external wallet, an answer without a reported
usage goes to review or is cancelled, and is not debited.

## Quickstart

You need Docker with Compose 2.24.4 or newer. A mock stands in for the providers, so you need no API
keys, and nothing is compiled.

<!-- readme-test: up -->
```sh
git clone https://github.com/SPLOX-HQ/provant.git && cd provant
./scripts/init-env.sh        # writes .env with random keys
export PROVANT_IMAGE=ghcr.io/splox-hq/provant:v0.1.0
docker compose -f docker-compose.mock.yml up -d --no-build
```

Send the request from above:

<!-- readme-test: curl -->
```sh
set -a; . ./.env; set +a
curl -i --retry 5 --retry-all-errors localhost:8096/v1/responses \
  -H "Authorization: Bearer $PROVANT_APP_KEY" \
  -H "Content-Type: application/json" \
  -d '{"model": "smart", "user": "alice", "input": "Explain SELECT 1"}'
```

Stop it, and delete its data:

<!-- readme-test: down -->
```sh
docker compose -f docker-compose.mock.yml down -v
```

Ready for real providers? [Add your keys](docs/REFERENCE.md#start-with-real-providers).

## Performance

| Test | Added latency, median / p99 | Errors |
|---|---|---|
| 300 requests per second | 7.5 / 41 ms | 0 |
| 1,000 requests per second | 11.3 / 83 ms | 0 |
| 1,000 streams at once, to the first byte | 3.9 / 10 ms | 0 |

In a two-hour soak, 465,932 charged answers left 465,932 ledger rows. The setup is one gateway,
one Postgres, a 6-core server and a mock provider. [Method and all results](docs/LOAD.md).

## Proved, not just tested

Every decision about money and routing is made by a core written in Lean, a language with
machine-checked proofs. They show that the core follows its specification on every
input, and that the specification obeys 145 laws. Three of them:

- a customer pays the metered usage times your price, or your cost plus your markup, exactly;
- every counter is the sum of its ledger rows;
- a request only goes to a provider that its key and route allow.

The proofs cover the core. The Go code around it is tested, not proved.
[Read what the proofs cover](docs/REFERENCE.md#what-is-proved).

## Before you choose Provant

- **Parallel requests can pass a limit.** Limits are checked before a request starts, so several at
  the same moment can go over. Set a limit below the amount you cannot exceed.
- **Some providers are Beta.** OpenAI, Anthropic, Gemini, DeepSeek and Ollama are tested against their
  real APIs. Bedrock, Azure, xAI, Mistral, Cohere and others follow the published format and still
  need a live test. [All providers](docs/REFERENCE.md#providers).
- **There is no admin UI.** You manage Provant through its API, or from an agent through MCP.

## Documentation

[Reference](docs/REFERENCE.md) · [Operations](docs/OPERATIONS.md) · [Your own wallet](docs/SETTLEMENT.md) ·
[Conversations](docs/CONVERSATIONS.md) · [Billing export](docs/EXPORT.md) · [Hooks](docs/HOOKS.md) ·
[Security](docs/SECURITY.md) · [Performance](docs/LOAD.md) · [The 145 laws](core/docs/LAWS.md) ·
[Contributing](CONTRIBUTING.md)

Version 0.1.0 · [Apache-2.0](LICENSE) · [NOTICE](NOTICE) · Third-party licences:
[THIRD_PARTY_LICENSES](THIRD_PARTY_LICENSES), [docs/LICENSING.md](docs/LICENSING.md)
