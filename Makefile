# provant: the proved core (Lean, in core/) linked into a Go gateway.
#
#   make core      build core/app and core/lib/libprovantcore.a from core/ (about 1 min from clean)
#   make proofs    check every proof of the core (about 10 GB of memory, 15 to 25 min)
#   make build     dist/provant (static, the core inside) and dist/mockupstream
#   make test      go vet + go test ./... (SQLite)
#   make accept    scripts/acceptance.sh, every step
#   make loadtest  cmd/loadtest's scenarios (docs/LOAD.md); heavy: run it alone on the machine

SHELL := /bin/bash
LAKE ?= $(shell [ -x $(HOME)/.elan/bin/lake ] && echo $(HOME)/.elan/bin/lake || echo lake)

.PHONY: core proofs build test accept loadtest weighted rsstest clean

core:
	./scripts/build-core.sh

# The proofs are checked with the same memory cap as the build. Then core/scripts/Stated.lean checks
# that the gate theorems state what they should, core/scripts/Coverage.lean checks each executable
# core module against its own correctness theorem, and scripts/axioms.lean prints the axioms used,
# which must be Lean's three alone. Last, scripts/check-laws.sh: core/docs/LAWS.md and the documents
# name exactly the laws of Critic.Laws.
proofs:
	./scripts/check-glue-copy.sh
	@for f in Glue.lean Export.lean; do cmp -s corelib/$$f core/$$f || cp corelib/$$f core/$$f || exit 1; done
	cd core && if [ -z "$$PROVANT_NO_SCOPE" ] && systemd-run --user --scope --quiet true >/dev/null 2>&1; then \
	  scope="systemd-run --user --scope --quiet -p MemoryMax=10G -p MemorySwapMax=0"; else scope=""; fi; \
	$$scope $(LAKE) build Critic Final Critic.GeminiProjection Critic.Transitions PriceBooks EndpointPolicy Settle Limits Edge app Provant && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean Edge.correct Edge.Correct && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean EndpointPolicy.correct EndpointPolicy.Correct \
	  Spec.EndpointPolicy.Valid Spec.EndpointPolicy.Pinned Impl.EndpointPolicy.valid Impl.EndpointPolicy.attach && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean Final.correct Forma.Correct Spec.spec Impl.run && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean Critic.holds Forma.Validated Spec.spec \
	  Critic.allowed Critic.forbidden Critic.Laws && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean PriceBooks.correct PriceBooks.Correct \
	  Spec.PriceBooks.Prices Impl.ceilMillion Impl.priceBooks PriceBooks.Settlement.step && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean PriceBooks.Postpaid.correct PriceBooks.Postpaid.Correct \
	  Spec.PriceBooks.Prices Impl.priceBooks PriceBooks.Postpaid.step && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean Settle.correct Settle.Correct \
	  Spec.Settle.Safe Spec.Settle.Unserved Spec.Settle.Stopped Spec.Settle.Why Impl.Settle.verdict Impl.Settle.receipt && \
	$$scope $(LAKE) env lean --run scripts/Stated.lean Limits.correct Limits.Correct && \
	$$scope $(LAKE) env lean tests/price_books.lean && \
	$$scope $(LAKE) env lean tests/edge_request.lean && \
	$$scope $(LAKE) env lean tests/edge_turn.lean && \
	$$scope $(LAKE) env lean tests/edge_event.lean && \
	$$scope $(LAKE) env lean tests/edge_keep.lean && \
	$$scope $(LAKE) env lean --run scripts/Coverage.lean Main && \
	$$scope $(LAKE) env lean --run scripts/Coverage.lean Export && \
	out=$$($$scope $(LAKE) env lean ../scripts/axioms.lean 2>&1) && echo "$$out" && \
	echo "$$out" | grep -Fxq "'EndpointPolicy.correct' depends on axioms: [propext, Quot.sound]" && \
	for thm in Final.correct Critic.holds Critic.PlainHistory.read_keeps PriceBooks.correct PriceBooks.Postpaid.correct Settle.correct Limits.correct Edge.correct; do \
	  echo "$$out" | grep -Fxq "'$$thm' depends on axioms: [propext, Classical.choice, Quot.sound]" || exit 1; \
	done && \
	echo "Final.correct, Critic.holds, Critic.PlainHistory.read_keeps, PriceBooks.correct, PriceBooks.Postpaid.correct, Settle.correct, Limits.correct and Edge.correct depend only on propext, Classical.choice and Quot.sound" && \
	cd .. && ./scripts/check-laws.sh

build: core
	./scripts/build.sh

test:
	go vet ./...
	go test -timeout 30m -count=1 ./...

accept:
	./scripts/acceptance.sh

loadtest:
	./scripts/loadtest.sh

weighted: core
	go run ./cmd/weighted -app core/app -check

rsstest: core
	PROVANT_RSS_TEST=1 go test -count=1 -run TestRSSFlat -v ./internal/core/

clean:
	rm -rf dist core/app core/lib core/.lake tmp
