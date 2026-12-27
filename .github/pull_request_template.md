## What this changes

<!-- One change per pull request: what it does and why. Link the issue if there is one. -->

## Checklist

- [ ] Tests cover the change; `make test` and `./scripts/static-checks.sh` pass.
- [ ] No routing or billing decision is made in Go: those belong to the core (CONTRIBUTING.md).
- [ ] For a change in `core/`: `make proofs` passes (CI does not run it on a pull request).
- [ ] Docs updated where behaviour changed (README.md, docs/); `openapi.yaml` regenerated for an admin API change.
- [ ] No secret, key or token in the diff.
