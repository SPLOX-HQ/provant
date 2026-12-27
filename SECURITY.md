# Security policy

## Reporting a vulnerability

Please report a vulnerability privately through GitHub's private vulnerability reporting: on the
repository page, open **Security**, then **Report a vulnerability**
(https://github.com/SPLOX-HQ/provant/security/advisories/new). Do not open a public issue or pull
request for it.

Include what you found, the version or commit, how to reproduce it, and what an attacker gains.
We acknowledge a report within a few working days, keep you informed while we fix it, and credit
you in the advisory unless you ask us not to.

## Supported versions

Security fixes go to the latest release and to `main`. If you run an older version, upgrade to get
them.

## Scope

In scope: the gateway (`cmd/`, `internal/`), the core in `core/`, the Docker image, the compose
files and the scripts that ship in this repository.

Out of scope: the providers Provant forwards to, and a deployment's own configuration choices (for
example, an admin token shared publicly).

[docs/SECURITY.md](docs/SECURITY.md) describes the threat model, how secrets are stored, what admin
tokens can do and the limits Provant enforces.
