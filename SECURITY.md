# Security policy

## Supported versions

Lean Scripture is a research artifact released as tagged versions. Security
fixes target the latest release line; older releases are not maintained.

| Version | Supported |
|---|---|
| 0.3.x | Yes |
| < 0.3 | No |

## Reporting a vulnerability

Do not open a public issue for a security problem. Use GitHub's private
vulnerability reporting:

<https://github.com/docxology/Lean_Scripture/security/advisories/new>

Please include the affected commit or release, a minimal reproduction, and the
impact you believe it has. Reports are acknowledged on a best-effort basis.

## Scope

This policy covers the repository's own source code: the Lean library under
`lean/`, the Python orchestration under `src/` and `scripts/`, the Agda bridge,
tests, and CI configuration. It also covers integrity problems in the vendored
upstream material under `data/` and `data/upstream/` that affect how the
repository builds or verifies its claims.

Vulnerabilities in the Lean toolchain itself belong upstream at
<https://github.com/leanprover/lean4>. Factual or licensing errors in a
third-party dataset should be reported to the dataset owner; a licensing issue
that affects this repository can be reported through the private channel above.
