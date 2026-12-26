# Getting started

A five-layer, axiom-audited Lean 4 formalization of scriptural and philosophical-logical traditions, with deterministic corpus regressions, generated evidence, and a reproducible manuscript.

## Setup

```bash
uv sync --locked --extra dev
```

## First checks

```bash
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

Read [../verification.md](../verification.md) for every gate and what it proves, [../repository-standard.md](../repository-standard.md) for the repository contract, and the [documentation index](../documentation-index.md) for all documents.
