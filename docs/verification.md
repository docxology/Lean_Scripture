# Verification — Lean_Scripture

A five-layer, axiom-audited Lean 4 formalization of scriptural and philosophical-logical traditions, with deterministic corpus regressions, generated evidence, and a reproducible manuscript.

Run these commands from a clean checkout. They validate repository tests, metadata, manuscript sources, and API documentation without network access unless a command explicitly says otherwise.

## Setup

```bash
uv sync --locked --extra dev
```

## Primary gate

```bash
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

## Additional repository gates

| Surface | Command |
| --- | --- |
| Lean build and kernel gates | `cd lean && lake build` |
| Deterministic ingestion | `uv run --locked python scripts/ingest.py --check` |
| Manuscript variables and ledger | `uv run --locked --extra dev python scripts/manuscript_vars.py --check` |
| Documentation facts | `uv run --locked --extra dev python scripts/doc_facts.py --check` |
| Source manifest | `uv run --locked python scripts/build_manifest.py --check` |

## Public-repository standard checks

These repository-local scripts check the metadata and documentation surfaces required by [repository-standard.md](repository-standard.md):

```bash
python scripts/check_versioning.py --root .
python scripts/check_manuscript.py --root . --render
python scripts/check_manuscript.py --root . --check-render
```

- API reference freshness: `python scripts/build_api_docs.py --root . --source src --check`

## What each check proves

- `scripts/check_versioning.py` verifies that the version matches across the package metadata, `CITATION.cff`, and the first numbered `CHANGELOG.md` heading, even while the version is unreleased.
- `scripts/check_manuscript.py` validates `docs/manuscript/config.yaml`, confirms every listed section exists and is non-empty, rejects unresolved `{{token}}`/`<<TOKEN>>` placeholders, and writes or verifies a deterministic SHA-256 render manifest under `output/manuscript/`.
- `scripts/build_api_docs.py --check` (where present) verifies that `docs/api/index.md` matches the generated AST-based source index.
- The repository test gates above cover the domain code and fixtures described in the linked guides.

Record exact command output when changing results, figures, or manuscript claims. Passing these checks establishes the documented structural and test properties; it is not a claim of scientific review.
