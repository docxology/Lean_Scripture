# Testing

The test suite is part of the tracked source and should run offline with real files or deterministic fixtures.

```bash
uv sync --locked --extra dev
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

## Related gates

```bash
cd lean && lake build
uv run --locked python scripts/ingest.py --check
uv run --locked --extra dev python scripts/manuscript_vars.py --check
uv run --locked --extra dev python scripts/doc_facts.py --check
uv run --locked python scripts/build_manifest.py --check
```

See [../verification.md](../verification.md) for expected scope and
[../manuscript/README.md](../manuscript/README.md) for manuscript checks.
