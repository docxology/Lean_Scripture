# SHIP.md — packaging a source revision

Send reviewers the **source tree**, not only rendered output.

## Source archive

```bash
revision=$(git rev-parse --verify 'HEAD^{commit}')
```

```bash
git archive --format=tar.gz --prefix=Lean_Scripture/ --output=../Lean_Scripture-source.tar.gz "$revision"
```

```bash
shasum -a 256 ../Lean_Scripture-source.tar.gz > ../Lean_Scripture-source.tar.gz.sha256
```

## Verify before sending

```bash
uv run --locked python scripts/build_manifest.py --check
```

```bash
uv run --locked python scripts/run_lake_build.py
```

```bash
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

`MANIFEST_SHA256.txt` records SHA-256 hashes of all git-tracked sources (`scripts/build_manifest.py`).

## Exclude

| Path | Reason |
|---|---|
| `lean/.lake/` | Lake build cache, rebuilt by `lake build` |
| `.venv/`, `__pycache__/`, `.pytest_cache/`, `.coverage` | Python caches |
| `output/` | Rendered PDF/HTML. Ship it only if the reviewer cannot run the Template |
