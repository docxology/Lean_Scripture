# Versioning and releases

Lean_Scripture uses zero-padded calendar dates (`YYYY.MM.DD`) for new development.
The current draft is `2026.12.30`. The first numbered heading must read `## [2026.12.30] (planned)`
until publication. A development date does not mark publication.

Keep `pyproject.toml`, `src/__init__.py`, `CITATION.cff`, `codemeta.json`,
the first numbered `CHANGELOG.md` heading and the manuscript's
`paper.version` and `publication.intended_version` in sync. Regenerate
`uv.lock` (uv normalizes numeric components), the API index and the
[source manifest](../../MANIFEST_SHA256.txt). Run the packaging tests and the version check:

```bash
python scripts/check_versioning.py --root .
uv run --locked --extra dev pytest tests/test_packaging_contract.py
```

The [last published release](../releases/v0.3.0.md) remains v0.3.0.
The [archived citation](../releases/v0.3.0/CITATION.cff) preserves its date and identifiers.
While drafting, keep `publication.release_status` set to `unreleased` and omit
release dates and DOI fields from the current citation. The manuscript's
`publication.last_published_version` and `publication.last_published` supply
the archived citation and release table. Only after a separate authorized
publication should these fields point to another verified record. Keep old
citation files intact and refresh the generated facts and manuscript variables.

Keep an `Unreleased` section in `CHANGELOG.md`. Before a release, run the checks in [../verification.md](../verification.md), update the release note under `docs/releases/`, and tag only with maintainer authorization. Never move or delete tags or minted DOIs; DOI/Zenodo actions require explicit maintainer approval.
