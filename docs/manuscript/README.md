# Manuscript

Sources of the paper *Lean Scripture*. The numbered sections are the main text
(`00_abstract.md` to `09_limits_and_future_work.md`). The `GA1`–`GA3` files
form the graphical abstract, the `S` files are supplements, and
`99_references.md` holds the references. Find the section order and publication
metadata in `config.yaml`, LaTeX packages in `preamble.md`, and the bibliography
in `references.bib`.

The [v0.3.0 release notes](https://github.com/docxology/Lean_Scripture/releases/tag/v0.3.0)
record the [Template revision](https://github.com/docxology/template/commit/36aadff5c5e5b4eb8af3b95b1b942e8014d2f0a3)
used for the published paper. Prepare the figures and resolved text before
running the [manuscript rendering commands](../README.md#manuscript-rendering).

The project stores numerical evidence and domain facts in
[`data/evidence.json`](../../data/evidence.json) and
[`data/domain_facts.yaml`](../../data/domain_facts.yaml). The manuscript variable
check verifies recorded substitutions. Template Stage 04 validates the
evidence registry and reports unsupported claims under its warning and
error rules.


## Resolved compliance snapshot

`config.yaml` lists the resolved copies under `hydrated/` so the manuscript can be validated and rendered offline by `scripts/check_manuscript.py` without token placeholders. The tokenized numbered sources in this directory remain canonical for the repository's own pipeline. Run `uv run --locked --extra dev python scripts/manuscript_vars.py --inject` to write resolved sections to `output/manuscript/`, then `python scripts/refresh_hydrated_manuscript.py` to refresh the tracked `docs/manuscript/hydrated/` snapshots listed in `config.yaml`.
