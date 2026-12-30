# Manuscript rendering

Manuscript sources live in `docs/manuscript/`:

- `config.yaml` — paper metadata (`paper.title`, `paper.version`, `authors`, ordered `files`)
- `references.bib` — bibliography
- the Markdown sections listed in `files`
- `figures/` — figure assets or registry

Validate, render, and verify the manuscript offline:

```bash
python scripts/check_manuscript.py --root . --render
python scripts/check_manuscript.py --root . --check-render
```

Rendering writes `complete.md`, `manuscript.html` and `render_manifest.json` under the ignored `output/manuscript/` directory. Template skips `complete.md` when it finds numbered chapters. This keeps the assembled text from appearing twice in PDF and web renders. A previous `_combined_manuscript.md` moves to a legacy subdirectory only when its recorded digest matches. The check regenerates the expected outputs independently and verifies the entire manifest. The repository's own manuscript guide is [../manuscript/README.md](../manuscript/README.md).

## Manuscript variable lookup

Call `src.manuscript_vars.manuscript_variable_keys(text)` to list the variable
names used in a section before injection. Keys retain their source order and
duplicates. Spaces inside the double braces are trimmed. The original public
name `src.manuscript_vars.placeholders` remains an alias for the same function.

## Resolved manuscript snapshot

Run `uv run --locked --extra dev python scripts/manuscript_vars.py --inject` to write resolved sections to `output/manuscript/`, then `python scripts/refresh_hydrated_manuscript.py` to refresh the tracked `docs/manuscript/hydrated/` snapshots listed in `config.yaml`.
