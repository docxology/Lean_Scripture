# Contributing to Lean Scripture

Contributions that extend the formalization, improve the tooling, or fix a
verified defect are welcome. Read [`AGENTS.md`](AGENTS.md) (the repository
invariants) and [`docs/HANDOFF.md`](docs/HANDOFF.md) (setup and regeneration
order) before your first change. Security reports follow
[`SECURITY.md`](SECURITY.md) and must not be posted as public issues.

## Set up

Install [elan](https://github.com/leanprover/elan); it selects the Lean
toolchain pinned in `lean/lean-toolchain`. Install [uv](https://docs.astral.sh/uv/)
for the Python orchestration.

```bash
cd lean && lake build
```

```bash
uv sync --locked --extra dev
```

```bash
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

The build compiles every layer and runs the kernel-side gates. The test suite
uses the real `lake` when it is available and must keep branch coverage of
`src/` at or above 90%.

## Invariants

- **Layers.** Every module under `lean/Scripture/` except `Audit/` is registered
  in `lean/Scripture/Audit/Layers.lean`. A module never imports from a higher
  layer.
- **Axioms.** L0–L3 may use only `propext`, `Quot.sound` and `Classical.choice`.
  L4 may use only `registeredAxioms` in `Layers.lean`. `sorryAx` is forbidden
  everywhere: a claim no derivation reaches enters as a hypothesis.
- **Premises.** A new L4 premise needs either a hypothesis in the theorem's type
  or an entry in both `docs/PREMISES.md` and `registeredAxioms` (with a
  satisfiability witness).
- **Generated files.** Do not hand-edit generated outputs. Regenerate them with
  the owning script and commit the result. The full table and regeneration
  order are in [`AGENTS.md`](AGENTS.md) and
  [`docs/HANDOFF.md`](docs/HANDOFF.md#6-full-regeneration-and-verification-in-this-order).
  `MANIFEST_SHA256.txt` is always regenerated last.
- **Manuscript numbers.** Every number in `docs/manuscript/` must be backed by
  `data/evidence.json`, a generated summary under `data/`, `data/toolchain.yaml`
  or `data/domain_facts.yaml`.
- **Tests.** Tests use no mocks and call the real `lake` when it is available.

## Common regeneration commands

```bash
uv run --locked python scripts/stats.py
```

```bash
uv run --locked --extra dev python scripts/evidence.py --with-tests
```

```bash
uv run --locked python scripts/formalization_map.py
```

```bash
uv run --locked python scripts/axiom_ledger.py
```

```bash
uv run --locked --extra dev python scripts/doc_facts.py
```

```bash
uv run --locked python scripts/build_manifest.py
```

Run the matching `--check` command from `AGENTS.md` after regenerating.

## Adding a tradition module

1. Create `lean/Scripture/<Tradition>/<Topic>.lean`, importing only lower or
   equal layers.
2. Register it in `Layers.lean` and import it in `Scripture/Audit/Check.lean`
   and `Scripture.lean`.
3. Add its key claims to `CLAIMS` in `src/formalization_map.py`, then run
   `scripts/formalization_map.py`.
4. If it is in L4, run `scripts/axiom_ledger.py`.
5. Follow the [regeneration order](docs/HANDOFF.md#6-full-regeneration-and-verification-in-this-order).
   Refresh the static evidence and documentation before measuring tests.
6. Regenerate the manuscript snapshots and documentation with the measured
   results. Stage newly added files before regenerating `MANIFEST_SHA256.txt` last.

## Pull requests

- Use one focused branch per change and keep generated-file updates in the same
  commit as the source change that produced them.
- Run the focused checks first, then the full verification sequence from
  [`docs/README.md`](docs/README.md).
- In the PR body, link every issue the change addresses with `Closes #N`, and
  include the commands you ran and any residual risks.
- Do not force-push or rewrite shared history.
