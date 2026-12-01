# Lean_Scripture

A Lean 4 formalization of load-bearing structures in eight scriptural and philosophical-logical traditions, plus one oral-combinatorial corpus:

- Biblical
- Talmudic
- Islamic
- Vedic: Pāṇinian grammar and Mīmāṃsā
- Navya-Nyāya
- Buddhist
- Jain
- Chinese
- Ifá (oral-combinatorial corpus)

The work is organized as a strict **five-layer** dependency graph, and the axiom audit runs inside `lake build`.

> **Epistemic contract.** Lean's kernel certifies *derivability* (Γ ⊢ φ). It never certifies the truth of Γ.
>
> - Layers 0–3 contain no `sorry` and no custom axiom.
> - Every Layer-4 result either carries its premises in its type or depends on a premise registered in [`docs/PREMISES.md`](docs/PREMISES.md).
> - A metaprogram run during `lake build` fails the build on any violation.

| Layer | Content | Modules |
|---|---|---|
| **L0** | Canon-parametric corpora, loci, certified versification alignments, SHA-256 content addressing | 8 |
| **L1** | OSHB morphology, Pāṇinian sandhi, tajwīd, Yijing ℤ₂⁶, Ifá ℤ₂⁸ | 5 |
| **L2** | Rank-certified transmission graphs, weak Menger corroboration, isnād defects, critical apparatus | 4 |
| **L3** | Horn chapters to automata, fiqh, Levitical state monad, Dung/Talmudic loops, Mīmāṃsā deontics | 7 |
| **L4** | Scott/Anderson modal metaphysics, FDE and catuṣkoṭi, syādvāda, Navya-Nyāya, Mohist *móu*, Trinity | 13 |

The release contains 5,077 lines of Mathlib-free Lean (toolchain `v4.35.0`), with 253 named theorems and 32 kernel-checked examples. The audit covers 4,397 declarations. The repository has exactly one registered axiom (`fiat_creation`, Gen 1:1) and exactly one tracked `sorry` (`revelation_22_20`), as the design brief prescribes. Every number above is measured in [`data/evidence.json`](data/evidence.json).

## Quick start

```bash
cd lean && lake build            # compiles every layer and runs Gates 0, 2, 3
```

```bash
uv run --locked python scripts/ingest.py --check          # Gate 1: deterministic corpus
```

```bash
uv run --locked python scripts/check_layers.py            # layer DAG + PREMISES.md sync
```

```bash
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

```bash
uv run --locked python scripts/check_candidate.py tests/fixtures/GoodCandidate.lean   # Gate 4
```

```bash
cd lean && lake exe scripture-lookup verify ../data/corpus/sample.bin   # Lean SHA-256 vs Python
```

## Highlights

Each claim below links to its declaration through [`docs/FORMALIZATION_MAP.md`](docs/FORMALIZATION_MAP.md).

- **Psalms MT↔LXX** as a certified partial bijection: 144 of the 150 psalms align one-to-one. Merges and splits are refused.
- **OSHB morphology**: `parse (print m) = some m` for every tag.
- **Pāṇini 6.1**: the five vowel-sandhi sūtras with *apavāda* priority. The system is total and terminating (a kernel-checked table of all 144 vowel junctions), with hiatus-free normal forms.
- **Ḥadīth corroboration**: weak Menger duality. A shared narrator caps corroboration at 1 however many chains are counted.
- **Horn legal chapters** collapse to deterministic automata, and their verdicts do not depend on the order of the facts.
- **Talmudic disputes**: odd loops have no resolution, even loops have two, and time-stamped disputes have exactly one.
- **Śyena controversy**: inconsistent in SDL with factual detachment, consistent in dyadic preference semantics.
- **Scott's ontological argument** in KB, together with modal collapse. **Anderson's emendation** keeps necessary existence and admits a model with contingency.
- **FDE and catuṣkoṭi**: the emptiness of emptiness is satisfiable. Priest's fifth value collapses only at the designation level, not at the level of consequence. This corrects the design brief.
- **Syādvāda**: exactly seven predications, and they are *not* truth-functional.
- **Navya-Nyāya**: delimited absence and coextension without identity, both kept out of proof-irrelevant `Prop`.

## Statistics and figures

`lean/Reports/Stats.lean` and `lean/Reports/Export.lean` print, from inside Lean:

- per-declaration statistics: kind, axioms, sharing-aware proof sizes;
- evaluations of the formal definitions: the psalm map, hexagram dynamics, sandhi junctions, a census of all 512 three-argument attack relations, syādvāda pairs, and the validity of ten inference forms in five logics.

`scripts/stats.py` aggregates them into [`data/stats/`](data/stats/). `scripts/figures.py` draws ten figures, which appear in the statistics section of the paper.

```bash
uv run --locked python scripts/stats.py            # needs a built lean/ package
```

```bash
uv run --locked --extra dev python scripts/figures.py
```

## Manuscript

The paper's sources are in [`docs/manuscript/`](docs/manuscript/), and the [docxology/template](https://github.com/docxology/template) pipeline renders them. See [`docs/README.md`](docs/README.md#manuscript-rendering) for the render and validation commands.

## Map

| Path | Role |
|---|---|
| [`lean/`](lean/) | Lake package `Scripture` (`lean/README.md`) |
| [`docs/README.md`](docs/README.md) | Documentation hub and end-to-end verification |
| [`docs/PREMISES.md`](docs/PREMISES.md) | Premise registry (Layer 4) |
| [`docs/AXIOM_LEDGER.md`](docs/AXIOM_LEDGER.md) | Kernel-generated axiom ledger |
| [`docs/FORMALIZATION_MAP.md`](docs/FORMALIZATION_MAP.md) | Claim → declaration with `file:line` |
| [`docs/CITATION_AUDIT.md`](docs/CITATION_AUDIT.md) | Audit of the design brief's 28 citations |
| [`data/`](data/) | Public-domain sample snapshot, packed corpus, evidence, domain facts |
| [`src/`](src/), [`scripts/`](scripts/), [`tests/`](tests/) | Python orchestration (no theorem content) |
| [`SHIP.md`](SHIP.md), [`TODO.md`](TODO.md), [`AGENTS.md`](AGENTS.md) | Packaging, roadmap, agent notes |

Licence: Apache-2.0.
