# Lean_Scripture

A Lean 4 formalization of load-bearing structures in twelve scriptural and philosophical-logical traditions, plus one oral-combinatorial corpus:

- Biblical
- Talmudic
- Judaic
- Islamic
- Vedic: Pāṇinian grammar and Mīmāṃsā
- Navya-Nyāya
- Buddhist
- Jain
- Chinese
- Christian
- Stoic
- Sikh
- Ifá (oral-combinatorial corpus)

The work is organized as a strict **five-layer** dependency graph, and the axiom audit runs inside `lake build`.

> **Epistemic contract.** Lean's kernel certifies *derivability* (Γ ⊢ φ). It never certifies the truth of Γ.
>
> - Layers 0–3 contain no `sorry` and no custom axiom.
> - Every Layer-4 result either carries its premises in its type or depends on a premise registered in [`docs/PREMISES.md`](docs/PREMISES.md).
> - A metaprogram run during `lake build` fails the build on any violation.

| Layer | Content | Modules |
|---|---|---|
| **L0** | Canon-parametric corpora, loci, certified versification alignments, SHA-256 content addressing | 9 |
| **L1** | Full OSHB morphology (Hebrew and Aramaic), Pāṇinian sandhi and a 22-sūtra tripādī, tajwīd, Yijing ℤ₂⁶, Ifá ℤ₂⁸, the Easter computus, the Hebrew calendar with *lo ADU*, the tabular Hijri calendar, gematria/abjad/isopsephy, Piṅgala's prosody, Sefer Yetzirah | 22 |
| **L2** | Rank-certified transmission graphs, weak and exact Menger corroboration (33 certificates on real isnād data, 400 on multi-sanad bundles), isnād defects, critical apparatus, SBLGNT apparatus of John | 9 |
| **L3** | Horn chapters to automata, fiqh, Levitical state monad, Dung/Talmudic loops, CF2, kinyan, Mīmāṃsā deontics, bMDL and GbMDL with decidable cut-free sequent calculi, the Lindenbaum lemma and canonical-frame foundations for LKu⁺ | 20 |
| **L4** | Scott/Anderson modal metaphysics, Gödel's original inconsistency, the 30-theory Benzmüller (2026) dataset with explicit premises, FDE and catuṣkoṭi, syādvāda, Navya-Nyāya, Mohist *móu*, Trinity, the syllogistic census, Dignāga's wheel of reasons, the Stoic indemonstrables, Jain predication, the Daxue, the Mūl Mantar | 53 |

The release contains 29,920 lines of Mathlib-free Lean (toolchain `v4.35.0`) across 113 registered modules, with 1,441 named theorems and 81 kernel-checked examples. The audit covers 15,057 declarations. Twenty-three pinned corpus shards hold 96,267 content-addressed units spanning the Hebrew Bible, the Greek New Testament, the Qurʾān, the Pāli canon, the Mishnah, Vedic and Purāṇic texts, the Confucian classics, the Vulgate and the Book of Mormon; a Cubical Agda tree (`agda/`) restates the Navya-Nyāya modules and ports the Panday–Ghosh theorems. The repository has exactly one registered axiom (`fiat_creation`, Gen 1:1) and exactly one tracked `sorry` (`revelation_22_20`), as the design brief prescribes. Every number above is measured in [`data/evidence.json`](data/evidence.json).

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

```bash
uv run --locked --extra dev python scripts/corpora.py fetch && uv run --locked --extra dev python scripts/corpora.py check   # pinned shards
```

```bash
uv run --locked --extra dev python scripts/gate4_log.py --check   # Gate 4 proposal–verification log
```

```bash
python3 scripts/agda_check.py --agda /path/to/agda --cubical /path/to/cubical   # Cubical Agda bridge
```

## Highlights

Each claim below links to its declaration through [`docs/FORMALIZATION_MAP.md`](docs/FORMALIZATION_MAP.md).

- **Psalms MT↔LXX** as a certified partial bijection: 144 of the 150 psalms align one-to-one. Merges and splits are refused.
- **OSHB morphology**: `parse (print m) = some m` for every tag, Hebrew and Aramaic; the parser round-trips all 3,464 codes of the Westminster Leningrad Codex.
- **Pāṇini 6.1**: the five vowel-sandhi sūtras with *apavāda* priority. The system is total and terminating (a kernel-checked table of all 144 vowel junctions), with hiatus-free normal forms.
- **Pāṇini 8.3–8.4 and accent**: ṇatva, contact assimilation and the *śāt* exception in sūtra order, with general lemmas (ṇatva never touches the pada end; one udātta per pada).
- **Ḥadīth corroboration**: weak Menger duality, and exact certificates from a verified cut checker. A shared narrator caps corroboration at 1 however many chains are counted.
- **SBLGNT apparatus**: all 773 variation units of John as generated Lean data, with per-edition agreement decided by the kernel.
- **Horn legal chapters** collapse to deterministic automata, and their verdicts do not depend on the order of the facts.
- **Talmudic disputes**: odd loops have no stable resolution, even loops have two, and time-stamped disputes have exactly one. CF2 gives the odd loop three, and over all 512 three-argument frameworks it is never empty and contains every stable extension.
- **Kinyan** (Mishnah Kiddushin 1:3–5): the R. Meir/Sages dispute occupies exactly the cells the text names; *agav* is monotone.
- **Śyena controversy**: inconsistent in SDL with factual detachment, consistent in dyadic preference semantics. **bMDL** (S4 + three Mīmāṃsā axioms) as a deep embedding, sound for finite m-models.
- **Scott's ontological argument** in KB, together with modal collapse. **Anderson's emendation** keeps necessary existence and admits a model with contingency. **Gödel's original axioms** are inconsistent, proved with no axioms in plain K.
- **FDE and catuṣkoṭi**: the emptiness of emptiness is satisfiable. Priest's fifth value collapses only at the designation level, not at the level of consequence. This corrects the design brief.
- **Syādvāda**: exactly seven predications, and they are *not* truth-functional.
- **Navya-Nyāya**: delimited absence and coextension without identity, both kept out of proof-irrelevant `Prop`. A Cubical Agda bridge proves equal-by-univalence encodings and a frame whose self-identity is not a proposition.
- **Gate 4 logs**: 14 hand-written candidates (6 accepted, 8 rejected, each for a distinct reason) and 10 blind language-model proposals (8 accepted; one type error, one misquotation caught).
- **Benzmüller (2026) dataset**: 30 theories and 294 theorems ported with all 159 axioms turned into explicit hypotheses; the authors' 399 parse-agreement checks pass.
- **GbMDL**: the bMDL sequent calculus is sound, complete and decidable; cut is admissible; finite model property with 4^n worlds.
- **Panday–Ghosh port**: 15 theorems of arXiv:2605.12548 in Cubical Agda; six fail as stated and get counterexamples and corrected versions.

## Statistics and figures

`lean/Reports/Stats.lean` and `lean/Reports/Export.lean` print, from inside Lean:

- per-declaration statistics: kind, axioms, sharing-aware proof sizes;
- evaluations of the formal definitions: the psalm map, hexagram dynamics, sandhi junctions, a census of all 512 three-argument attack relations, syādvāda pairs, and the validity of ten inference forms in five logics.

`scripts/figures.py` draws the publication figures, which appear in the statistics section of the paper.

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
