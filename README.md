# Lean Scripture

<!-- facts
[![DOI](https://zenodo.org/badge/DOI/{{release.concept_doi}}.svg)](https://doi.org/{{release.concept_doi}})
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Lean {{toolchain.lean}}](https://img.shields.io/badge/Lean-{{toolchain.lean}}-informational.svg)](lean/lean-toolchain)
-->
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25168404.svg)](https://doi.org/10.5281/zenodo.25168404)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](LICENSE)
[![Lean v4.35.0](https://img.shields.io/badge/Lean-v4.35.0-informational.svg)](lean/lean-toolchain)
<!-- /facts -->

**A five-layer, axiom-audited Lean 4 formalization of scriptural and philosophical-logical traditions.**

Lean Scripture formalizes load-bearing structures of the Biblical, Talmudic, Judaic, Islamic, Vedic, Navya-Nyāya, Buddhist, Jain, Chinese, Christian, Stoic and Sikh traditions, and of one oral-combinatorial corpus (Ifá): versification and canon, grammars and recitation, transmission graphs and critical apparatus, deontic and legal reasoning, and the logics behind doctrinal arguments. The library is a strict five-layer dependency graph, and the axiom audit runs inside `lake build`.

> **Epistemic contract.** Lean's kernel certifies *derivability* (Γ ⊢ φ). It never certifies the truth of Γ.
>
> - Layers 0–3 contain no `sorry` and no custom axiom.
> - Every Layer-4 result either carries its premises in its type or depends on a premise registered in [`docs/PREMISES.md`](docs/PREMISES.md).
> - The library contains no `sorry` at all. A claim no derivation reaches enters as an explicit hypothesis, and the kernel certifies its logical status instead.
> - A metaprogram run during `lake build` fails the build on any violation.

<!-- facts
| Layer | Content | Modules |
|---|---|---|
| **L0** | Canon-parametric corpora, loci, certified versification alignments, SHA-256 content addressing | {{lean.per_layer.l0.modules}} |
| **L1** | Full OSHB morphology (Hebrew and Aramaic), Pāṇinian sandhi and a {{sutras.tripadi_all.n}}-sūtra tripādī, tajwīd, Yijing ℤ₂⁶, Ifá ℤ₂⁸, the Easter computus, the Hebrew calendar with *lo ADU*, the tabular Hijri calendar, gematria/abjad/isopsephy, Piṅgala's prosody, Sefer Yetzirah | {{lean.per_layer.l1.modules}} |
| **L2** | Rank-certified transmission graphs, weak and exact Menger corroboration ({{menger.certificates}} certificates on real isnād data, {{mis.kernel_checked}} on multi-sanad bundles), isnād defects, critical apparatus, the SBLGNT apparatus of John | {{lean.per_layer.l2.modules}} |
| **L3** | Horn chapters to automata, minimal supports and cuts, bounded derivations, fiqh, the Levitical state monad, Dung/Talmudic loops, CF2, kinyan, Mīmāṃsā deontics, bMDL and GbMDL with decidable cut-free sequent calculi, LPr⁺ and LKu⁺ with soundness and completeness | {{lean.per_layer.l3.modules}} |
| **L4** | Scott/Anderson modal metaphysics, Gödel's original inconsistency, the {{notes.modules}}-theory Benzmüller (2026) dataset with explicit premises, FDE and catuṣkoṭi, syādvāda, Navya-Nyāya, Mohist *móu*, Trinity, the syllogistic census, Dignāga's wheel of reasons, the Stoic indemonstrables, Jain predication, the Daxue, the Mūl Mantar, and comparative readings including the Japjī, Hammurabi, Euclid and the Yasna | {{lean.per_layer.l4.modules}} |

The current tree contains {{lean.lines}} lines of Mathlib-free Lean (toolchain `{{toolchain.lean}}`) across {{lean.modules.n}} registered modules, with {{lean.theorems}} named theorems and {{lean.examples}} kernel-checked examples; the audit covers {{lean.declarations}} declarations. {{shards.count.Words}} pinned corpus shards hold {{shards.units}} stored units with {{shards.distinct}} distinct addresses spanning the Hebrew Bible, the Greek New Testament, the Qurʾān, the Pāli canon, the Mishnah, Vedic and Purāṇic texts, the Confucian classics, Euclid’s opening sections, the Vulgate and the Book of Mormon. A Cubical Agda tree (`agda/`) restates the Navya-Nyāya modules and ports the Panday–Ghosh theorems. The library has exactly one registered axiom (`fiat_creation`, Gen 1:1) and {{ledger.sorry}} `sorry`s. Every number in this README is generated from [`data/evidence.json`](data/evidence.json) and the files beside it.
-->
| Layer | Content | Modules |
|---|---|---|
| **L0** | Canon-parametric corpora, loci, certified versification alignments, SHA-256 content addressing | 9 |
| **L1** | Full OSHB morphology (Hebrew and Aramaic), Pāṇinian sandhi and a 22-sūtra tripādī, tajwīd, Yijing ℤ₂⁶, Ifá ℤ₂⁸, the Easter computus, the Hebrew calendar with *lo ADU*, the tabular Hijri calendar, gematria/abjad/isopsephy, Piṅgala's prosody, Sefer Yetzirah | 22 |
| **L2** | Rank-certified transmission graphs, weak and exact Menger corroboration (33 certificates on real isnād data, 400 on multi-sanad bundles), isnād defects, critical apparatus, the SBLGNT apparatus of John | 9 |
| **L3** | Horn chapters to automata, minimal supports and cuts, bounded derivations, fiqh, the Levitical state monad, Dung/Talmudic loops, CF2, kinyan, Mīmāṃsā deontics, bMDL and GbMDL with decidable cut-free sequent calculi, LPr⁺ and LKu⁺ with soundness and completeness | 85 |
| **L4** | Scott/Anderson modal metaphysics, Gödel's original inconsistency, the 30-theory Benzmüller (2026) dataset with explicit premises, FDE and catuṣkoṭi, syādvāda, Navya-Nyāya, Mohist *móu*, Trinity, the syllogistic census, Dignāga's wheel of reasons, the Stoic indemonstrables, Jain predication, the Daxue, the Mūl Mantar, and comparative readings including the Japjī, Hammurabi, Euclid and the Yasna | 68 |

The current tree contains 91,559 lines of Mathlib-free Lean (toolchain `v4.35.0`) across 193 registered modules, with 4,287 named theorems and 81 kernel-checked examples; the audit covers 22,298 declarations. Twenty-six pinned corpus shards hold 96,596 stored units with 96,593 distinct addresses spanning the Hebrew Bible, the Greek New Testament, the Qurʾān, the Pāli canon, the Mishnah, Vedic and Purāṇic texts, the Confucian classics, Euclid’s opening sections, the Vulgate and the Book of Mormon. A Cubical Agda tree (`agda/`) restates the Navya-Nyāya modules and ports the Panday–Ghosh theorems. The library has exactly one registered axiom (`fiat_creation`, Gen 1:1) and 0 `sorry`s. Every number in this README is generated from [`data/evidence.json`](data/evidence.json) and the files beside it.
<!-- /facts -->

## Which premises matter?

Open the [offline explorer](docs/readings.html) locally with the [reading guide](docs/READINGS.md). Start with the Japjī. The paired readings reveal what happens when an analogy loses the distinction between cloth, body and understanding. Or try the witnesses in Deuteronomy. Removing one witness at a time leaves the threshold intact. Removing any two blocks it. Or start with an undertone followed by speaking aloud and compare the two readings of Yasna 19.6.

The [Lean proofs](lean/Scripture/Core/Logic/Support.lean) explain when a combination suffices and why a removal blocks the conclusion. The [audit notes](docs/READINGS_AUDIT.md) give concrete counterexamples, the checks that caught them and the limits of the interpretation.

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

[`docs/README.md`](docs/README.md) lists the full verification sequence that CI runs.

## Highlights

Each claim below links to its declaration through [`docs/FORMALIZATION_MAP.md`](docs/FORMALIZATION_MAP.md).

<!-- facts
- **Psalms MT↔LXX** as a certified partial bijection: {{dom.psalms.aligned}} of the {{dom.psalms.total}} psalms align one-to-one. Merges and splits are refused.
- **OSHB morphology**: `parse (print m) = some m` for every tag, Hebrew and Aramaic; the parser round-trips all {{dom.oshb.codes}} codes of the Westminster Leningrad Codex.
- **Pāṇini 6.1**: the {{sutras.sandhi.words}} vowel-sandhi sūtras with *apavāda* priority. The system is total and terminating (a kernel-checked table of all {{dom.sandhi.junctions}} vowel junctions), with hiatus-free normal forms.
- **Pāṇini 8.3–8.4 and accent**: ṇatva, contact assimilation and the *śāt* exception in sūtra order, with general lemmas (ṇatva never touches the pada end; one udātta per pada).
- **Ḥadīth corroboration**: weak Menger duality, and exact certificates from a verified cut checker. A shared narrator caps corroboration at one however many chains are counted; the whole Muhaddithat corpus corroborates at {{corpus_flow.corroboration}} by a checked flow decomposition.
- **SBLGNT apparatus**: all {{apparatus.john.units}} variation units of John as generated Lean data, with per-edition agreement decided by the kernel.
- **Horn legal chapters** collapse to deterministic automata, and their verdicts do not depend on the order of the facts.
- **Talmudic disputes**: odd loops have no stable resolution, even loops have two, and time-stamped disputes have exactly one. CF2 gives the odd loop three, and over all {{dom.af.frameworks}} three-argument frameworks it is never empty and contains every stable extension.
- **Kinyan** (Mishnah Kiddushin 1:3–5): the R. Meir/Sages dispute occupies exactly the cells the text names; *agav* is monotone.
- **Śyena controversy**: inconsistent in SDL with factual detachment, consistent in dyadic preference semantics. **bMDL** (S4 + three Mīmāṃsā axioms) as a deep embedding, sound for finite m-models.
- **GbMDL**: the bMDL sequent calculus is sound, complete and decidable; cut is admissible; finite model property with 4^n worlds. **LPr⁺ and LKu⁺**, the Prābhākara and Kumārila deontic logics, are sound and complete end to end.
- **Scott's ontological argument** in KB, together with modal collapse. **Anderson's emendation** keeps necessary existence and admits a model with contingency. **Gödel's original axioms** are inconsistent, proved with no axioms in plain K.
- **FDE and catuṣkoṭi**: the emptiness of emptiness is satisfiable. Priest's fifth value collapses only at the designation level, not at the level of consequence. This corrects the design brief.
- **Syādvāda**: exactly seven predications, and they are *not* truth-functional.
- **Navya-Nyāya**: delimited absence and coextension without identity, both kept out of proof-irrelevant `Prop`. A Cubical Agda bridge proves equal-by-univalence encodings and a frame whose self-identity is not a proposition.
- **Benzmüller (2026) dataset**: {{notes.modules}} theories and {{notes.theorems}} theorems ported with all {{notes.axioms}} axioms turned into explicit hypotheses; the authors' {{notes.parse_examples}} parse-agreement checks pass.
- **Panday–Ghosh port**: the fifteen theorems of arXiv:2605.12548 in Cubical Agda; six fail as stated and get counterexamples and corrected versions.
- **Gate 4 logs**: {{gate4.candidates.n}} hand-written candidates ({{gate4.accepted.n}} accepted, {{gate4.rejected.n}} rejected, each for a distinct reason), {{llm.candidates.n}} blind language-model proposals ({{llm.accepted.n}} accepted), and {{loop.rounds}} iterated rounds in which the model sees the gate's verdicts.
-->
- **Psalms MT↔LXX** as a certified partial bijection: 144 of the 150 psalms align one-to-one. Merges and splits are refused.
- **OSHB morphology**: `parse (print m) = some m` for every tag, Hebrew and Aramaic; the parser round-trips all 3,464 codes of the Westminster Leningrad Codex.
- **Pāṇini 6.1**: the five vowel-sandhi sūtras with *apavāda* priority. The system is total and terminating (a kernel-checked table of all 144 vowel junctions), with hiatus-free normal forms.
- **Pāṇini 8.3–8.4 and accent**: ṇatva, contact assimilation and the *śāt* exception in sūtra order, with general lemmas (ṇatva never touches the pada end; one udātta per pada).
- **Ḥadīth corroboration**: weak Menger duality, and exact certificates from a verified cut checker. A shared narrator caps corroboration at one however many chains are counted; the whole Muhaddithat corpus corroborates at 13 by a checked flow decomposition.
- **SBLGNT apparatus**: all 773 variation units of John as generated Lean data, with per-edition agreement decided by the kernel.
- **Horn legal chapters** collapse to deterministic automata, and their verdicts do not depend on the order of the facts.
- **Talmudic disputes**: odd loops have no stable resolution, even loops have two, and time-stamped disputes have exactly one. CF2 gives the odd loop three, and over all 512 three-argument frameworks it is never empty and contains every stable extension.
- **Kinyan** (Mishnah Kiddushin 1:3–5): the R. Meir/Sages dispute occupies exactly the cells the text names; *agav* is monotone.
- **Śyena controversy**: inconsistent in SDL with factual detachment, consistent in dyadic preference semantics. **bMDL** (S4 + three Mīmāṃsā axioms) as a deep embedding, sound for finite m-models.
- **GbMDL**: the bMDL sequent calculus is sound, complete and decidable; cut is admissible; finite model property with 4^n worlds. **LPr⁺ and LKu⁺**, the Prābhākara and Kumārila deontic logics, are sound and complete end to end.
- **Scott's ontological argument** in KB, together with modal collapse. **Anderson's emendation** keeps necessary existence and admits a model with contingency. **Gödel's original axioms** are inconsistent, proved with no axioms in plain K.
- **FDE and catuṣkoṭi**: the emptiness of emptiness is satisfiable. Priest's fifth value collapses only at the designation level, not at the level of consequence. This corrects the design brief.
- **Syādvāda**: exactly seven predications, and they are *not* truth-functional.
- **Navya-Nyāya**: delimited absence and coextension without identity, both kept out of proof-irrelevant `Prop`. A Cubical Agda bridge proves equal-by-univalence encodings and a frame whose self-identity is not a proposition.
- **Benzmüller (2026) dataset**: 30 theories and 294 theorems ported with all 159 axioms turned into explicit hypotheses; the authors' 399 parse-agreement checks pass.
- **Panday–Ghosh port**: the fifteen theorems of arXiv:2605.12548 in Cubical Agda; six fail as stated and get counterexamples and corrected versions.
- **Gate 4 logs**: 14 hand-written candidates (6 accepted, 8 rejected, each for a distinct reason), 10 blind language-model proposals (8 accepted), and 9 iterated rounds in which the model sees the gate's verdicts.
<!-- /facts -->

## Statistics and figures

`lean/Reports/Stats.lean` and `lean/Reports/Export.lean` print, from inside Lean:

- per-declaration statistics: kind, axioms, sharing-aware proof sizes;
- evaluations of the formal definitions: the psalm map, hexagram dynamics, sandhi junctions, a census of all three-argument attack relations, syādvāda pairs, and the validity of ten inference forms in five logics.

`scripts/figures.py` draws the publication figures, which appear in the statistics section of the paper.

```bash
uv run --locked python scripts/stats.py            # needs a built lean/ package
```

```bash
uv run --locked --extra dev python scripts/figures.py
```

## Paper

The paper's sources are in [`docs/manuscript/`](docs/manuscript/), and the [docxology/template](https://github.com/docxology/template) pipeline renders them; every number in the paper is injected from generated data. [`docs/README.md`](docs/README.md#manuscript-rendering) gives the render and validation commands. The rendered PDF of each release is attached to its [GitHub release](https://github.com/docxology/Lean_Scripture/releases) and archived on Zenodo.

## Citation

<!-- facts
Every release is archived on Zenodo. Cite the concept DOI [{{release.concept_doi}}](https://doi.org/{{release.concept_doi}}) for the project as a whole, or the version DOI [{{release.version_doi}}](https://doi.org/{{release.version_doi}}) for release {{release.version}}. See the [archived citation](docs/releases/v0.3.0/CITATION.cff) for that release. For the [unreleased code](CITATION.cff), include the commit you used.

```bibtex
@software{friedman_lean_scripture,
  author    = {Friedman, Daniel Ari},
  title     = {Lean Scripture: A Five-Layer, Axiom-Audited Lean 4 Formalization of Scriptural and Philosophical-Logical Traditions},
  version   = "{{release.version}}",
  publisher = {Zenodo},
  doi       = "{{release.version_doi}}",
  url       = {https://doi.org/{{release.version_doi}}}
}
```
-->
Every release is archived on Zenodo. Cite the concept DOI [10.5281/zenodo.25168404](https://doi.org/10.5281/zenodo.25168404) for the project as a whole, or the version DOI [10.5281/zenodo.25168405](https://doi.org/10.5281/zenodo.25168405) for release 0.3.0. See the [archived citation](docs/releases/v0.3.0/CITATION.cff) for that release. For the [unreleased code](CITATION.cff), include the commit you used.

```bibtex
@software{friedman_lean_scripture,
  author    = {Friedman, Daniel Ari},
  title     = {Lean Scripture: A Five-Layer, Axiom-Audited Lean 4 Formalization of Scriptural and Philosophical-Logical Traditions},
  version   = "0.3.0",
  publisher = {Zenodo},
  doi       = "10.5281/zenodo.25168405",
  url       = {https://doi.org/10.5281/zenodo.25168405}
}
```
<!-- /facts -->

## Contributing and security

Contributions are welcome: start with [`CONTRIBUTING.md`](CONTRIBUTING.md), which
lists the build, test and regeneration commands and the layer/axiom invariants.
Report vulnerabilities privately through the channel in [`SECURITY.md`](SECURITY.md);
please do not open a public issue for a security problem.

## License

The Lean library, the Python orchestration, the Agda bridge and the paper's sources are licensed under the [Apache License 2.0](LICENSE).

The third-party texts and data under `data/` keep their own licenses, which a notice next to each dataset records. [`NOTICE.md`](NOTICE.md) indexes them. In particular, four GRETIL-derived corpus shards are CC BY-NC-SA 4.0, so they and any work that incorporates them are non-commercial. The Muhaddithat Networks dataset states no license, so the repository commits only identifiers and certificates derived from it, never its records.

## Map

| Path | Role |
|---|---|
| [`lean/`](lean/) | Lake package `Scripture` (`lean/README.md`) |
| [`agda/`](agda/) | Cubical Agda bridge and the Panday–Ghosh port |
| [`docs/README.md`](docs/README.md) | Documentation hub and end-to-end verification |
| [`docs/FINDINGS.md`](docs/FINDINGS.md) | What is formally established, by tradition |
| [`docs/PREMISES.md`](docs/PREMISES.md) | Premise registry (Layer 4) |
| [`docs/AXIOM_LEDGER.md`](docs/AXIOM_LEDGER.md) | Kernel-generated axiom ledger |
| [`docs/FORMALIZATION_MAP.md`](docs/FORMALIZATION_MAP.md) | Claim → declaration with `file:line` |
| [`docs/CITATION_AUDIT.md`](docs/CITATION_AUDIT.md) | Audit of the design brief's citations |
| [`docs/manuscript/`](docs/manuscript/) | The paper's sources |
| [`data/`](data/) | Corpus snapshots and shards, evidence, statistics, domain facts |
| [`src/`](src/), [`scripts/`](scripts/), [`tests/`](tests/) | Python orchestration (no theorem content) |
| [`CHANGELOG.md`](CHANGELOG.md), [`TODO.md`](TODO.md), [`SHIP.md`](SHIP.md), [`AGENTS.md`](AGENTS.md) | Release history, roadmap, packaging, agent notes |

## Related

- [docxology/template](https://github.com/docxology/template): the research-template pipeline that renders and validates the paper.
- Zenodo: every archived release, with the rendered paper and the source at its tag (see [Citation](#citation)).
- Author: Daniel Ari Friedman, [ORCID 0000-0001-6232-9096](https://orcid.org/0000-0001-6232-9096), Active Inference Institute.
