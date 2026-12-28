# Scope, corrections and future work {#sec:limits}

## What the theorems do not claim

- **Truth.** No theorem certifies a historical, metaphysical or theological claim. Layer 4 certifies $\Gamma \vdash \varphi$ for the stated Γ, and in places the satisfiability of Γ.
- **Coverage.** Every tradition module is a *fragment* chosen because it carries structural weight:
  - {{sutras.total.words}} sūtras, not the *Aṣṭādhyāyī*;
  - one nūn-sākinah rule family, not all of tajwīd;
  - two witness-level variation units and the SBLGNT's own apparatus, not NA28;
  - one prayer chapter and one purity automaton, not fiqh.

  The engines are generic, so extending a module adds data and instances rather than new logic.
- **Interpretation.** A separator isolates a logical difference after a choice of vocabulary, starting facts and rules. Missing evidence does not license a negative assertion. The subset counts depend on the encoding and cannot measure the plausibility of an interpretation. The historical legal table uses the distinctions of one translation. The deliberately relaxed and strengthened controls serve as tests of the model.
- **Data.** Theorems about manuscripts and narrators are claims about the encoded witness lists and date tables. They are only as good as those lists, which sit in one auditable place per module. The isnād fan-out below Yaḥyā b. Saʿīd is illustrative.
- **Trusted base.** Besides Lean's kernel, the trusted base includes the compiler for the `@[implemented_by]` lookup (re-checked at run time on the sample), for `#guard_msgs` evaluations of the SHA-256 test vectors, and for the shard checker. `verify_sound` is a kernel theorem about the checker, but running it over megabytes of data is compiled evaluation. The Agda bridge adds Agda's own checker, and its correspondence to the Lean definitions is written by hand, not translated mechanically.
- **Navya-Nyāya.** Keeping intensional structure in `Type` blocks proof-irrelevant collapse. The Cubical Agda bridge supplies univalent transport and a non-propositional identity of frames, but it restates our structures; it does not port the signature theorems of @panday2026cubical.

## Corrections the citation audit made to the design brief

The brief behind this project is itself a sacred-text-adjacent artifact, so it got the same provenance treatment as everything else. We checked all {{citations.items}} of its citations (`docs/CITATION_AUDIT.md`; Supplement S02):

- **All {{citations.items}} sources exist.** {{citations.verified}} are cited correctly and {{citations.partial}} have an error: a wrong title, year, venue, author list or editor role, or two sources merged into one.
- **Mislabeled citation.** The arXiv paper cited for "quantum-contextual Syādvāda" is a Bohr-complementarity paper that is only inspired by Jain logic. The directly relevant paper is @ghose2025saptabhangi.
- **Wrong attributions.** The Mīmāṃsā papers have author lists different from those the brief gives [@vanberkel2023deontic; @ciabattoni2025betternot]. Schang's paper is from 2013, not 2022 [@schang2013onevalued].
- **Substantive error.** The brief states that Priest's fifth value "maps onto an existing corner". That holds at the designation level only and fails for the consequence relation (see *Non-classical logics and doctrinal kernels*).
- **Rhetorical overreach.** The brief speaks of making the premise set "mathematically impossible to hide". What the library delivers is narrower and checkable: hiding a premise fails the build or the candidate gate.

## Roadmap status: what is delivered, and what access still blocks

The design brief's roadmap is worked through, and its two formerly access-blocked items, the LKu/LPr paper and Multi-IsnadSet, are obtained and formalized. What remains is open by design, not by access.

| Item | Delivered | Not delivered, and why |
|---|---|---|
| Corpora | Pinned shards include Pāli selections, Mishnah tractates, the Japjī, Euclid and Johns’s Hammurabi. CI rebuilds and verifies them (`verify_sound`). | The Kanseki Repository's texts state no license; GRETIL and CText themselves are unreachable |
| Calendars and numerals | Easter (Gregorian, Julian, Gauss), Hillel II's calendar with month lengths and liturgical indexing, the tabular Hijri calendar on one day axis with scheme comparisons; gematria, *abjad* and isopsephy under one law; Piṅgala's prosody with saṅkhyā and *adhvan* | Observed calendars — no pinned observational dataset certifies one |
| Grammar | {{sutras.tripadi_all.n}} tripādī sūtras including compound ṇatva, optional rules and the vārttika making 8.4.45 obligatory; word-internal sandhi (ṣatva, ṇatva, dvandva coalescence); all 27 Hebrew and 26 Aramaic stems, round-tripping every code of the codex | Rules 8.3.60–63 and accent, pending a licensed accented pāṭha |
| Transmission | The exact Menger cut checker; {{menger.certificates}} kernel-checked certificates on a real isnād dataset; the kernel-certified whole-corpus corroboration; Multi-IsnadSet per-hadith certificates ({{mis.bundles}} bundles, {{mis.kernel_checked}} kernel-checked); the SBLGNT apparatus of John, with its citation rule now sourced | — |
| Law | CF2 census, kinyan, deep embedding of bMDL, the GbMDL decision procedure and rank-zero cut elimination, and completeness for LPr⁺ and LKu⁺. | A uniform syntactic reduction for the remaining shapes in GbMDL. |
| Comparative readings | Matched inputs, minimal separators, arbitrary-input clause tests and countermodels. | The choice of atom meanings and the adequacy of a translation remain matters of interpretation. |
| Doctrine | Gödel's original inconsistency, axiom-free; the {{notes.modules}}-theory dataset of @benzmuller2026lean with every premise a hypothesis; the Cubical Agda bridge and the Panday–Ghosh port; standpoint-indexed connectives for compound *bhaṅga*s; Anselm's argument reduced to one premise; the premises of the First Way and the kalām separated | The soundness and faithfulness theorems of @panday2026cubical, which refer to undefined semantics |
| Gate 4 | A hand-written log of {{gate4.candidates.n}} candidates and a blind run of {{llm.candidates.n}} language-model proposals; iterated loops in which the model sees the gate's verdicts, with the trajectory and settling rate plotted | — |

: Roadmap status.

### What remains in syntactic cut elimination

Semantic admissibility and a terminating syntactic transformation are different claims. The GbMDL development proves the former. The latter requires a decrease that can be followed through the shape of the derivation. Rank zero has such a proof on the reified derivations. At higher ranks, the question is whether a reduction can meet the conditions on every remaining branch.

The modules separate these obligations. `GbMDLFullElim` isolates the residual step. `GbMDLDeepUseFold` and `GbMDLCutRoot` address the fold and the cut root. `GbMDLBranchBound` bounds the branches, while `GbMDLFailRows` examines failures of transport. The final criterion in `GbMDLEssRows`, `GbMDLFoldConstr` and `GbMDLCandList` still calls for a uniform reduction respecting the tail and sibling conditions. Deciding a bounded instance does not supply that uniform construction.

## Availability

The Lean library, the corpus pipeline, the Python orchestration and this paper's sources are public under the Apache License 2.0. Third-party texts and data keep their own licenses, recorded in a notice next to each dataset and indexed in the repository's `NOTICE.md`; four GRETIL-derived corpus shards are CC BY-NC-SA 4.0 and therefore non-commercial. The Zenodo identifiers below refer to archived releases. The comparative experiments and manuscript revisions reported here are part of the subsequent repository snapshot.

| Record | Identifier |
| --- | --- |
| Source repository | <{{release.repository}}> |
| Zenodo, every release (concept DOI) | [{{release.concept_doi}}](https://doi.org/{{release.concept_doi}}) |
| Zenodo, archived paper and source at the last published tag | [{{release.version_doi}}](https://doi.org/{{release.version_doi}}) |

: Repository and archival records.
