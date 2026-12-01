# Scope, corrections and future work {#sec:limits}

## What is not claimed

- **Truth.** No theorem certifies a historical, metaphysical or theological claim. Layer 4 certifies $\Gamma \vdash \varphi$ for the stated Γ, and in places the satisfiability of Γ.
- **Coverage.** Every tradition module is a *fragment* chosen because it carries structural weight:
  - five sūtras, not the *Aṣṭādhyāyī*;
  - one nūn-sākinah rule family, not all of tajwīd;
  - two apparatus units, not NA28;
  - one prayer chapter and one purity automaton, not fiqh.

  The engines are generic, so extending a module adds data and instances rather than new logic.
- **Data.** Theorems about manuscripts and narrators are claims about the encoded witness lists and date tables. They are only as good as those lists, which sit in one auditable place per module. The isnād fan-out below Yaḥyā b. Saʿīd is illustrative.
- **Trusted base.** Besides Lean's kernel, the trusted base includes the compiler for the `@[implemented_by]` lookup (re-checked at run time on the sample) and for `#guard_msgs` evaluations of the SHA-256 test vectors. These are evaluations, not kernel proofs.
- **Navya-Nyāya.** Keeping intensional structure in `Type` blocks proof-irrelevant collapse, but it is not the cubical semantics of @panday2026cubical. An export bridge to Cubical Agda for their signature theorems is future work.

## Corrections to the design brief

The brief behind this project is itself a sacred-text-adjacent artefact, so it got the same provenance treatment as everything else. We checked all 28 of its citations (`docs/CITATION_AUDIT.md`; Supplement S02):

- **All 28 sources exist.** 18 are cited correctly and 10 have an error: a wrong title, year, venue, author list or editor role, or two sources merged into one.
- **Mislabelled citation.** The arXiv paper cited for "quantum-contextual Syādvāda" is a Bohr-complementarity paper that is only inspired by Jain logic. The directly relevant paper is @ghose2025saptabhangi.
- **Wrong attributions.** The Mīmāṃsā papers have author lists different from those the brief gives [@vanberkel2023deontic; @ciabattoni2025betternot]. Schang's paper is from 2013, not 2022 [@schang2013onevalued].
- **Substantive error.** The brief states that Priest's fifth value "maps onto an existing corner". That holds at the designation level only and fails for the consequence relation (see *Non-classical logics and doctrinal kernels*).
- **Rhetorical overreach.** The brief speaks of making the premise set "mathematically impossible to hide". What the library delivers is narrower and checkable: hiding a premise fails the build or the candidate gate.

## Roadmap

1. **Corpora.** Pinned snapshots of OSHB, SBLGNT, Sefaria, Tanzil, GRETIL, SuttaCentral and CText through the existing ingester, with sharded blobs and per-shard metadata stubs.
2. **Grammar.** Further *Aṣṭādhyāyī* sections (internal sandhi, retroflexion 8.4, accent) on the same rule-priority and termination template. Full OSHB stem coverage. Aramaic.
3. **Transmission.** An exact Menger certificate *checker* that verifies cuts over all *s*–*t* chains, not only the family at hand, run on Multi-IsnadSet. Apparatus schemas for SBLGNT and Byzantine-text exemplars.
4. **Law.** The bMDL and LKu sequent calculi of @ciabattoni2015mimamsa as deep embeddings with decidability proofs. More closed fiqh chapters. Talmudic CF2 semantics.
5. **Doctrine.** Port the 30-theory dataset of @benzmuller2026lean. A cubical bridge for Navya-Nyāya. Standpoint-indexed connectives for compound *bhaṅga*s.
6. **Gate 4 in practice.** Run proposal–verification loops over tafsīr, midrash, patristic and śāstra debates, logging every accepted and rejected candidate with its axiom set.
