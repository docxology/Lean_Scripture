# Scope, corrections and future work {#sec:limits}

## What is not claimed

- **Truth.** No theorem certifies a historical, metaphysical or theological claim. Layer 4 certifies $\Gamma \vdash \varphi$ for the stated Γ, and in places the satisfiability of Γ.
- **Coverage.** Every tradition module is a *fragment* chosen because it carries structural weight:
  - fourteen sūtras, not the *Aṣṭādhyāyī*;
  - one nūn-sākinah rule family, not all of tajwīd;
  - two witness-level variation units and the SBLGNT's own apparatus, not NA28;
  - one prayer chapter and one purity automaton, not fiqh.

  The engines are generic, so extending a module adds data and instances rather than new logic.
- **Data.** Theorems about manuscripts and narrators are claims about the encoded witness lists and date tables. They are only as good as those lists, which sit in one auditable place per module. The isnād fan-out below Yaḥyā b. Saʿīd is illustrative.
- **Trusted base.** Besides Lean's kernel, the trusted base includes the compiler for the `@[implemented_by]` lookup (re-checked at run time on the sample), for `#guard_msgs` evaluations of the SHA-256 test vectors, and for the shard checker. `verify_sound` is a kernel theorem about the checker, but running it over megabytes of data is compiled evaluation. The Agda bridge adds Agda's own checker, and its correspondence to the Lean definitions is written by hand, not translated mechanically.
- **Navya-Nyāya.** Keeping intensional structure in `Type` blocks proof-irrelevant collapse. The Cubical Agda bridge supplies univalent transport and a non-propositional identity of frames, but it restates our structures; it does not port the signature theorems of @panday2026cubical.

## Corrections to the design brief

The brief behind this project is itself a sacred-text-adjacent artefact, so it got the same provenance treatment as everything else. We checked all 28 of its citations (`docs/CITATION_AUDIT.md`; Supplement S02):

- **All 28 sources exist.** 18 are cited correctly and 10 have an error: a wrong title, year, venue, author list or editor role, or two sources merged into one.
- **Mislabelled citation.** The arXiv paper cited for "quantum-contextual Syādvāda" is a Bohr-complementarity paper that is only inspired by Jain logic. The directly relevant paper is @ghose2025saptabhangi.
- **Wrong attributions.** The Mīmāṃsā papers have author lists different from those the brief gives [@vanberkel2023deontic; @ciabattoni2025betternot]. Schang's paper is from 2013, not 2022 [@schang2013onevalued].
- **Substantive error.** The brief states that Priest's fifth value "maps onto an existing corner". That holds at the designation level only and fails for the consequence relation (see *Non-classical logics and doctrinal kernels*).
- **Rhetorical overreach.** The brief speaks of making the premise set "mathematically impossible to hide". What the library delivers is narrower and checkable: hiding a premise fails the build or the candidate gate.

## Roadmap

The previous release listed six roadmap items. This release delivers most of them; the rest are blocked by access, not by design.

| Item | Delivered | Not delivered, and why |
|---|---|---|
| Corpora | Pinned, lock-verified shards of OSHB, SBLGNT, Tanzil (verbatim), the Dhammapada (SuttaCentral) and Mishnah Berakhot (Sefaria); CI rebuilds them byte for byte; `verify_sound` | GRETIL and CText were unreachable from the build environment |
| Grammar | The tripādī fragment (ṇatva, contact assimilation, *śāt*, accent); all 27 Hebrew and 26 Aramaic stems, round-tripping every code of the codex | Pāṇinian internal sandhi beyond the tripādī; compound ṇatva |
| Transmission | The exact Menger cut checker with `ExactCert.maximal`; the SBLGNT apparatus of John as kernel data, with NT-wide statistics | Multi-IsnadSet: its host was unreachable, so the checker has not been run on it |
| Law | CF2 with an exhaustive three-argument census; kinyan; bMDL as a deep embedding, sound for finite m-models | bMDL's sequent calculus, cut admissibility and decidability; LKu and LPr, whose axioms could not be read; more fiqh chapters |
| Doctrine | Gödel's original inconsistency, axiom-free; the Cubical Agda bridge | The 30-theory dataset of @benzmuller2026lean, which was not reachable as data; standpoint-indexed connectives for compound *bhaṅga*s |
| Gate 4 | A logged, CI-checked run of 14 candidates with layer and citation checks | Proposals from a language model rather than by hand |

: Roadmap status.

The next steps follow from the right-hand column: run the Menger checker on Multi-IsnadSet once it is reachable, mechanize bMDL's cut admissibility over the existing embedding, extend the tripādī to compounds, and run Gate 4 on model-generated proposals with the same log.
