# Scope, corrections and future work {#sec:limits}

## What the theorems do not claim

- **Truth.** No theorem certifies a historical, metaphysical or theological claim. Layer 4 certifies $\Gamma \vdash \varphi$ for the stated Γ, and in places the satisfiability of Γ.
- **Coverage.** Every tradition module is a *fragment* chosen because it carries structural weight:
  - {{sutras.total.words}} sūtras, not the *Aṣṭādhyāyī*;
  - one nūn-sākinah rule family, not all of tajwīd;
  - two witness-level variation units and the SBLGNT's own apparatus, not NA28;
  - one prayer chapter and one purity automaton, not fiqh.

  The engines are generic, so extending a module adds data and instances rather than new logic.
- **Data.** Theorems about manuscripts and narrators are claims about the encoded witness lists and date tables. They are only as good as those lists, which sit in one auditable place per module. The isnād fan-out below Yaḥyā b. Saʿīd is illustrative.
- **Trusted base.** Besides Lean's kernel, the trusted base includes the compiler for the `@[implemented_by]` lookup (re-checked at run time on the sample), for `#guard_msgs` evaluations of the SHA-256 test vectors, and for the shard checker. `verify_sound` is a kernel theorem about the checker, but running it over megabytes of data is compiled evaluation. The Agda bridge adds Agda's own checker, and its correspondence to the Lean definitions is written by hand, not translated mechanically.
- **Navya-Nyāya.** Keeping intensional structure in `Type` blocks proof-irrelevant collapse. The Cubical Agda bridge supplies univalent transport and a non-propositional identity of frames, but it restates our structures; it does not port the signature theorems of @panday2026cubical.

## Corrections the citation audit made to the design brief

The brief behind this project is itself a sacred-text-adjacent artefact, so it got the same provenance treatment as everything else. We checked all {{citations.items}} of its citations (`docs/CITATION_AUDIT.md`; Supplement S02):

- **All {{citations.items}} sources exist.** {{citations.verified}} are cited correctly and {{citations.partial}} have an error: a wrong title, year, venue, author list or editor role, or two sources merged into one.
- **Mislabelled citation.** The arXiv paper cited for "quantum-contextual Syādvāda" is a Bohr-complementarity paper that is only inspired by Jain logic. The directly relevant paper is @ghose2025saptabhangi.
- **Wrong attributions.** The Mīmāṃsā papers have author lists different from those the brief gives [@vanberkel2023deontic; @ciabattoni2025betternot]. Schang's paper is from 2013, not 2022 [@schang2013onevalued].
- **Substantive error.** The brief states that Priest's fifth value "maps onto an existing corner". That holds at the designation level only and fails for the consequence relation (see *Non-classical logics and doctrinal kernels*).
- **Rhetorical overreach.** The brief speaks of making the premise set "mathematically impossible to hide". What the library delivers is narrower and checkable: hiding a premise fails the build or the candidate gate.

## Roadmap status: what is delivered, and what access still blocks

The design brief's roadmap has now been worked through twice, and its two access-blocked items — the LKu/LPr paper and Multi-IsnadSet — have since been obtained and formalized. What remains is open by design, not by access.

| Item | Delivered | Not delivered, and why |
|---|---|---|
| Corpora | The pinned, lock-verified shards — OSHB, SBLGNT, the Tanzil Qurʾān, the Pāli canon, the Mishnah, Vedic and Purāṇic texts (GRETIL-derived), the Confucian classics and more; CI rebuilds them byte for byte; `verify_sound` | The Kanseki Repository's texts state no licence; GRETIL and CText themselves are unreachable |
| Calendars and numerals | Easter (Gregorian, Julian, Gauss), Hillel II's calendar with month lengths and liturgical indexing, the tabular Hijri calendar on one day axis with scheme comparisons; gematria, *abjad* and isopsephy under one law; Piṅgala's prosody with saṅkhyā and *adhvan* | Observed calendars — no pinned observational dataset certifies one |
| Grammar | {{sutras.tripadi_all.n}} tripādī sūtras including compound ṇatva, optional rules and the vārttika making 8.4.45 obligatory; word-internal sandhi (ṣatva, ṇatva, dvandva coalescence); all 27 Hebrew and 26 Aramaic stems, round-tripping every code of the codex | Rules 8.3.60–63 and accent, pending a licensed accented pāṭha |
| Transmission | The exact Menger cut checker; {{menger.certificates}} kernel-checked certificates on a real isnād dataset; the kernel-certified whole-corpus corroboration; Multi-IsnadSet per-hadith certificates ({{mis.bundles}} bundles, {{mis.kernel_checked}} kernel-checked); the SBLGNT apparatus of John, with its citation rule now sourced | — |
| Law | CF2 with an exhaustive census; kinyan; bMDL as a deep embedding; GbMDL with soundness, completeness, semantic cut admissibility, the finite model property, decidability, the EXPTIME bound and rank-zero cut elimination over a reified type; **LPr⁺ and LKu⁺ completeness end to end**; **the Lellmann–Pattinson saturated variant with its full rank-step case matrix closed**; **the `SatStep` link characterized and the endgame rerouted through the subformula-closure invariant**; **the nested shapes and the input side characterized** — the c=b position kernel-obstructed, the input side single-cut admissible; **the frontier attacked** (`GbMDLCbB`, `GbMDLInputSat`): the merge reducts close under the trace discipline, every commutation is component-lossy, the passive/essential dichotomy deletes every passive cut, and the closed-cut class ends unconditionally; **the non-root descent is unconditional and the five clashes carry their components** (`GbMDLNonRoot`, `GbMDLPromote`); **the deep-use matrix closes by deletion, the three obstructed rows kernel-named** (`GbMDLDeepUse`); **the open cut settles through its rebuilt clause** (`GbMDLOpenCut`); **the deletion class closes syntactically** (`GbMDLInnermost`: `allDel_step`, `gderiv_of_allDel`, the c=b witness eliminated); **the literal right splice is kernel-refuted and repaired** (`GbMDLImpRSplice`: `ImpRSpliceGen` sufficient for the row); **the residual is floored on a fragment** (`GbMDLCutResidual`); **the step reduces exactly to the residual and the weight-nine stripe is empty** (`GbMDLFullElim`, `GbMDLCutStripe`: the step for all ranks iff the residual obligation, non-copied rows closed at maximal rank, everything of weight at most nine settled); **the shared splice is refuted as uniform and the ladder gains its fourth rung on the closable family** (`GbMDLResidual`: the shared splice sufficient, kernel-refuted as uniform, the instance's row still reducts; `GbMDLStripeFour`: leaf-versus-heavy settled, the obstructed family exact) | The residual obligation — the live root-use `→R` case, the shared splice refuted as uniform; the obstructed stripe family (the two-two pair and the three `⊥`-head shapes), kernel-inhabited — an inhabitant would be a cut-free proof lower bound |
| Doctrine | Gödel's original inconsistency, axiom-free; the {{notes.modules}}-theory dataset of @benzmuller2026lean with every premise a hypothesis; the Cubical Agda bridge and the Panday–Ghosh port; standpoint-indexed connectives for compound *bhaṅga*s; Anselm's argument reduced to one premise; the premises of the First Way and the kalām separated | The soundness and faithfulness theorems of @panday2026cubical, which refer to undefined semantics |
| Gate 4 | A hand-written log of {{gate4.candidates.n}} candidates and a blind run of {{llm.candidates.n}} language-model proposals; iterated loops in which the model sees the gate's verdicts, with the trajectory and settling rate plotted | — |

: Roadmap status.

The LKu/LPr paper and Multi-IsnadSet were the last access-blocked items; both have been downloaded, ported and certified. The remaining open items are open by design, not by access.
