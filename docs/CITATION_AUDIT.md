# Citation audit of the source specification

The design brief for this repository (`SCRIPTURE-LEAN-SPEC-2026-V2.0`) cites 28 sources.
Each was checked on **2026-12-01** against arXiv (API and abstract pages), PubMed/PMC,
OpenAlex, publisher DOIs and the public GitHub pages. The proxy blocked direct fetches from
icml.cc, isa-afp.org, openreview.net and stephendiehl.com. Facts about those sources rest on
search-engine snippets or OpenAlex metadata, and the notes say so where it matters.

**Result:** all 28 sources exist and none is fabricated. 18 match the specification as
cited (**VERIFIED**). 10 have an error in title, year, venue, author list or editor role,
or merge two sources (**PARTIAL**). Item 19 has two such errors, so the
table has 11 PARTIAL rows across 31 rows. The bibliography in
[`manuscript/references.bib`](manuscript/references.bib) uses the corrected entries.

This audit applies the project's own rule to its own sources: a claim with no provenance
is a premise, not a fact.

| # | Source as cited in the spec | Status | Correction / canonical form |
|---|---|---|---|
| 1 | Benzmüller (2026), Lean 4 + TPTP THF ontological argument, arXiv:2609.26806 | VERIFIED | 30 theories, 548 statements, 294 theorems; the abstract also states that KB suffices for necessary existence and modal collapse. |
| 2 | Al-Ghasali (2026), arXiv:2611.17235 | PARTIAL | Title: "…Islamic Jurisprudential Rulings via Finite State Automata and Large Language Models". Author: E. M. Abdelwahab. The DFA-collapse claim matches. |
| 3 | Panday & Ghosh (2026), *Cubical Type Theoretic Navya-Nyāya*, arXiv:2605.12548 | VERIFIED | — |
| 4 | Pramana (2026), arXiv:2604.04937 | VERIFIED | Author S. Sathish (missing from the spec). |
| 5 | ProofBridge (2025), arXiv:2510.15681 | PARTIAL | Title: "…Proofs in Lean via Joint Embeddings". Authors Jana, Kale, Tanriverdi, Song, Vishwanath, Ganesh; ICLR 2026. |
| 6 | Bible.lean (2026), Felixnjachi/bible-lean | VERIFIED | Exists (MIT; two commits; a roadmap README, partly humorous, with theology as `sorry`). The 2026 date is unconfirmed. |
| 7 | buddhist-comparative-logic (2026), takuya50 | VERIFIED | 34 Lean modules mirror the 35 Isabelle theories; the full Lean tree has 115 modules. `Catuskoti.fde5_koti_of_E` places Priest's fifth value on the fourth corner *at the designation level*. |
| 8 | godel-ontological (2026), drewarrowood | VERIFIED | Lean 4.34, no Mathlib. Proves T3, collapse on universal and symmetric frames, and Anderson's emendation. |
| 9 | "ICML 2025" hadith graph authentication | PARTIAL | A. Ghriss, 4th MusIML Workshop at ICML 2025 (a workshop paper, not main track). |
| 10 | IsnadGuard (2026), "OpenReview" | PARTIAL | Title "…Chains of Narration in Hadith Transmission Networks". Aldoboni, Alam, Nassar, Karray; ICML 2026; Zenodo 10.5281/zenodo.22810978. No OpenReview record found. |
| 11 | Multi-IsnadSet (2024), PMC11096860 | VERIFIED | Farooqi et al., *Data in Brief* 54:110439. 2,092 nodes and 77,797 edges, as stated. |
| 12 | "Modal Catuṣkoṭi (2026)" | PARTIAL | C. Chapman, "The Modal Catuṣkoṭi: Formalizing Emptiness in Classical Modal Logic", *Comparative Philosophy* 17(2) (2026). Keeps modus tollens at the modal level. |
| 13 | Diehl (2025), *Four-Fold Logic with Lean* | VERIFIED | A blog post (6 Mar 2025), not peer-reviewed. |
| 14 | "Quantum-contextual Syādvāda", arXiv:2505.09333 | PARTIAL | Mislabelled. 2505.09333 is Ghose & Patra, "Context and Complementarity…" (a Bohr paper only *inspired* by Jain logic). The Saptabhaṅgī paper is Ghose, arXiv:2510.01120. |
| 15 | Schang (2022), SOAS | PARTIAL | Schang (2013), *International Journal of Jaina Studies (Online)* 9(4):1–25. |
| 16 | Sun & Liu, *Mou* monotonicity | VERIFIED | *Roczniki Filozoficzne* 68(4):257–270 (2020). |
| 17 | Zhang & Liu (2007) | VERIFIED | LORI proceedings, College Publications, pp. 79–96. |
| 18 | Liu, Seligman & van Benthem (2011) | VERIFIED | *Studies in Logic* 4(3):57–81. |
| 19a | Ciabattoni, Freschi, van Berkel, Lellmann — JLLI | PARTIAL | Authors: van Berkel, Ciabattoni, Freschi, Gulisano, Olszewski. *JLLI* 32(1):19–62 (2023). |
| 19b | "Better-not" permissions — J. Phil. Logic | PARTIAL | Authors: Ciabattoni, Dik, Freschi. *JPL* 54(3):651–689 (2025). |
| 19c | TABLEAUX 2015 bMDL | VERIFIED | Ciabattoni, Freschi, Genco, Lellmann, LNCS 9323:323–338. |
| 20 | Gabbay & Koppel (2011) | VERIFIED | *HPL* 32(1):63–69. |
| 21 | *Studies in Talmudic Logic* (loops; joint ownership) | PARTIAL | The loops book is Vol. 5 (2011), *Resolution of Conflicts and Normative Loops in the Talmud*. "The Handling of Loops in Talmudic Logic…" is a separate paper: EPiC 42 (2014):140–164. For the joint-ownership volume, sources disagree on volume number and year. |
| 22a | Priest (2008), Jaina logic | VERIFIED | *HPL* 29(3):263–278. |
| 22b | Priest (2010), *The Logic of the Catuṣkoṭi* | VERIFIED | *Comparative Philosophy* 1(2):24–54. The fifth value *e* is **infectious** (any compound with an *e* component takes *e*). |
| 23 | Ganeri (2002) | VERIFIED | *HPL* 23(4):267–281. |
| 24 | Oppenheimer & Zalta (2011) | VERIFIED | *AJP* 89(2):333–349. |
| 25 | Benzmüller & Woltzenlogel Paleo (AFP 2013; ECAI 2014) | VERIFIED | arXiv:1308.4526: "the logic KB is sufficient" for T3. |
| 26 | Anderson (1990) | VERIFIED | *Faith and Philosophy* 7(3):291–303. |
| 27 | Schumann (ed.), *Judaic Logic*; *Talmudic Logic* | PARTIAL | *Judaic Logic* is edited (Gorgias 2010). *Talmudic Logic* is Schumann as **author** (Studies in Talmudic Logic Vol. 6, 2012). |
| 28 | Cohen, Coquand, Huber, Mörtberg (2018) | VERIFIED | TYPES 2015, LIPIcs 69, art. 5. |

## Consequences for the formalization

* **Fifth value.** The spec says the fifth value "maps onto an existing corner". That holds
  only at the designation level, where *e*, like *n*, is undesignated.
  [`Scripture.Buddhist.Catuskoti`](../lean/Scripture/Buddhist/Catuskoti.lean) proves both
  sides. *e* and *n* agree on the designation of atoms. But Priest's infectious *e* yields a
  different consequence relation, because disjunction introduction fails. So the claim is
  false as a statement about the logic.
* **Quantum-contextual Syādvāda.** The Jain module cites Ganeri (2002), Priest (2008) and
  Schang (2013) directly and does not rest on the mislabelled arXiv ID.
* **Talmudic loops.** The argumentation module cites the EPiC 2014 paper for odd and even
  loops, and Vol. 5 for normative loops.

## Sources added by the implementation

These are not in the specification; the implementation cites them for formalizations
added in the third round. They were checked on **2026-12-01**. Direct fetches from
crossref, dblp, ijcai.org and Springer were blocked by the proxy, so the bibliographic
data below rests on search-engine listings of the publisher and author pages, except for
A1, whose LaTeX source was read from arXiv.

| Id | Source | Status | Basis |
|---|---|---|---|
| A1 | Ciabattoni, Freschi, Genco & Lellmann (TABLEAUX 2015), bMDL | VERIFIED | arXiv:1705.03211v1 LaTeX source: Def. 1 axioms (1)–(3), Def. 5–6 m-frames, Thm 1, Cor. 3. |
| A2 | Benzmüller & Woltzenlogel Paleo (IJCAI 2016), inconsistency of Gödel's original axioms | VERIFIED | IJCAI 2016 proceedings listing (paper 137, pp. 936–942, AAAI Press). |
| A3 | Baroni, Giacomin & Guida (2005), SCC-recursiveness | VERIFIED | Author page and DBLP: *Artificial Intelligence* 168(1–2):162–210. |
| A4 | Benzmüller (2026), Lean 4 ancillary files of `arXiv:2609.26806` | VERIFIED | Vendored from the arXiv source (CC BY 4.0); 30 modules, 294 theorems, 159 axioms; the authors' 399 parse-agreement files pass against the port. |
| A5 | Panday & Ghosh (2026), `arXiv:2605.12548`, theorem statements | VERIFIED | LaTeX source read in full (CC BY-NC-ND 4.0: statements only, no text or code copied); 15 numbered theorems. |
| A6 | SBLGNT apparatus citation rule (NIV and NA27 cited only where they differ from NA28) | PARTIAL | Stated in the SBLGNT introduction as reproduced by ebible.org and in Logos's notes on the NA28 update, read through search extracts; the pinned repository does not include the introduction; the data agree. |
| A7 | Muhaddithat Networks isnād dataset (github.com/muhaddithat/isnad-datasets) | VERIFIED | Pinned by commit and checksum; no licence stated, so only derived ids are committed. |

The later Mīmāṃsā logics LPr and LKu (van Berkel et al., JLLI 2023) are now formalized in `Scripture.Vedic.LPr` and `Scripture.Vedic.LKu`, each proved sound against its neighbourhood semantics; the completeness half of their main theorem is recorded open rather than assumed.
