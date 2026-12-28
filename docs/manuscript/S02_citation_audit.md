# Supplement S02 — Citation audit of the design brief {#sec:s02}

All {{citations.items}} sources cited by the design brief were checked on 2026-12-01 against arXiv, PubMed/PMC, OpenAlex, publisher DOIs and public repository pages. All exist, and none is fabricated. {{citations.verified}} were cited correctly (**VERIFIED**). {{citations.partial}} had an error of title, year, venue, author list or editor role, or merged two sources (**PARTIAL**). The bibliography of this paper uses the corrected forms. The full table, with notes on what each source actually claims, is in `docs/CITATION_AUDIT.md`.

| Source (as cited in the brief) | Status | Correction |
|---|---|---|
| Al-Ghasali (2026) | PARTIAL | full title "…via Finite State Automata and Large Language Models"; author Abdelwahab [@abdelwahab2026alghasali] |
| ProofBridge (2025) | PARTIAL | "…in Lean via Joint Embeddings"; six authors; ICLR 2026 [@jana2026proofbridge] |
| "ICML 2025" ḥadīth graphs | PARTIAL | MusIML workshop at ICML 2025 [@ghriss2025hadith] |
| IsnadGuard (2026) | PARTIAL | "…in Hadith Transmission Networks"; ICML 2026; no OpenReview record found [@aldoboni2026isnadguard] |
| Modal Catuṣkoṭi (2026) | PARTIAL | Chapman, "…Formalizing Emptiness in Classical Modal Logic" [@chapman2026modal] |
| arXiv:2505.09333 as "Syādvāda" | PARTIAL | a Bohr paper [@ghose2025context]; the Saptabhaṅgī paper is [@ghose2025saptabhangi] |
| Schang (2022) | PARTIAL | 2013, *IJJS* 9(4) [@schang2013onevalued] |
| Mīmāṃsā JLLI paper | PARTIAL | van Berkel, Ciabattoni, Freschi, Gulisano, Olszewski [@vanberkel2023deontic] |
| Mīmāṃsā JPL paper | PARTIAL | Ciabattoni, Dik, Freschi [@ciabattoni2025betternot] |
| *Studies in Talmudic Logic*, loops | PARTIAL | Vol. 5 [@abraham2011loops] versus the EPiC 2014 paper [@abraham2014handling] |
| Schumann (ed.), *Talmudic Logic* | PARTIAL | Schumann as **author**, Vol. 6 [@schumann2012talmudic] |
| buddhist-comparative-logic, "34 modules" | VERIFIED (nuance) | 34 modules mirror 35 Isabelle theories; the full tree has 115 [@ariake2026buddhist] |
| Benzmüller (2026); Panday & Ghosh; Pramana; Multi-IsnadSet; Diehl; Sun & Liu; Zhang & Liu; Liu, Seligman & van Benthem; TABLEAUX 2015; Gabbay & Koppel; Priest 2008, 2010; Ganeri; Oppenheimer & Zalta; Benzmüller & Woltzenlogel Paleo; Anderson; CCHM; Bible.lean; godel-ontological | VERIFIED | — |

## Sources the implementation added, and how each was checked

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
| A4 | Benzmüller (2026), Lean 4 ancillary files of `arXiv:2609.26806` | VERIFIED | Vendored from the arXiv source (CC BY 4.0); {{notes.modules}} modules, {{notes.theorems}} theorems, {{notes.axioms}} axioms; the authors' {{notes.parse_examples}} parse-agreement files pass against the port. |
| A5 | Panday & Ghosh (2026), `arXiv:2605.12548`, theorem statements | VERIFIED | LaTeX source read in full (CC BY-NC-ND 4.0: statements only, no text or code copied); 15 numbered theorems. |
| A6 | SBLGNT apparatus citation rule (NIV and NA27 cited only where they differ from NA28) | PARTIAL | Stated in the SBLGNT introduction as reproduced by ebible.org and in Logos's notes on the NA28 update, read through search extracts; the pinned repository does not include the introduction; the data agree. |
| A7 | [Muhaddithat Networks isnād dataset](https://github.com/muhaddithat/isnad-datasets) | VERIFIED | Pinned by commit and checksum; no license stated, so only derived ids are committed. |

The later Mīmāṃsā logics LPr and LKu (van Berkel et al., JLLI 2023) are now formalized in `Scripture.Vedic.LPr` and `Scripture.Vedic.LKu`: each is proved sound against its neighborhood semantics, with the derivable formulas of Lemma 1 discharged for LPr, and the completeness half of their main theorem is recorded open rather than assumed.
