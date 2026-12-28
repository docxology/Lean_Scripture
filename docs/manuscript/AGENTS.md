# docs/manuscript/

| File | Role |
|---|---|
| `config.yaml` | Title, author, keywords, render formats, `manuscript_dir` |
| `preamble.md` | LaTeX packages (portable subset; DejaVu Sans Mono for listings) |
| `00_abstract.md` | Abstract |
| `01_introduction.md` | Epistemic charter, why one logic is not enough, contributions |
| `02_architecture.md` | Five layers, gates inside the build, layout |
| `03_corpus_and_grammars.md` | L0–L1: corpus contract, SHA-256, alignments, OSHB, Pāṇini, tajwīd, Yijing/Ifá |
| `04_transmission.md` | L2: acyclicity, weak Menger corroboration, isnād defects, apparatus |
| `05_executable_law.md` | L3: Horn/DFA, fiqh, Levitical monad, argumentation, Mīmāṃsā |
| `06_doctrinal_kernels.md` | L4: Scott/Anderson, FDE/catuṣkoṭi, syādvāda, Navya-Nyāya, Mohist, Trinity, ledger entries |
| `07_verification_and_cognitive_security.md` | Gates, ledger, Gate 4, manipulation vectors, active-inference reading |
| `08_statistics_and_visualization.md` | Statistics over the formalization and the formal domain objects; figures from the Lean reports, including paired differences, minimal combinations, proof depth, premise omissions and single-fact trials |
| `09_limits_and_future_work.md` | Non-claims, corrections to the brief, roadmap |
| `S01_premise_ledger.md` | Premise registry and ledger summary |
| `S02_citation_audit.md` | Citation audit summary |
| `99_references.md` + `references.bib` | Bibliography (corrected per `docs/CITATION_AUDIT.md`) |

**Rules**

- Cite declarations by their Lean names in backticks, and add new ones to `src/formalization_map.py`.
- Numbers must be supported by evidence (see `README.md`).
- Do not use bare `|x|` in prose or math; write `\lvert x\rvert`.
- Keep non-Latin scripts transliterated unless the font stack covers them.
