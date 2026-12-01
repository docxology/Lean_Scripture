# Benzmüller (2026): vendored sources

These files are copied unchanged from the ancillary files of

> Christoph Benzmüller, *Gödel's and Scott's Variants of the Ontological Argument in Lean 4
> and TPTP THF*, arXiv:2609.26806 [cs.LO], October 2026.
> <https://arxiv.org/abs/2609.26806>

which is distributed under the Creative Commons Attribution 4.0 International licence
(CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>). The Lean sources render the
Isabelle/HOL theories of C. Benzmüller and D. Scott, *Notes on Gödel's and Scott's variants of
the ontological argument*, Monatshefte für Mathematik 208:569–611 (2025).

| Path | Original path | Use here |
|---|---|---|
| `Notes/*.lean` (30 modules) | `anc/Notes/` | input of the port (`src/notes_port.py`) |
| `tools/axioms-report.txt` | `anc/tools/axioms-report.txt` | per-theorem `#print axioms` profile; fixes each ported theorem's premise binders |
| `tools/lean-check/Check_*.lean` (25 files) | `anc/tools/lean-check/` | the authors' parse-agreement checks, re-targeted at the port by `scripts/notes_port_check.py --lean` |

Changes made by Lean_Scripture are not applied to these files. They live in the generated
modules `lean/Scripture/Biblical/Theology/Notes/*.lean`, which turn every `axiom` into an
explicit hypothesis. Each generated file names its source file and this licence.
