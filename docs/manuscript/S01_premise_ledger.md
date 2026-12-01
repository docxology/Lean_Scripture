# Supplement S01 — Premise registry and axiom ledger {#sec:s01}

The premise registry (`docs/PREMISES.md`) lists every premise a Layer-4 result rests on. A premise of kind **hypothesis** is an explicit argument in the theorem's type. A premise of kind **axiom** is a kernel axiom: it needs a satisfiability witness and appears under `#print axioms`. A premise of kind **open-goal** is a `sorry`: the specification allows exactly one, and nothing may depend on it.

| ID | Kind | Lean name | Containment |
|---|---|---|---|
| P-ONT-SCOTT | hypothesis | `ScottAxioms` | `scott_consistent` |
| P-ONT-ANDERSON | hypothesis | `AndersonAxioms` | `anderson_avoids_collapse` |
| P-FRAME-KB | hypothesis | `Symmetric` | any symmetric frame |
| P-FRAME-T | hypothesis | `Reflexive` | any reflexive frame |
| P-BIB-EXNIHILO | hypothesis | `ExNihilo` | `exNihilo_satisfiable` |
| P-BIB-CREATION | **axiom** | `fiat_creation` | `exNihilo_satisfiable`: the axiom's type is inhabited |
| P-BIB-ESCHATON | **open-goal** | `revelation_22_20` | Gate 3: no dependents; warned on every build |
| P-TRIN-HOMOOUSIOS | hypothesis | `Consubstantial` | built-in `Quot.sound` only |
| P-TRIN-FILIOQUE | hypothesis | `origin` (Boolean parameter) | both values modelled |
| P-MIM-PREF | hypothesis | ranking `M` | explicit three-world model |
| P-FIQH-MADHHAB | hypothesis | `ptrans` parameter | both values modelled |
| P-FIQH-NABIDH | hypothesis | `wineCases` | `underdetermined_with_two_cases` |
| P-ISNAD-MINAGE | hypothesis | `linkVerdict` parameter | parameter |
| P-ISNAD-TAWATUR | hypothesis | `grade` threshold | parameter |

The kernel generates the axiom ledger (`docs/AXIOM_LEDGER.md`). The release described here lists {{ledger.entries}} entries: {{ledger.theorems}} authored theorems and the axiom itself. The axioms in use are `propext` ({{ledger.propext}} theorems), `Quot.sound` ({{ledger.quot}}), `Classical.choice` ({{ledger.choice}}), `fiat_creation` ({{ledger.fiat}}: the axiom itself, `in_the_beginning` and `creator_uncreated`) and `sorryAx` ({{ledger.sorry}}: `revelation_22_20`). Most theorems in Layers 0–3 also use only these three foundational axioms, and the gate checks every one of the {{lean.declarations}} audited declarations.
