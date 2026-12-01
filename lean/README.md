# `lean/` — Lake package `Scripture`

Mathlib-free Lean 4 (`lean-toolchain`: `leanprover/lean4:v4.35.0`). Module layout:

```
Scripture.lean                 root: imports every layer + Scripture.Audit.Check
Scripture/Core/Corpus/         L0 engines (Tradition, Locus, PartialIso, SHA256, Blob, Generated/)
Scripture/Core/Provenance/     L2 engines (Graph, Corroboration)
Scripture/Core/Logic/          L3 (Horn, Argumentation, Deontic) and L4 (Modal, FDE, Syadvada, Intensional)
Scripture/<Tradition>/         instances per tradition
Scripture/Audit/               Layers (registry), Gate (metaprograms), Check (runs gates), Ledger
```

```bash
lake build                                             # compile + gates
lake exe scripture-lookup verify ../data/corpus/sample.bin
lake env lean Scripture/Audit/Ledger.lean              # print the Layer-4 axiom ledger
```

The only expected warning is `declaration uses 'sorry'` for `revelation_22_20`, the registered open goal.
