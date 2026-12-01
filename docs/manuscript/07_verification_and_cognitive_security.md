# Verification and cognitive security {#sec:verification}

## The four gates

| Gate | What it enforces | Where it runs | Failure mode |
|---|---|---|---|
| 0 — Layer DAG | every module registered; imports never climb layers | `#scripture_dag_gate` in `lake build`; source mirror `scripts/check_layers.py` | build fails |
| 1 — Deterministic ingestion | blob, manifest and Lean stub regenerate byte-for-byte | `scripts/ingest.py --check`, `tests/test_corpus_ingest.py` | CI fails |
| 2 — Zero `sorry` / axiom in L0–L3 | `Lean.collectAxioms` ⊆ {`propext`, `Quot.sound`, `Classical.choice`} | `#scripture_axiom_gate` in `lake build` | build fails |
| 3 — Layer-4 ledger | registered axioms only in L4; `sorryAx` only in `revelation_22_20`; `PREMISES.md` in sync | `#scripture_axiom_gate`; `scripts/check_layers.py`; `scripts/axiom_ledger.py --check` | build or CI fails |
| 4 — Candidate acceptance | a proposed formalization must elaborate and use no `sorry` or unregistered axiom | `scripts/check_candidate.py` | candidate rejected |

: CI gates. Gates 0, 2 and 3 run inside the kernel build.

The **axiom ledger** (`docs/AXIOM_LEDGER.md`) is generated from the kernel rather than written by hand. On this release it lists 93 Layer-4 entries: 92 authored theorems and the one registered axiom. Structure-field projections and elaborator-generated lemmas are audited by the gate but omitted from the ledger. The only axioms outside Lean's foundational three are `fiat_creation`, used by the axiom itself and by two theorems, and `sorryAx`, used by exactly one declaration. CI regenerates the ledger and the formalization map and fails on any difference.

**Gate 4** realizes the brief's autoformalization loop [@jana2026proofbridge; @sathish2026pramana] with the kernel as the only judge. A language model, or a person, may propose a Lean rendering of a commentary, a legal derivation or a debate. The gate elaborates the proposal against the built library and appends `#print axioms` for every declared theorem. It rejects the proposal if elaboration fails, if any theorem uses `sorry`, or if any theorem depends on an axiom outside the standard three and an explicit allowance. Four fixtures exercise the gate:

- a correct sandhi derivation (*rāma + īśa → rāmeśa*) is accepted;
- a hidden `sorry` is rejected;
- a smuggled premise ("every number is zero") is rejected;
- an ill-typed proof is rejected.

## Adversarial hermeneutics, structurally

Sacred texts are high-precision attractors for belief, and they are routinely exploited. Each of the brief's four manipulation vectors has a structural counterpart in the library:

| Vector | Mechanism | Structural defense here |
|---|---|---|
| Proof-texting | detach a verse, imply an unsupported conclusion | Unstated premises cannot pass the kernel; registered ones appear in `#print axioms` and the ledger. A Gate-4 candidate that smuggles an axiom is rejected. |
| Provenance forgery (*idrāj*, interpolation) | splice chains, present late text as early | Typed *idrāj* and *taṣḥīf* detection; refuted links refute chains; apparatus statuses distinguish omission, lacuna, relocation and marginal addition. |
| Modal and deontic equivocation | slide from "possible" or "better-not permitted" to "necessary" or "obligatory" | Distinct operators with distinct semantics: $\Box$/$\Diamond$ with explicit frames, dyadic O(A/B) without factual detachment, *betterNot*. |
| Synthetic scripture drift | AI text that hallucinates citations or alters canonical text | SHA-256 content addressing, cross-checked in two languages; byte-identical regeneration; Gate 4. The citation audit of the brief itself (see *Scope, corrections and future work*). |

: Manipulation vectors and structural defenses.

## An active-inference reading

In active-inference terms [@friston2010free; @parr2022active], religious belief updating runs over deep hierarchical generative models in which scriptural axioms act as high-precision priors. Lean_Scripture separates two quantities that such updating mixes together:

- *which* premises Γ an agent holds, and with what precision. This is a commitment, outside the kernel's competence.
- *whether* Γ entails φ. This is a matter of deductive coherence, which the kernel checks.

Writing the premises into a machine-checked dependency ledger does not tell anyone what to believe. It makes the structure of a belief inspectable: which conclusions rest on which commitments, and which inferences are equivocations. That is the cognitive-security contribution of the project. It is a reading of the architecture, not a theorem proved in it.
