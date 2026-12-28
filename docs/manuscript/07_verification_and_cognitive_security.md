# Verification and cognitive security {#sec:verification}

## Four gates, from layer order to proposal acceptance

| Gate | What it enforces | Where it runs | Failure mode |
|---|---|---|---|
| 0 — Layer DAG | every module registered; imports never climb layers | `#scripture_dag_gate` in `lake build`; source mirror `scripts/check_layers.py` | build fails |
| 1 — Deterministic ingestion | blob, manifest and Lean stub regenerate byte-for-byte; the pinned-upstream shards rebuild byte-for-byte and pass the kernel-proved checker | `scripts/ingest.py --check`, `scripts/corpora.py check`, `scripture-lookup verify` | CI fails |
| 2 — Zero `sorry` / axiom in L0–L3 | `Lean.collectAxioms` ⊆ {`propext`, `Quot.sound`, `Classical.choice`} | `#scripture_axiom_gate` in `lake build` | build fails |
| 3 — Layer-4 ledger | registered axioms only in L4; `sorryAx` nowhere; `PREMISES.md` in sync | `#scripture_axiom_gate`; `scripts/check_layers.py`; `scripts/axiom_ledger.py --check` | build or CI fails |
| 4 — Candidate acceptance | a proposed formalization must elaborate and use no `sorry` or unregistered axiom; in the logged run, also respect its claimed layer and match normalized quotations for pinned anchors | `scripts/check_candidate.py`; `scripts/gate4_log.py --check` | candidate rejected |

: CI gates. Gates 0, 2 and 3 run inside the kernel build.

The **axiom ledger** (`docs/AXIOM_LEDGER.md`) is generated from the kernel rather than written by hand. In this snapshot it lists {{ledger.entries}} Layer-4 entries: {{ledger.theorems}} authored theorems and the one registered axiom. Structure-field projections and elaborator-generated lemmas are audited by the gate but omitted from the ledger. The only axiom outside Lean's foundational three is `fiat_creation`, used by the axiom itself and by {{ledger.fiat_theorems.words}} theorems; no declaration depends on `sorryAx`. CI regenerates the ledger and the formalization map and fails on any difference.

**Gate 4** realizes the brief's autoformalization loop [@jana2026proofbridge; @sathish2026pramana] with the kernel as the only judge. A language model, or a person, may propose a Lean rendering of a commentary, a legal derivation or a debate. The gate elaborates the proposal against the built library and appends `#print axioms` for every declared theorem.

::: {.definition #def:gate4 title="Gate 4 acceptance"}
A candidate with claimed layer $\ell$ is *accepted* when it elaborates against the built library, declares at least one theorem, and every declared theorem $d$ satisfies $\mathrm{axioms}(d) \subseteq \mathcal{F} \cup A_\ell$, where $\mathcal{F}$ is Lean's foundational three and $A_\ell$ the allowance of layer $\ell$ (registered premises at Layer 4, nothing below), so `sorryAx` and every unregistered axiom are excluded. In the logged runs a candidate must also import only modules of layer at most $\ell$ and supply a nonempty normalized substring at each pinned locus. The checker decomposes Unicode characters, removes nonspacing marks and format characters, replaces punctuation with spaces, folds case and collapses whitespace. An entry without a shard is recorded as unverified. A successful match can survive a change in pointing or punctuation. It gives no guarantee that a translation captures the sense of the source.
:::

Four fixtures exercise the gate of [@def:gate4]:

- a correct sandhi derivation (*rāma + īśa → rāmeśa*) is accepted;
- a hidden `sorry` is rejected;
- a smuggled premise ("every number is zero") is rejected;
- an ill-typed proof is rejected.

**A logged run.** Fixtures show that the gate works; a log shows what it catches in practice. `scripts/gate4_log.py` runs {{gate4.candidates.n}} candidate formalizations of debates from the traditions through the gate and writes one record per candidate to `data/gate4/log.jsonl`: debate, quoted source, claimed layer, verdict, reasons and the axioms each theorem uses. The logged run adds two checks to the kernel judgment. Every `Scripture.*` import must sit at or below the claimed layer, and every pinned quotation must match at its cited locus after normalization. The accepted {{gate4.accepted.words}} include kal va-ḥomer with the *dayyo* restriction (Num 12:14), *naskh* over a dated ruling list for wine, a Mīmāṃsā specific-over-general case, the rabbinic fence around the evening Shema in the first mishnah of Berakhot, a catuṣkoṭi instance and a creation claim that uses the registered premise. The {{gate4.rejected.words}} rejections each have a different cause, and two of them, a layer climb and a Qurʾān quotation cited one verse off, pass the kernel and are caught only by the added checks. CI re-runs the log and fails if any verdict changes. The candidates were written by hand for this log, with their expected verdicts, so that run shows only that the gate catches the failure modes we built.

**Blind model proposals.** A second run measures what the gate does with proposals it was not built around. A separate language-model agent, given only {{llm.candidates.words}} debates and read access to the library, wrote one formalization per debate, single-shot. It did not type-check its work, saw neither the gate's code nor the hand-written log, and quoted its sources from memory. No verdict was registered in advance (`data/gate4/llm/`). The gate accepted {{llm.accepted.n}} and rejected {{llm.rejected.n}}. One rejection is a type error in the John 1:1 proposal. The other is a misquotation caught by the citation check: the opening of Mishnah Berakhot quoted with *bʿrbyn* for the corpus's *bʿrbyt*. {{llm.anchors.verified.Words}} of the quotations from memory match the pinned corpora, and {{llm.anchors.outside_corpora.words}} cite texts outside them. Acceptance certifies derivability under stated premises at the claimed layer, not that a formalization is faithful to its debate: whether, say, the polygyny proposal's two senses of justice are the right reading remains a question for a reader, now posed in checkable form.

Writing the log exposed a defect in the gate itself. Lean {{toolchain.lean}} prints errors as `error(lean.<code>):`, which the gate's text match for `error:` missed. The non-zero exit code still rejected those files, but the match now accepts both formats, and a test pins the new one.

## Adversarial hermeneutics, answered structurally

Sacred texts are high-precision attractors for belief, and they are routinely exploited. Each of the brief's four manipulation vectors has a structural counterpart in the library:

| Vector | Mechanism | Structural defense here |
|---|---|---|
| Proof-texting | detach a verse, imply an unsupported conclusion | Unstated premises cannot pass the kernel; registered ones appear in `#print axioms` and the ledger. A Gate-4 candidate that smuggles an axiom is rejected. |
| Provenance forgery (*idrāj*, interpolation) | splice chains, present late text as early | Typed *idrāj* and *taṣḥīf* detection; refuted links refute chains; apparatus statuses distinguish omission, lacuna, relocation and marginal addition. |
| Modal and deontic equivocation | slide from "possible" or "better-not permitted" to "necessary" or "obligatory" | Distinct operators with distinct semantics: $\Box$/$\Diamond$ with explicit frames, dyadic O(A/B) without factual detachment, *betterNot*. |
| Synthetic scripture drift | AI text that hallucinates citations or alters canonical text | SHA-256 content addressing, cross-checked in two languages; byte-identical regeneration; Gate 4. The citation audit of the brief itself (see *Scope, corrections and future work*). |

: Manipulation vectors and structural defenses.

## An active-inference reading of the gates

In active-inference terms [@friston2010free; @parr2022active], religious belief updating runs over deep hierarchical generative models in which scriptural axioms act as high-precision priors. Lean_Scripture separates two quantities that such updating mixes together:

- *which* premises Γ an agent holds, and with what precision. This is a commitment, outside the kernel's competence.
- *whether* Γ entails φ. This is a matter of deductive coherence, which the kernel checks.

Writing the premises into a machine-checked dependency ledger does not tell anyone what to believe. It makes the structure of a belief inspectable: which conclusions rest on which commitments, and which inferences are equivocations. That is the cognitive-security contribution of the project. It is a reading of the architecture, not a theorem proved in it.
