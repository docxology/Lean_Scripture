import Scripture.Vedic.GbMDLSatStep
import Scripture.Vedic.GbMDLInput

/-!
# Layer 3 — GbMDL: the nested-cut commutations and their exact residual component

`Scripture.Vedic.GbMDLSatStep` closes every retained-cut and re-fired-rule shape
of the saturated-variant rank step for the subformula-closure invariant `SatCl`,
and isolates the sole open shape (`nested_cut_obligation`): the commutations
`GbMDLCutElim.permuteL_sCut` / `permuteR_sCut`, in which the eliminated cut meets
a nested cut in one premise.  There the reduct is a cut on the **inner** formula
`b`, and `SatCl` demands `NoCopy c` of both reducts for every `c ∈ sub b`.  This
module re-derives both shapes at the level of their canonical **merge reduct**
(the form `permuteL_sCut` / `permuteR_sCut` builds *before* eliminating the two
`a`-cuts), determines exactly what the obligation needs, closes the largest
fragment at that level, kernel-refutes the derivability of the components that
do not follow from `SatCl`, and composes the resulting chain with the sibling
module `GbMDLInput` to state the strongest combined input-side endform that does
not require the open component-carrying rank step.

## What is proved

### §1. The two components and their structural theory

* `NoCopyAll S t` — the premise-side component: every formula of `S` is avoided
  by every explicit tail of `t` (the pointwise `NoCopy` bundled over a list).
* `noCopyAll_mono_iff`, `noCopyAll_congr_iff`, `noCopyAll_mono`,
  `noCopyAll_congr`, `noCopyAll_merge_iff`, `noCopyAll_cut_iff`,
  `noCopyAll_append_iff` — its structural theory: context weakening and
  congruence, the merged cut, the cut rule, and concatenation of component
  lists.  `noCopy_ax`, `noCopy_botL`, `noCopy_sImpL_iff`, `noCopy_sImpR_iff`,
  `noCopy_sFour_iff`, `noCopy_sT_iff`, `noCopy_sMon_iff`, `noCopy_sD1_iff`,
  `noCopy_sD2_iff` and `noCopy_sCut_iff` are the rule-by-rule unfoldings: every
  clause mentions only the rule's explicit *premise* tail and the premises'
  `NoCopy`, never a conclusion context — the formal content of "`NoCopyAll` is
  premise-side by construction".
* `SeqAvoid S Γ Δ` — the conclusion-side component: every formula of `S` is
  absent from both conclusion contexts.
* `seqAvoid_append`, `seqAvoid_mono`, `seqAvoid_cons_iff`, `seqAvoid_boxes`,
  `isBoxB_eq_true` — its structural theory: merging of conclusions, context
  monotonicity, the head unfolding, and the (immediate) boxed-context step.
* `FreeAll S t` — the explicit two-sided predicate pair
  (`NoCopyAll S t ∧ SeqAvoid S Γ Δ`), with `freeAll_noCopyAll`,
  `freeAll_seqAvoid`, `freeAll_of_mono`, `freeAll_congr_iff`,
  `freeAll_merge_iff`, `freeAll_sCut_iff`: the pair is structural exactly when
  its two halves are (weakening forgets the conclusion side, congruence keeps
  it).
* `SubClosed S` with `subClosed_sub`, and the subformula-membership peels
  `mem_sub_atom`, `mem_sub_imp` — the closure facts the `S = sub b` instances
  consume (`subClosed_sub` records that `sub φ` is closed under `kids`).

### §2. The nested shapes, re-derived in place and characterised exactly

The canonical (merge-level) reducts are defined here:

* `nestedLReduct u v R` — the shape of `permuteL_sCut` *before* the two
  `a`-cuts are eliminated: the nested cut on `b` is replaced by
  `sCut rfl (merge u R) (merge v R)` over the merged contexts `Γ₁ ++ Γ₂ ⊢ Δ₁ ++ Δ₂`
  (up to the `a`/`b` exchange of `Δ₁`);
* `nestedRReduct u v L` — the mirror shape.

For each shape the module proves:

* `nestedLReduct_satCl_iff`, `nestedRReduct_satCl_iff` — the `SatCl` obligation
  unfolded into `NoCopyAll (sub b)` of the two premise derivations plus their
  `SatCl`;
* `nestedLReduct_satCl_imp_sibling` / `nestedRReduct_satCl_imp_sibling` — the
  **necessity** direction: `SatCl` of the nested reduct already forces the
  *sibling* premise (`R`, resp. `L`) to satisfy `NoCopyAll (sub b)`;
* `nestedLReduct_satCl_of_components` / `nestedRReduct_satCl_of_components` —
  **sufficiency** once the components are supplied: the parent-side
  `NoCopyAll (sub a)` (consumed by the two merges on `a`) and the inner-side
  `NoCopyAll (sub b)` (consumed by the new cut on `b`), with all premises
  saturated;
* `nestedLReduct_satCl_iff_sibling` / `nestedRReduct_satCl_iff_sibling` — the
  exact residual form: with the premises' parent-side and inner-side closure
  fixed, the nested reduct is `SatCl` **iff** the sibling also carries
  `NoCopyAll (sub b)`;
* `nestedLReduct_satCl_of_reducts` / `nestedRReduct_satCl_of_reducts` — the
  explicit-hypothesis form of the K-based commutation: once the two
  `a`-elimination reducts `U`, `V` carry `NoCopyAll (sub b)` and `SatCl`, the
  nested cut on `b` closes.  This is the interface a strengthened inner
  induction hypothesis would have to provide;
* `nestedLReduct_satCl_of_mem_sub` / `nestedRReduct_satCl_of_mem_sub` — the
  fragment that already closes at the merge level for `SatCl` alone: when the
  inner cut formula `b` is a subformula of the eliminated formula `a`, the
  parent's closure at `sub a` covers `sub b` by `sub_sub`, so no extra component
  is needed.  (The merge reduct still carries the two `a`-cuts at rank `k + 1`;
  the rank-decreasing step is the K-elimination discussed below.)

### §3. The sibling component is not implied

`nestedU`, `nestedV`, `nestedR` — one concrete configuration with
`a = atom 1 → atom 2`, `b = atom 0`, at ranks `rank a = 0 + 1`, `rank b ≤ 0`:

* `nestedU_satCl`, `nestedV_satCl`, `nestedR_satCl`, `nestedU_noCopy_zero`,
  `nestedV_noCopy_zero`, `nestedU_noCopy_imp`, `nestedV_noCopy_imp`,
  `nestedR_noCopy_imp`, `nestedU_noCopy_one`, `nestedV_noCopy_one`,
  `nestedR_noCopy_one`, `nestedU_noCopy_two`, `nestedV_noCopy_two`,
  `nestedR_noCopy_two` — the premises' `SatCl` and parent-side `NoCopy` data;
* `nested_parent_satCl` — the whole parent derivation
  `sCut rfl (sCut rfl nestedU nestedV) nestedR` is `SatCl` (the parent's closure
  at `sub a` holds), and `nested_parent_noCopy_a` records the premise-side
  `NoCopy a` data;
* `nestedR_not_noCopy_zero`, `nestedR_not_noCopyAll_zero` — the sibling copies
  the inner formula `b` into a rule tail although it is `SatCl` and satisfies
  `NoCopy a`;
* `nested_canonical_reduct_not_satCl` — the canonical nested reduct is **not**
  `SatCl`; `nestedL_obligation_false` bundles the refutation: every premise-side
  input of `permuteL_sCut` holds at the required ranks (`nested_a_rank`,
  `nested_b_rank`, `nestedU_scrk`, `nestedV_scrk`, `nestedR_scrk`), yet the
  nested obligation fails.  Hence the sibling component does not follow from
  `SatCl` plus the parent's premise-side data: a closure of the K-based shape
  must carry it explicitly (or use a reduction that does not retain the
  sibling's copied tail).

### §4. The corrected invariant, its step, and the transfer

* `SatClS S t` — the two-component invariant `SatCl t ∧ NoCopyAll S t`, with
  `satClS_satCl`, `satClS_noCopyAll`, `satClS_mono_iff`, `satClS_congr_iff`,
  `satClS_mono`, `satClS_congr`, `satClS_merge_iff`, `satClS_cut_iff`.
* `nestedLReduct_satClS`, `nestedRReduct_satClS` — **the invariant closed under
  both nested shapes** at the merge level, with component list
  `sub a ++ sub b`: the union of the parent-side closure and the inner-side
  closure, exactly the two components the shape consumes.
* `satCl_not_satClS` — `SatCl` does **not** imply the pair (the §3 configuration
  is a kernel witness); so a transfer from `SatCl` to the pair cannot exist, and
  the component has to be carried, not derived.
* `SatClSStep`, `satClStep_of_satClSStep`, `gderiv_of_satClSStep`,
  `gderiv_cut_elimination_of_satClSStep` — the corrected step, the transfer that
  recovers `GbMDLSatStep.SatClStep` from it (take the component list empty), and
  the endgame `gderiv_cut_elimination_of_satClStep` extended over every
  derivation carrying the pair.

### §5. The conclusion-context component is not implied either

`ctxR` is a cut-free (hence saturated) sibling premise that carries
`NoCopyAll (sub b)` but whose conclusion context contains `b`:
`ctxR_satCl`, `ctxR_noCopyAll_zero`, `ctxR_not_seqAvoid`, bundled as
`seqAvoid_component_false`.  So the conclusion-side condition is not implied
either; `seqAvoid_append` and `seqAvoid_boxes` show how it behaves when carried.

### §6. The uniform endform, the `c = b` obstruction, and the combined input endform

* `not_seqAvoid_of_mem_right`, `not_seqAvoid_of_mem_left`,
  `not_seqAvoid_cons_right`, `not_seqAvoid_cons_left` — a conclusion-side
  component cannot be imposed over a formula occurring in a conclusion context.
  In particular `SeqAvoid S Γ (a :: Δ)` is impossible whenever `a ∈ S`: the cut
  rule places the cut formula at the head of both premise conclusions.
* `nested_ctx_obstruction` — at the nested shape the forbidden context is
  `Γ₁ ⊢ a :: b :: Δ₁`: with `b ∈ S` the conclusion-side hypothesis that would
  keep `b` out of the re-fired tail is false.
* `not_noCopy_sImpR`, `permuteR_sImpR_nested_leak` — the re-fired `→R` of
  `GbMDLCutElim.permuteR_sImpR` in the nested call has tail `(b :: Δ₁) ++ S`,
  and consequently violates `NoCopy b` for *every* inner reduct.  The standard
  nested commutation therefore cannot carry the premise-side component at the
  inner cut formula; `nested_ctx_obstruction` and this leak are the two halves
  of the `c = b` dilemma.
* `SatClSStepAt` — the corrected step at a fixed premise-side component list;
  `satClSStep_iff_at` (the uniform step is the conjunction of its instances),
  `satClSStepAt_nil_iff` (at the empty list it is exactly `SatClStep`, which is
  the precise sense in which the corrected step is a uniform strengthening), and
  `satClSStepAt_of_satClStep` (if the component were automatic for saturated
  derivations, the corrected step would follow from the original; §3/§5 show it
  is not automatic).
* `input_endform_exact` — `GbMDLInput`'s decomposition
  `InputTransfer ↔ (∀ k, SatClStep k) ∧ InputSatCl`, restated at this module's
  interface.
* `satClStep_and_inputSatCl_of_singleCut` — single-cut admissibility yields
  exactly those two factors (and not the component-carrying step).
* `singleCut_of_satClSStep_and_inputSatCl`,
  `inputTransfer_of_satClSStep_and_inputSatCl`,
  `inputTransfer_of_satClSStep_and_inputSatClDer`,
  `gderiv_of_satClSStep_and_inputSatCl`,
  `gderiv_of_satClSStep_and_inputSatClDer` — **the combined endform**: the
  component-carrying step for all ranks together with the sibling module's input
  closure gives cut elimination for every cumulative `Der true` derivation.
* `singleCut_iff_satClSStep_and_inputSatCl_of_component` — the exact gap in
  conditional form: if the component were a consequence of saturation for every
  derivation, the equivalence would hold; `satCl_not_satClS` refutes the
  proviso, and the `c = b` obstruction locates where the standard reduction
  fails.

## What remains, exactly

1. **The component-carrying rank step `SatClSStep`.**  §2 carries the invariant
   through the local nested shapes at the merge level and states the interface
   `nestedLReduct_satCl_of_reducts`; §6 states the uniform endform at a fixed
   component list (`SatClSStepAt`), shows that at the empty list it is exactly
   `SatClStep`, and proves the combined input-side endform with `GbMDLInput`.
   The full size induction is **blocked at the `c = b` position** and is *not*
   delivered here.  The precise obstruction is kernel-checked: the two-sided
   inner hypothesis would need `SeqAvoid S Γ₁ (a :: b :: Δ₁)` at the inner cut,
   which is false when `b ∈ S` (`nested_ctx_obstruction`), while without it the
   re-fired `→R` of `permuteR_sImpR` has tail `(b :: Δ₁) ++ S` and violates
   `NoCopy b` for every inner reduct (`permuteR_sImpR_nested_leak`).  Closing
   `SatClSStep` therefore needs a different reduction strategy — e.g. an
   innermost-first/strong induction on `k` that eliminates the inner cut before
   commuting, or a position-sensitive invariant — not the standard
   `cutElim_size` case matrix with an extra conjunct.
2. **The `c = b` position.**  In `permuteR_sImpR` applied to
   `L = u' : Γ₁ ⊢ a :: b :: Δ₁`, the re-fired `→R` has tail `(b :: Δ₁) ++ S`; the
   inner cut formula sits in the left premise's own right context, so even
   `NoCopy b` of that reduct is unavailable from sibling conclusion-context
   avoidance alone.  A conclusion-context component therefore cannot be
   formulated uniformly over `sub b`; only the premise-side `NoCopyAll (sub b)`
   survives as a necessary condition (§2), and §5 shows it is not implied.
3. **The endgame.**  Once the strengthened step `SatClSStep` is available for
   all `k`, `satClStep_of_satClSStep` recovers `SatClStep`,
   `gderiv_cut_elimination_of_satClSStep` is the unconditional endform, and §6
   composes the step with `GbMDLInput`: `singleCut_of_satClSStep_and_inputSatCl`,
   `inputTransfer_of_satClSStep_and_inputSatCl` (and its `InputSatClDer` form)
   and `gderiv_of_satClSStep_and_inputSatCl` deliver cut elimination for every
   cumulative `Der true` derivation from the two remaining inputs.  This module
   proves that composition, not the step itself.

Axiom profile: every declaration uses only a subset of
`[propext, Quot.sound]` (`#print axioms`; no `Classical.choice`, no semantic
ingredient, no `cut_admissible`).  No `sorry`/`admit`/`axiom`/`native_decide`.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLNestedCut

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInput

/-! ## 1. The two closure components and their structural theory -/

/-- The premise-side component: every formula of `S` is avoided by every
explicit tail of `t`.  Pointwise this is `NoCopy`, bundled over a list. -/
def NoCopyAll {c : Bool} {Γ Δ : List Formula} (S : List Formula) (t : SDer c Γ Δ) : Prop :=
  ∀ a ∈ S, NoCopy a t

theorem noCopyAll_mono_iff {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ)
    {S : List Formula} {Γ' Δ' : List Formula}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    (NoCopyAll S (SDer.mono t hΓ hΔ) ↔ NoCopyAll S t) := by
  constructor
  · intro h a ha
    exact (noCopy_mono_iff (a := a) t hΓ hΔ).mp (h a ha)
  · intro h a ha
    exact (noCopy_mono_iff (a := a) t hΓ hΔ).mpr (h a ha)

theorem noCopyAll_congr_iff {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ)
    {S : List Formula} (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    (NoCopyAll S (SDer.congr t hΓ hΔ) ↔ NoCopyAll S t) :=
  noCopyAll_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem noCopyAll_mono {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ)
    {S : List Formula} (h : NoCopyAll S t) {Γ' Δ' : List Formula}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    NoCopyAll S (SDer.mono t hΓ hΔ) :=
  (noCopyAll_mono_iff t hΓ hΔ).mpr h

theorem noCopyAll_congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ)
    {S : List Formula} (h : NoCopyAll S t) (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ')
    (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') : NoCopyAll S (SDer.congr t hΓ hΔ) :=
  (noCopyAll_congr_iff t hΓ hΔ).mpr h

/-- `NoCopyAll` distributes over the merged cut: it holds of the merge exactly
when it holds of both premises. -/
theorem noCopyAll_merge_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    {S : List Formula} (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    (NoCopyAll S (SDer.merge s1 s2) ↔ NoCopyAll S s1 ∧ NoCopyAll S s2) := by
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · exact ((noCopy_merge_iff s1 s2).mp (h c hc)).1
    · exact ((noCopy_merge_iff s1 s2).mp (h c hc)).2
  · intro h c hc
    exact (noCopy_merge_iff s1 s2).mpr ⟨h.1 c hc, h.2 c hc⟩

/-- `NoCopy` unfolds at a cut node.  The recursive definition does not reduce
under projection notation, so this equation is used explicitly throughout. -/
theorem noCopy_sCut_iff {Γ Δ : List Formula} {a c : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ))
    (v : SDer true (a :: Γ) Δ) :
    (NoCopy c (SDer.sCut hc u v) ↔ NoCopy c u ∧ NoCopy c v) := by
  simp only [NoCopy]

/-- `NoCopyAll` unfolds at a cut node: both premises must avoid every formula of
`S`. -/
theorem noCopyAll_cut_iff {Γ Δ : List Formula} {a : Formula} {S : List Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ))
    (v : SDer true (a :: Γ) Δ) :
    (NoCopyAll S (SDer.sCut hc u v) ↔ NoCopyAll S u ∧ NoCopyAll S v) := by
  constructor
  · intro h
    exact ⟨fun c hc' => (noCopy_sCut_iff hc u v).mp (h c hc') |>.1,
      fun c hc' => (noCopy_sCut_iff hc u v).mp (h c hc') |>.2⟩
  · intro h c hc'
    exact (noCopy_sCut_iff hc u v).mpr ⟨h.1 c hc', h.2 c hc'⟩

/-- Every rule clause of `NoCopy` is a premise-side condition: it mentions the
rule's explicit *premise* tail and the premises' `NoCopy` only, never a
conclusion context.  These are the rule-by-rule unfoldings; `noCopy_sCut_iff`
above is the cut case. -/
theorem noCopy_ax {c : Bool} {Γ Δ : List Formula} {p : Nat}
    {h1 : Formula.atom p ∈ Γ} {h2 : Formula.atom p ∈ Δ} {a : Formula} :
    (NoCopy a (SDer.ax h1 h2 : SDer c Γ Δ) ↔ True) := by
  simp only [NoCopy]

theorem noCopy_botL {c : Bool} {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ}
    {a : Formula} :
    (NoCopy a (SDer.botL hb : SDer c Γ Δ) ↔ True) := by
  simp only [NoCopy]

theorem noCopy_sImpL_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {x y a : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ} :
    (NoCopy a (SDer.sImpL hm hsub s1 s2) ↔ a ∉ Γ₁ ∧ NoCopy a s1 ∧ NoCopy a s2) := by
  simp only [NoCopy]

theorem noCopy_sImpR_iff {c : Bool} {Γ Δ Δ₁ : List Formula} {x y a : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)} :
    (NoCopy a (SDer.sImpR hm hsub s) ↔ a ∉ Δ₁ ∧ NoCopy a s) := by
  simp only [NoCopy]

theorem noCopy_sFour_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {b a : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c Γ₁ [b]} :
    (NoCopy a (SDer.sFour hm hsub s) ↔ a ∉ Γ₁ ∧ NoCopy a s) := by
  simp only [NoCopy]

theorem noCopy_sT_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {b a : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ} :
    (NoCopy a (SDer.sT hm hsub s) ↔ a ∉ Γ₁ ∧ NoCopy a s) := by
  simp only [NoCopy]

theorem noCopy_sMon_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ a : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    (NoCopy a (SDer.sMon h1 h2 hsub s1 s2 s3) ↔
      a ∉ Γ₁ ∧ NoCopy a s1 ∧ NoCopy a s2 ∧ NoCopy a s3) := by
  simp only [NoCopy]

theorem noCopy_sD1_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ a : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []} :
    (NoCopy a (SDer.sD1 (Δ := Δ) h1 hsub s) ↔ a ∉ Γ₁ ∧ NoCopy a s) := by
  simp only [NoCopy]

theorem noCopy_sD2_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ a : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    (NoCopy a (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) ↔
      a ∉ Γ₁ ∧ NoCopy a s1 ∧ NoCopy a s2 ∧ NoCopy a s3) := by
  simp only [NoCopy]

/-- The conclusion-side component: every formula of `S` is absent from both
conclusion contexts. -/
def SeqAvoid (S : List Formula) (Γ Δ : List Formula) : Prop :=
  ∀ a ∈ S, a ∉ Γ ∧ a ∉ Δ

/-- The component list is closed under immediate subformulas; `sub φ` always is
(`subClosed_sub`).  This is what makes `boxes` admissible below. -/
def SubClosed (S : List Formula) : Prop :=
  ∀ x ∈ S, ∀ y ∈ kids x, y ∈ S

theorem subClosed_sub (φ : Formula) : SubClosed (sub φ) :=
  fun x hx y hy => sub_closed φ x hx y hy

/-- Membership in the subformula closure of an atom. -/
theorem mem_sub_atom {p : Nat} {c : Formula} (h : c ∈ sub (Formula.atom p)) :
    c = Formula.atom p := by
  simpa only [sub, List.mem_singleton] using h

/-- Membership in the subformula closure of an implication, peeled once. -/
theorem mem_sub_imp {x y c : Formula} (h : c ∈ sub (Formula.imp x y)) :
    c = Formula.imp x y ∨ c ∈ sub x ∨ c ∈ sub y := by
  simpa only [sub, List.mem_cons, List.mem_append] using h

/-- Bundling `NoCopyAll` over a concatenated list. -/
theorem noCopyAll_append_iff {S T : List Formula} {c : Bool} {Γ Δ : List Formula}
    (t : SDer c Γ Δ) :
    (NoCopyAll (S ++ T) t ↔ NoCopyAll S t ∧ NoCopyAll T t) := by
  constructor
  · intro h
    exact ⟨fun a ha => h a (List.mem_append_left _ ha),
      fun a ha => h a (List.mem_append_right _ ha)⟩
  · intro h a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h.1 a ha
    · exact h.2 a ha

theorem seqAvoid_append {S Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    (h1 : SeqAvoid S Γ₁ Δ₁) (h2 : SeqAvoid S Γ₂ Δ₂) :
    SeqAvoid S (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) := by
  intro a ha
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (h1 a ha).1 h
    · exact (h2 a ha).1 h
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact (h1 a ha).2 h
    · exact (h2 a ha).2 h

theorem seqAvoid_mono {S Γ Δ Γ' Δ' : List Formula} (h : SeqAvoid S Γ Δ)
    (hΓ : ∀ x ∈ Γ', x ∈ Γ) (hΔ : ∀ x ∈ Δ', x ∈ Δ) : SeqAvoid S Γ' Δ' :=
  fun a ha => ⟨fun hx => (h a ha).1 (hΓ a hx), fun hx => (h a ha).2 (hΔ a hx)⟩

theorem seqAvoid_cons_iff {S : List Formula} {a : Formula} {Γ Δ : List Formula} :
    SeqAvoid S (a :: Γ) Δ ↔ a ∉ S ∧ SeqAvoid S Γ Δ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro haS
      exact (h a haS).1 List.mem_cons_self
    · intro c hc
      exact ⟨fun hmem => (h c hc).1 (List.mem_cons_of_mem _ hmem),
        fun hmem => (h c hc).2 hmem⟩
  · intro h c hc
    obtain ⟨hne, hrest⟩ := h
    refine ⟨fun hmem => ?_, (hrest c hc).2⟩
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hne hc
    · exact (hrest c hc).1 hmem

theorem isBoxB_eq_true {x : Formula} :
    isBoxB x = true ↔ ∃ y, x = Formula.box y := by
  cases x with
  | atom p =>
      constructor
      · intro h; simp [isBoxB] at h
      · rintro ⟨y, hy⟩; cases hy
  | bot =>
      constructor
      · intro h; simp [isBoxB] at h
      · rintro ⟨y, hy⟩; cases hy
  | imp a b =>
      constructor
      · intro h; simp [isBoxB] at h
      · rintro ⟨y, hy⟩; cases hy
  | box a =>
      constructor
      · intro _; exact ⟨a, rfl⟩
      · intro _; rfl
  | ob a b =>
      constructor
      · intro h; simp [isBoxB] at h
      · rintro ⟨y, hy⟩; cases hy

/-- Boxed contexts: `boxes Γ ⊆ Γ`, so conclusion-context avoidance passes to the
boxed contexts. -/
theorem seqAvoid_boxes {S Γ Δ : List Formula}
    (h : SeqAvoid S Γ Δ) : SeqAvoid S (boxes Γ) (boxes Δ) :=
  fun c hc => ⟨fun hmem => (h c hc).1 (mem_boxes.mp hmem).1,
    fun hmem => (h c hc).2 (mem_boxes.mp hmem).1⟩

/-- The two-sided component pair: the derivation avoids `S` in every explicit
tail (premise side) and its conclusion contexts avoid `S` (conclusion side).
This is the predicate pair the nested-cut discussion calls for; the conclusion
side is available as a component but is *not* implied by saturation (§5). -/
def FreeAll (S : List Formula) {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) : Prop :=
  NoCopyAll S t ∧ SeqAvoid S Γ Δ

theorem freeAll_noCopyAll {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : FreeAll S t) : NoCopyAll S t := h.1

theorem freeAll_seqAvoid {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : FreeAll S t) : SeqAvoid S Γ Δ := h.2

/-- Weakening forgets a conclusion-side component: if the widened derivation is
`FreeAll`, so is the original (the widened conclusion contexts contain the
originals).  The converse fails, which is why the pair has no `mono_iff`. -/
theorem freeAll_of_mono {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    (t : SDer c Γ Δ) {Γ' Δ' : List Formula}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ')
    (h : FreeAll S (SDer.mono t hΓ hΔ)) : FreeAll S t :=
  ⟨(noCopyAll_mono_iff t hΓ hΔ).mp h.1,
   seqAvoid_mono h.2 (fun x hx => hΓ x hx) (fun x hx => hΔ x hx)⟩

theorem freeAll_congr_iff {S : List Formula} {c : Bool} {Γ Δ Γ' Δ' : List Formula}
    (t : SDer c Γ Δ) (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    (FreeAll S (SDer.congr t hΓ hΔ) ↔ FreeAll S t) := by
  constructor
  · intro h
    exact ⟨(noCopyAll_congr_iff t hΓ hΔ).mp h.1,
      seqAvoid_mono h.2 (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)⟩
  · intro h
    exact ⟨(noCopyAll_congr_iff t hΓ hΔ).mpr h.1,
      seqAvoid_mono h.2 (fun x hx => (hΓ x).mpr hx) (fun x hx => (hΔ x).mpr hx)⟩

/-- The pair unfolds at a merged cut: both premises' premise sides and both
premises' conclusion sides, with the merged conclusion contexts supplied by
`seqAvoid_append`. -/
theorem freeAll_merge_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    {S : List Formula} (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    (FreeAll S (SDer.merge s1 s2) ↔
      NoCopyAll S s1 ∧ NoCopyAll S s2 ∧ SeqAvoid S Γ₁ Δ₁ ∧ SeqAvoid S Γ₂ Δ₂) := by
  constructor
  · intro h
    obtain ⟨hn, hs⟩ := h
    obtain ⟨h1, h2⟩ := (noCopyAll_merge_iff s1 s2).mp hn
    exact ⟨h1, h2,
      seqAvoid_mono hs (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_left _ hx),
      seqAvoid_mono hs (fun x hx => List.mem_append_right _ hx)
        (fun x hx => List.mem_append_right _ hx)⟩
  · intro h
    exact ⟨(noCopyAll_merge_iff s1 s2).mpr ⟨h.1, h.2.1⟩,
      seqAvoid_append h.2.2.1 h.2.2.2⟩

/-- The pair unfolds at a cut node. -/
theorem freeAll_sCut_iff {Γ Δ : List Formula} {a : Formula} {S : List Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ))
    (v : SDer true (a :: Γ) Δ) :
    (FreeAll S (SDer.sCut hc u v) ↔
      NoCopyAll S u ∧ NoCopyAll S v ∧ SeqAvoid S Γ Δ) := by
  constructor
  · intro h
    obtain ⟨hn, hs⟩ := h
    obtain ⟨h1, h2⟩ := (noCopyAll_cut_iff hc u v).mp hn
    exact ⟨h1, h2, hs⟩
  · intro h
    exact ⟨(noCopyAll_cut_iff hc u v).mpr ⟨h.1, h.2.1⟩, h.2.2⟩


/-! ## 2. The nested shapes: canonical reducts, characterisation, closure -/

/-- The canonical left-nested reduct (the merge-level shape of
`GbMDLCutElim.permuteL_sCut`): the inner cut on `b` is replaced by the two
`a`-cuts of the nested premises against `R` (merges), then cut on `b`.  The
exchange `b`/`a` in `Δ₁` is the `permuteL_sCut` congruence. -/
def nestedLReduct {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂) : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) :=
  SDer.sCut rfl
    (SDer.merge
      (SDer.congr u (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ₁ z)) R)
    (SDer.merge v R)

/-- The `SatCl` obligation of the left-nested reduct, unfolded into the two
premise derivations of the new cut on `b`. -/
theorem nestedLReduct_satCl_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂) :
    SatCl (nestedLReduct u v R) ↔
      NoCopyAll (sub b)
          (SDer.merge (SDer.congr u (fun _ => Iff.rfl)
            (fun z => mem_cons_swap b a Δ₁ z)) R) ∧
      NoCopyAll (sub b) (SDer.merge v R) ∧
      SatCl (SDer.merge (SDer.congr u (fun _ => Iff.rfl)
        (fun z => mem_cons_swap b a Δ₁ z)) R) ∧
      SatCl (SDer.merge v R) := by
  rw [nestedLReduct, satCl_cut]
  constructor
  · intro h
    exact ⟨fun c hc => (h.1 c hc).1, fun c hc => (h.1 c hc).2, h.2.1, h.2.2⟩
  · intro h
    exact ⟨fun c hc => ⟨h.1 c hc, h.2.1 c hc⟩, h.2.2.1, h.2.2.2⟩

/-- **The sibling component is necessary.**  `SatCl` of the nested reduct already
forces the sibling premise `R` to avoid the whole subformula closure of `b`; no
hypothesis beyond the reduct's own `SatCl` is needed. -/
theorem nestedLReduct_satCl_imp_sibling {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂) (h : SatCl (nestedLReduct u v R)) :
    NoCopyAll (sub b) R := by
  intro c hc
  have h1 := (nestedLReduct_satCl_iff u v R).mp h
  have h2 : NoCopy c (SDer.merge (SDer.congr u (fun _ => Iff.rfl)
      (fun z => mem_cons_swap b a Δ₁ z)) R) := h1.1 c hc
  exact ((noCopy_merge_iff _ R).mp h2).2

/-- **The components are sufficient.**  The left-nested reduct is `SatCl` once
both premises and the sibling are saturated and carry the two closure components:
the parent-side `NoCopyAll (sub a)` (consumed by the two merges on `a`) and the
inner-side `NoCopyAll (sub b)` (consumed by the new cut on `b`). -/
theorem nestedLReduct_satCl_of_components {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂)
    (hau : NoCopyAll (sub a) u) (hav : NoCopyAll (sub a) v) (haR : NoCopyAll (sub a) R)
    (hbu : NoCopyAll (sub b) u) (hbv : NoCopyAll (sub b) v) (hbR : NoCopyAll (sub b) R)
    (huS : SatCl u) (hvS : SatCl v) (hRS : SatCl R) :
    SatCl (nestedLReduct u v R) := by
  have hau' : NoCopyAll (sub a) (SDer.congr u (fun _ => Iff.rfl)
      (fun z => mem_cons_swap b a Δ₁ z)) :=
    (noCopyAll_congr_iff u (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ₁ z)).mpr hau
  have hbu' : NoCopyAll (sub b) (SDer.congr u (fun _ => Iff.rfl)
      (fun z => mem_cons_swap b a Δ₁ z)) :=
    (noCopyAll_congr_iff u (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ₁ z)).mpr hbu
  have hu'S : SatCl (SDer.congr u (fun _ => Iff.rfl)
      (fun z => mem_cons_swap b a Δ₁ z)) :=
    satCl_congr u huS (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ₁ z)
  rw [nestedLReduct, satCl_cut]
  refine ⟨fun c hc => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (noCopy_merge_iff _ R).mpr ⟨hbu' c hc, hbR c hc⟩
  · exact (noCopy_merge_iff v R).mpr ⟨hbv c hc, hbR c hc⟩
  · exact satCl_merge (fun c hc => ⟨hau' c hc, haR c hc⟩) hu'S hRS
  · exact satCl_merge (fun c hc => ⟨hav c hc, haR c hc⟩) hvS hRS

/-- The exact residual form of the left-nested obligation: with the parent-side
and inner-side closure of the premises fixed, the reduct is saturated iff the
sibling `R` also carries the inner-side component. -/
theorem nestedLReduct_satCl_iff_sibling {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂)
    (hau : NoCopyAll (sub a) u) (hav : NoCopyAll (sub a) v) (haR : NoCopyAll (sub a) R)
    (hbu : NoCopyAll (sub b) u) (hbv : NoCopyAll (sub b) v)
    (huS : SatCl u) (hvS : SatCl v) (hRS : SatCl R) :
    (SatCl (nestedLReduct u v R) ↔ NoCopyAll (sub b) R) :=
  ⟨nestedLReduct_satCl_imp_sibling u v R,
   fun hbR => nestedLReduct_satCl_of_components u v R hau hav haR hbu hbv hbR huS hvS hRS⟩

/-- The merge-level interface of the K-based commutation: if the two
`a`-elimination reducts carry the premise-side component and `SatCl`, the nested
cut on `b` closes.  This is what a strengthened inner induction hypothesis would
have to supply (`GbMDLCutElim.cutElim_size` returns only cut-rank bounds). -/
theorem nestedLReduct_satCl_of_reducts {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {b : Formula}
    (U : SDer true (Γ₁ ++ Γ₂) (b :: Δ₁ ++ Δ₂))
    (V : SDer true (b :: Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂))
    (hU : NoCopyAll (sub b) U) (hV : NoCopyAll (sub b) V)
    (hUS : SatCl U) (hVS : SatCl V) :
    SatCl (SDer.sCut rfl U V) :=
  (satCl_cut rfl U V).mpr ⟨fun c hc => ⟨hU c hc, hV c hc⟩, hUS, hVS⟩

/-- A nested left cut closes for `SatCl` alone when the inner cut formula is a
subformula of the eliminated formula: the parent's closure at `sub a` then covers
`sub b` by `sub_sub`.  This is the fragment that needs no extra component. -/
theorem nestedLReduct_satCl_of_mem_sub {Γ₁ Δ₁ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₁) Δ₁) (hba : b ∈ sub a)
    (h : SatCl (SDer.sCut rfl (SDer.sCut rfl u v) R)) :
    SatCl (nestedLReduct u v R) := by
  have hpar := (satCl_cut rfl (SDer.sCut rfl u v) R).mp h
  have hinner := (satCl_cut rfl u v).mp hpar.2.1
  refine nestedLReduct_satCl_of_components u v R ?_ ?_ ?_ ?_ ?_ ?_
    hinner.2.1 hinner.2.2 hpar.2.2
  · intro c hc
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 c hc).1).1
  · intro c hc
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 c hc).1).2
  · intro c hc
    exact (hpar.1 c hc).2
  · intro c hc
    exact (hinner.1 c hc).1
  · intro c hc
    exact (hinner.1 c hc).2
  · intro c hc
    exact (hpar.1 c (sub_sub hba hc)).2

/-- The canonical right-nested reduct (the merge-level shape of
`GbMDLCutElim.permuteR_sCut`): the nested premises are merged against the left
premise `L` and the result is cut on `b`. -/
def nestedRReduct {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁)) : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) :=
  SDer.sCut rfl
    (SDer.congr (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z)))
    (SDer.congr
      (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)))
      (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b) (x := z)) (fun _ => Iff.rfl))

/-- The `SatCl` obligation of the right-nested reduct, unfolded. -/
theorem nestedRReduct_satCl_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁)) :
    SatCl (nestedRReduct u v L) ↔
      NoCopyAll (sub b)
          (SDer.congr (SDer.merge L u) (fun _ => Iff.rfl)
            (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))) ∧
      NoCopyAll (sub b)
          (SDer.congr
            (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z)
              (fun _ => Iff.rfl)))
            (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b) (x := z))
            (fun _ => Iff.rfl)) ∧
      SatCl (SDer.congr (SDer.merge L u) (fun _ => Iff.rfl)
        (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))) ∧
      SatCl (SDer.congr
        (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z)
          (fun _ => Iff.rfl)))
        (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b) (x := z))
        (fun _ => Iff.rfl)) := by
  rw [nestedRReduct, satCl_cut]
  constructor
  · intro h
    exact ⟨fun c hc => (h.1 c hc).1, fun c hc => (h.1 c hc).2, h.2.1, h.2.2⟩
  · intro h
    exact ⟨fun c hc => ⟨h.1 c hc, h.2.1 c hc⟩, h.2.2.1, h.2.2.2⟩

/-- **Necessity for the right-nested shape**: the sibling premise `L` must avoid
`sub b`. -/
theorem nestedRReduct_satCl_imp_sibling {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁)) (h : SatCl (nestedRReduct u v L)) :
    NoCopyAll (sub b) L := by
  intro c hc
  have h1 := (nestedRReduct_satCl_iff u v L).mp h
  have h2 : NoCopy c (SDer.congr (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))) := h1.1 c hc
  have h3 : NoCopy c (SDer.merge L u) :=
    (noCopy_congr_iff (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))).mp h2
  exact ((noCopy_merge_iff L u).mp h3).1

/-- **The components are sufficient for the right-nested shape.** -/
theorem nestedRReduct_satCl_of_components {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁))
    (hau : NoCopyAll (sub a) u) (hav : NoCopyAll (sub a) v) (haL : NoCopyAll (sub a) L)
    (hbu : NoCopyAll (sub b) u) (hbv : NoCopyAll (sub b) v) (hbL : NoCopyAll (sub b) L)
    (huS : SatCl u) (hvS : SatCl v) (hLS : SatCl L) :
    SatCl (nestedRReduct u v L) := by
  have hav' : NoCopyAll (sub a) (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z)
      (fun _ => Iff.rfl)) :=
    (noCopyAll_congr_iff v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)).mpr hav
  have hbv' : NoCopyAll (sub b) (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z)
      (fun _ => Iff.rfl)) :=
    (noCopyAll_congr_iff v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)).mpr hbv
  have hv'S : SatCl (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z)
      (fun _ => Iff.rfl)) :=
    satCl_congr v hvS (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)
  have huS' : SatCl (SDer.congr (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))) :=
    satCl_congr (SDer.merge L u)
      (satCl_merge (fun c hc => ⟨haL c hc, hau c hc⟩) hLS huS)
      (fun _ => Iff.rfl) (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))
  have hvS' : SatCl (SDer.congr
      (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)))
      (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b) (x := z))
      (fun _ => Iff.rfl)) :=
    satCl_congr (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z)
        (fun _ => Iff.rfl)))
      (satCl_merge (fun c hc => ⟨haL c hc, hav' c hc⟩) hLS hv'S)
      (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b) (x := z)) (fun _ => Iff.rfl)
  rw [nestedRReduct, satCl_cut]
  refine ⟨fun c hc => ⟨?_, ?_⟩, huS', hvS'⟩
  · exact (noCopy_congr_iff (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))).mpr
      ((noCopy_merge_iff L u).mpr ⟨hbL c hc, hbu c hc⟩)
  · exact (noCopy_congr_iff
      (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)))
      (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b) (x := z))
      (fun _ => Iff.rfl)).mpr ((noCopy_merge_iff L _).mpr ⟨hbL c hc, hbv' c hc⟩)

/-- The exact residual form of the right-nested obligation. -/
theorem nestedRReduct_satCl_iff_sibling {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁))
    (hau : NoCopyAll (sub a) u) (hav : NoCopyAll (sub a) v) (haL : NoCopyAll (sub a) L)
    (hbu : NoCopyAll (sub b) u) (hbv : NoCopyAll (sub b) v)
    (huS : SatCl u) (hvS : SatCl v) (hLS : SatCl L) :
    (SatCl (nestedRReduct u v L) ↔ NoCopyAll (sub b) L) :=
  ⟨nestedRReduct_satCl_imp_sibling u v L,
   fun hbL => nestedRReduct_satCl_of_components u v L hau hav haL hbu hbv hbL huS hvS hLS⟩

/-- The merge-level interface of the right-nested commutation. -/
theorem nestedRReduct_satCl_of_reducts {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {b : Formula}
    (U : SDer true (Γ₁ ++ Γ₂) (b :: Δ₁ ++ Δ₂))
    (V : SDer true (b :: Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂))
    (hU : NoCopyAll (sub b) U) (hV : NoCopyAll (sub b) V)
    (hUS : SatCl U) (hVS : SatCl V) :
    SatCl (SDer.sCut rfl U V) :=
  (satCl_cut rfl U V).mpr ⟨fun c hc => ⟨hU c hc, hV c hc⟩, hUS, hVS⟩

/-- The right-nested fragment covered by `SatCl` alone: the inner cut formula is
a subformula of the eliminated one. -/
theorem nestedRReduct_satCl_of_mem_sub {Γ₁ Δ₁ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₁) (b :: Δ₁)) (v : SDer true (b :: a :: Γ₁) Δ₁)
    (L : SDer true Γ₁ (a :: Δ₁)) (hba : b ∈ sub a)
    (h : SatCl (SDer.sCut rfl L (SDer.sCut rfl u v))) :
    SatCl (nestedRReduct u v L) := by
  have hpar := (satCl_cut rfl L (SDer.sCut rfl u v)).mp h
  have hinner := (satCl_cut rfl u v).mp hpar.2.2
  refine nestedRReduct_satCl_of_components u v L ?_ ?_ ?_ ?_ ?_ ?_
    hinner.2.1 hinner.2.2 hpar.2.1
  · intro c hc
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 c hc).2).1
  · intro c hc
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 c hc).2).2
  · intro c hc
    exact (hpar.1 c hc).1
  · intro c hc
    exact (hinner.1 c hc).1
  · intro c hc
    exact (hinner.1 c hc).2
  · intro c hc
    exact (hpar.1 c (sub_sub hba hc)).1

/-! ## 3. The sibling component is not implied: an explicit configuration -/

/-- Left premise of the inner cut: `atom 0, atom 2, □atom 0 ⊢ atom 0, atom 1 → atom 2, atom 0`. -/
def nestedU : SDer true
    [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)]
    [Formula.atom 0, Formula.imp (Formula.atom 1) (Formula.atom 2), Formula.atom 0] :=
  SDer.ax (p := 0) (by simp) (by simp)

/-- Right premise of the inner cut: `atom 0, atom 0, atom 2, □atom 0 ⊢ atom 1 → atom 2, atom 0`,
by `→R` with an empty tail (so it copies nothing). -/
def nestedV : SDer true
    [Formula.atom 0, Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)]
    [Formula.imp (Formula.atom 1) (Formula.atom 2), Formula.atom 0] :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 2)
    (Γ := [Formula.atom 0, Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)])
    (Δ := [Formula.imp (Formula.atom 1) (Formula.atom 2), Formula.atom 0])
    (Δ₁ := []) (by simp) (by simp)
    (SDer.ax (p := 2) (by simp) (by simp))

/-- The sibling premise: `atom 1 → atom 2, atom 0, atom 2, □atom 0 ⊢ atom 0`, by `T`
whose explicit tail is `[atom 0]` — it copies the inner cut formula `atom 0` into
a tail while avoiding the parent formula `atom 1 → atom 2`. -/
def nestedR : SDer true
    (Formula.imp (Formula.atom 1) (Formula.atom 2) ::
      [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)]) [Formula.atom 0] :=
  SDer.sT (b := Formula.atom 0) (Γ₁ := [Formula.atom 0])
    (by simp) (by simp)
    (SDer.ax (p := 0) (by simp) (by simp))

theorem nestedU_satCl : SatCl nestedU := by
  unfold nestedU
  simp only [SatCl]

theorem nestedV_satCl : SatCl nestedV := by
  unfold nestedV
  simp only [SatCl]

theorem nestedR_satCl : SatCl nestedR := by
  unfold nestedR
  simp only [SatCl]

theorem nestedU_noCopy_zero : NoCopy (Formula.atom 0) nestedU := by
  unfold nestedU
  simp only [NoCopy]

theorem nestedV_noCopy_zero : NoCopy (Formula.atom 0) nestedV := by
  unfold nestedV
  simp [NoCopy]

theorem nestedR_not_noCopy_zero : ¬ NoCopy (Formula.atom 0) nestedR := by
  unfold nestedR
  simp only [NoCopy]
  intro h
  exact h.1 List.mem_cons_self

theorem nestedU_noCopy_imp : NoCopy (Formula.imp (Formula.atom 1) (Formula.atom 2)) nestedU := by
  unfold nestedU
  simp only [NoCopy]

theorem nestedV_noCopy_imp : NoCopy (Formula.imp (Formula.atom 1) (Formula.atom 2)) nestedV := by
  unfold nestedV
  simp [NoCopy]

theorem nestedR_noCopy_imp : NoCopy (Formula.imp (Formula.atom 1) (Formula.atom 2)) nestedR := by
  unfold nestedR
  simp only [NoCopy]
  refine ⟨?_, trivial⟩
  intro h
  simp only [List.mem_singleton] at h
  cases h

theorem nestedU_noCopy_one : NoCopy (Formula.atom 1) nestedU := by
  unfold nestedU
  simp only [NoCopy]

theorem nestedV_noCopy_one : NoCopy (Formula.atom 1) nestedV := by
  unfold nestedV
  simp [NoCopy]

theorem nestedR_noCopy_one : NoCopy (Formula.atom 1) nestedR := by
  unfold nestedR
  simp only [NoCopy]
  refine ⟨?_, trivial⟩
  intro h
  simp only [List.mem_singleton] at h
  cases h

theorem nestedU_noCopy_two : NoCopy (Formula.atom 2) nestedU := by
  unfold nestedU
  simp only [NoCopy]

theorem nestedV_noCopy_two : NoCopy (Formula.atom 2) nestedV := by
  unfold nestedV
  simp [NoCopy]

theorem nestedR_noCopy_two : NoCopy (Formula.atom 2) nestedR := by
  unfold nestedR
  simp only [NoCopy]
  refine ⟨?_, trivial⟩
  intro h
  simp only [List.mem_singleton] at h
  cases h

/-- **Every premise-side input of the nested commutation holds**: the inner cut
on `atom 0` is `SatCl`, the parent's closure at `sub (atom 1 → atom 2)` holds, and
so does the sibling's `NoCopy` of the parent formula. -/
theorem nested_parent_satCl :
    SatCl (SDer.sCut rfl (SDer.sCut rfl nestedU nestedV) nestedR) := by
  rw [satCl_cut]
  refine ⟨?_, ?_, nestedR_satCl⟩
  · intro c hc
    rcases mem_sub_imp hc with rfl | hc | hc
    · exact ⟨(noCopy_sCut_iff rfl nestedU nestedV).mpr
        ⟨nestedU_noCopy_imp, nestedV_noCopy_imp⟩, nestedR_noCopy_imp⟩
    · rcases mem_sub_atom hc with rfl
      exact ⟨(noCopy_sCut_iff rfl nestedU nestedV).mpr
        ⟨nestedU_noCopy_one, nestedV_noCopy_one⟩, nestedR_noCopy_one⟩
    · rcases mem_sub_atom hc with rfl
      exact ⟨(noCopy_sCut_iff rfl nestedU nestedV).mpr
        ⟨nestedU_noCopy_two, nestedV_noCopy_two⟩, nestedR_noCopy_two⟩
  · rw [satCl_cut]
    refine ⟨?_, nestedU_satCl, nestedV_satCl⟩
    intro c hc
    rcases mem_sub_atom hc with rfl
    exact ⟨nestedU_noCopy_zero, nestedV_noCopy_zero⟩

theorem nested_parent_noCopy_a :
    NoCopy (Formula.imp (Formula.atom 1) (Formula.atom 2))
        (SDer.sCut rfl nestedU nestedV) ∧
      NoCopy (Formula.imp (Formula.atom 1) (Formula.atom 2)) nestedR :=
  ⟨(noCopy_sCut_iff rfl nestedU nestedV).mpr ⟨nestedU_noCopy_imp, nestedV_noCopy_imp⟩,
    nestedR_noCopy_imp⟩

theorem nestedR_not_noCopyAll_zero : ¬ NoCopyAll (sub (Formula.atom 0)) nestedR :=
  fun h => nestedR_not_noCopy_zero (h (Formula.atom 0) (self_mem_sub _))

/-- **The canonical left-nested reduct is not saturated**, although the nested
cut and the sibling premise are both saturated and every parent-side `NoCopy`
input holds. -/
theorem nested_canonical_reduct_not_satCl :
    ¬ SatCl (nestedLReduct nestedU nestedV nestedR) :=
  fun h => nestedR_not_noCopyAll_zero (nestedLReduct_satCl_imp_sibling nestedU nestedV nestedR h)

theorem nested_a_rank : rank (Formula.imp (Formula.atom 1) (Formula.atom 2)) = 0 + 1 := by
  simp [rank_imp, rank_atom]

theorem nested_b_rank : rank (Formula.atom 0) ≤ 0 := by
  simp [rank_atom]

theorem nestedU_scrk : scrk nestedU ≤ 0 := by
  unfold nestedU
  simp

theorem nestedV_scrk : scrk nestedV ≤ 0 := by
  unfold nestedV
  simp

theorem nestedR_scrk : scrk nestedR ≤ 0 := by
  unfold nestedR
  simp

/-- **The nested commutation's obligation fails on an explicit configuration.**
At cut ranks `rank a = 0 + 1` and `rank b ≤ 0`: the inner cut on `b = atom 0` and
the sibling premise are saturated, the parent's closure at `sub a` and the
parent-side `NoCopy a` all hold, yet the sibling copies `b` into a tail and the
canonical nested reduct is not `SatCl`.  So no proof of the nested shape can rely
on `SatCl` plus the parent's premise-side data alone: the component must be
carried explicitly by any closure of the K-based shape. -/
theorem nestedL_obligation_false :
    ∃ (a b : Formula) (Γ₁ Δ₁ Γ₂ Δ₂ : List Formula),
      ∃ (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
        (R : SDer true (a :: Γ₂) Δ₂),
        rank a = 0 + 1 ∧ rank b ≤ 0 ∧
        scrk u ≤ 0 ∧ scrk v ≤ 0 ∧ scrk R ≤ 0 ∧
        SatCl (SDer.sCut rfl u v) ∧ SatCl R ∧
        NoCopy a (SDer.sCut rfl u v) ∧ NoCopy a R ∧
        ¬ NoCopyAll (sub b) R ∧ ¬ SatCl (nestedLReduct u v R) := by
  refine ⟨Formula.imp (Formula.atom 1) (Formula.atom 2), Formula.atom 0,
    [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)], [Formula.atom 0],
    [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)], [Formula.atom 0],
    nestedU, nestedV, nestedR, ?_⟩
  refine ⟨nested_a_rank, nested_b_rank, nestedU_scrk, nestedV_scrk, nestedR_scrk,
    ?_, nestedR_satCl, nested_parent_noCopy_a.1, nested_parent_noCopy_a.2,
    nestedR_not_noCopyAll_zero, nested_canonical_reduct_not_satCl⟩
  rw [satCl_cut]
  refine ⟨?_, nestedU_satCl, nestedV_satCl⟩
  intro c hc
  rcases mem_sub_atom hc with rfl
  exact ⟨nestedU_noCopy_zero, nestedV_noCopy_zero⟩

/-! ## 4. The corrected invariant, its step, and the transfer -/

/-- The two-component invariant: saturation plus the premise-side closure of a
formula list `S` (the sibling component of a nested shape is the instance
`S = sub b`). -/
def SatClS (S : List Formula) {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) : Prop :=
  SatCl t ∧ NoCopyAll S t

theorem satClS_satCl {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : SatClS S t) : SatCl t := h.1

theorem satClS_noCopyAll {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : SatClS S t) : NoCopyAll S t := h.2

theorem satClS_mono_iff {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    (t : SDer c Γ Δ) {Γ' Δ' : List Formula}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    (SatClS S (SDer.mono t hΓ hΔ) ↔ SatClS S t) := by
  constructor
  · intro h
    exact ⟨(satCl_mono_iff t hΓ hΔ).mp h.1, (noCopyAll_mono_iff t hΓ hΔ).mp h.2⟩
  · intro h
    exact ⟨(satCl_mono_iff t hΓ hΔ).mpr h.1, (noCopyAll_mono_iff t hΓ hΔ).mpr h.2⟩

theorem satClS_congr_iff {S : List Formula} {c : Bool} {Γ Δ Γ' Δ' : List Formula}
    (t : SDer c Γ Δ) (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    (SatClS S (SDer.congr t hΓ hΔ) ↔ SatClS S t) :=
  satClS_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem satClS_mono {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    (t : SDer c Γ Δ) (h : SatClS S t) {Γ' Δ' : List Formula}
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    SatClS S (SDer.mono t hΓ hΔ) :=
  (satClS_mono_iff t hΓ hΔ).mpr h

theorem satClS_congr {S : List Formula} {c : Bool} {Γ Δ Γ' Δ' : List Formula}
    (t : SDer c Γ Δ) (h : SatClS S t) (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ')
    (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') : SatClS S (SDer.congr t hΓ hΔ) :=
  (satClS_congr_iff t hΓ hΔ).mpr h

/-- The pair unfolds at a merged cut: the closure at the cut formula's
subformula list, plus the pair at both premises. -/
theorem satClS_merge_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula} {S : List Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    (SatClS S (SDer.merge s1 s2) ↔
      (∀ b ∈ sub a, NoCopy b s1 ∧ NoCopy b s2) ∧ SatClS S s1 ∧ SatClS S s2) := by
  constructor
  · intro h
    obtain ⟨hcl, h1, h2⟩ := (satCl_merge_iff s1 s2).mp h.1
    obtain ⟨hn1, hn2⟩ := (noCopyAll_merge_iff s1 s2).mp h.2
    exact ⟨hcl, ⟨h1, hn1⟩, ⟨h2, hn2⟩⟩
  · intro h
    exact ⟨(satCl_merge_iff s1 s2).mpr ⟨h.1, h.2.1.1, h.2.2.1⟩,
      (noCopyAll_merge_iff s1 s2).mpr ⟨h.2.1.2, h.2.2.2⟩⟩

/-- The pair unfolds at a cut node. -/
theorem satClS_cut_iff {Γ Δ : List Formula} {a : Formula} {S : List Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ))
    (v : SDer true (a :: Γ) Δ) :
    (SatClS S (SDer.sCut hc u v) ↔
      (∀ b ∈ sub a, NoCopy b u ∧ NoCopy b v) ∧ SatClS S u ∧ SatClS S v) := by
  constructor
  · intro h
    obtain ⟨hcl, h1, h2⟩ := (satCl_cut hc u v).mp h.1
    obtain ⟨hn1, hn2⟩ := (noCopyAll_cut_iff hc u v).mp h.2
    exact ⟨hcl, ⟨h1, hn1⟩, ⟨h2, hn2⟩⟩
  · intro h
    exact ⟨(satCl_cut hc u v).mpr ⟨h.1, h.2.1.1, h.2.2.1⟩,
      (noCopyAll_cut_iff hc u v).mpr ⟨h.2.1.2, h.2.2.2⟩⟩

/-- **The pair is closed under the left-nested shape.**  The component set is
the union of the parent-side closure `sub a` and the inner-side closure `sub b`;
if both premises and the sibling carry it, so does the nested reduct. -/
theorem nestedLReduct_satClS {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂)
    (hu : SatClS (sub a ++ sub b) u) (hv : SatClS (sub a ++ sub b) v)
    (hR : SatClS (sub a ++ sub b) R) :
    SatClS (sub a ++ sub b) (nestedLReduct u v R) := by
  obtain ⟨hau, hbu⟩ := (noCopyAll_append_iff u).mp hu.2
  obtain ⟨hav, hbv⟩ := (noCopyAll_append_iff v).mp hv.2
  obtain ⟨haR, hbR⟩ := (noCopyAll_append_iff R).mp hR.2
  refine ⟨nestedLReduct_satCl_of_components u v R hau hav haR hbu hbv hbR
    hu.1 hv.1 hR.1, ?_⟩
  rw [nestedLReduct, noCopyAll_cut_iff]
  exact ⟨(noCopyAll_merge_iff _ R).mpr
      ⟨(noCopyAll_congr_iff u (fun _ => Iff.rfl)
        (fun z => mem_cons_swap b a Δ₁ z)).mpr hu.2, hR.2⟩,
    (noCopyAll_merge_iff v R).mpr ⟨hv.2, hR.2⟩⟩

/-- **The pair is closed under the right-nested shape.** -/
theorem nestedRReduct_satClS {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁))
    (hu : SatClS (sub a ++ sub b) u) (hv : SatClS (sub a ++ sub b) v)
    (hL : SatClS (sub a ++ sub b) L) :
    SatClS (sub a ++ sub b) (nestedRReduct u v L) := by
  obtain ⟨hau, hbu⟩ := (noCopyAll_append_iff u).mp hu.2
  obtain ⟨hav, hbv⟩ := (noCopyAll_append_iff v).mp hv.2
  obtain ⟨haL, hbL⟩ := (noCopyAll_append_iff L).mp hL.2
  refine ⟨nestedRReduct_satCl_of_components u v L hau hav haL hbu hbv hbL
    hu.1 hv.1 hL.1, ?_⟩
  rw [nestedRReduct, noCopyAll_cut_iff]
  refine ⟨?_, ?_⟩
  · exact (noCopyAll_congr_iff (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b) (x := z))).mpr
      ((noCopyAll_merge_iff L u).mpr ⟨hL.2, hu.2⟩)
  · exact (noCopyAll_congr_iff
      (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)))
      (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b) (x := z))
      (fun _ => Iff.rfl)).mpr ((noCopyAll_merge_iff L _).mpr
      ⟨hL.2, (noCopyAll_congr_iff v (fun z => mem_cons_swap b a Γ₂ z)
        (fun _ => Iff.rfl)).mpr hv.2⟩)

/-- `SatCl` alone does not imply the pair: the §3 configuration is a kernel
witness (the sibling copies `atom 0`, so the pair at `sub (atom 0)` fails even
though the parent derivation is saturated). -/
theorem satCl_not_satClS :
    ∃ (Γ Δ : List Formula) (t : SDer true Γ Δ),
      SatCl t ∧ ¬ SatClS (sub (Formula.atom 0)) t := by
  refine ⟨_, _, SDer.sCut rfl (SDer.sCut rfl nestedU nestedV) nestedR,
    nested_parent_satCl, ?_⟩
  intro h
  have hcut := (noCopyAll_cut_iff rfl (SDer.sCut rfl nestedU nestedV) nestedR).mp h.2
  exact nestedR_not_noCopyAll_zero hcut.2

/-- The corrected preservation step: every derivation carrying the pair
`SatClS S` and of cut rank at most `k + 1` has a reduct of cut rank at most `k`
that still carries the pair.  The nested shapes are closed for it at the
merge level (`nestedLReduct_satClS`, `nestedRReduct_satClS`). -/
def SatClSStep (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
    SatClS S t → scrk t ≤ k + 1 →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The transfer**: the corrected step implies the original `SatClStep` by
taking the component list empty (`NoCopyAll []` is vacuous).  Hence the
invariant's step composes with the existing chain. -/
theorem satClStep_of_satClSStep (H : ∀ k, SatClSStep k) : ∀ k, SatClStep k := by
  intro k Γ Δ t hcl hcrk
  have h0 : SatClS ([] : List Formula) t := ⟨hcl, fun a ha => by simp at ha⟩
  obtain ⟨t', ht', htS⟩ := H k [] t h0 hcrk
  exact ⟨t', ht', htS.1⟩

/-- The endgame for the pair: from the corrected step for all ranks, every
`SatClS S` derivation has a cut-free `GbMDL` derivation. -/
theorem gderiv_of_satClSStep (H : ∀ k, SatClSStep k) {S : List Formula}
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatClS S t) : GDeriv Γ Δ :=
  gderiv_of_satClStep (satClStep_of_satClSStep H) t h.1

/-- **The endgame `gderiv_cut_elimination_of_satClStep` extends over the
nested cuts** once the corrected step is available: the nested shapes are the
only ones `SatClStep` leaves open, and `SatClSStep` carries the component they
consume. -/
theorem gderiv_cut_elimination_of_satClSStep (H : ∀ k, SatClSStep k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  gderiv_cut_elimination_of_satClStep (satClStep_of_satClSStep H) t h

/-! ## 5. The conclusion-context component is not implied either -/

/-- A cut-free sibling premise that carries `NoCopyAll (sub b)` but whose
conclusion context contains `b`: `→R` with an empty tail and the formula
`atom 0` in the conclusion context. -/
def ctxR : SDer true
    (Formula.imp (Formula.atom 1) (Formula.atom 1) :: [])
    [Formula.imp (Formula.atom 1) (Formula.atom 1), Formula.atom 0] :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
    (Γ := [Formula.imp (Formula.atom 1) (Formula.atom 1)])
    (Δ := [Formula.imp (Formula.atom 1) (Formula.atom 1), Formula.atom 0])
    (Δ₁ := []) (by simp) (by simp)
    (SDer.ax (p := 1) (by simp) (by simp))

theorem ctxR_satCl : SatCl ctxR := by
  unfold ctxR
  simp only [SatCl]

theorem ctxR_noCopyAll_zero : NoCopyAll (sub (Formula.atom 0)) ctxR := by
  intro c hc
  have hc' : c = Formula.atom 0 := by
    simpa only [sub, List.mem_singleton] using hc
  rcases hc' with rfl
  unfold ctxR
  simp only [NoCopy]
  exact ⟨List.not_mem_nil, trivial⟩

theorem ctxR_not_seqAvoid :
    ¬ SeqAvoid (sub (Formula.atom 0))
      (Formula.imp (Formula.atom 1) (Formula.atom 1) :: [])
      [Formula.imp (Formula.atom 1) (Formula.atom 1), Formula.atom 0] := by
  intro h
  have hmem : Formula.atom 0 ∈
      [Formula.imp (Formula.atom 1) (Formula.atom 1), Formula.atom 0] := by simp
  exact (h (Formula.atom 0) (self_mem_sub _)).2 hmem

/-- **The conclusion-context component is not implied**, not even with the
premise-side component in hand: a saturated sibling premise can carry
`NoCopyAll (sub b)` and still have a subformula of `b` in its conclusion context.
Any invariant using `SeqAvoid` must carry it as an explicit component. -/
theorem seqAvoid_component_false :
    ∃ (b a' : Formula) (Γ₂ Δ₂ : List Formula) (R : SDer true (a' :: Γ₂) Δ₂),
      SatCl R ∧ NoCopyAll (sub b) R ∧ ¬ SeqAvoid (sub b) (a' :: Γ₂) Δ₂ :=
  ⟨Formula.atom 0, Formula.imp (Formula.atom 1) (Formula.atom 1),
    [], [Formula.imp (Formula.atom 1) (Formula.atom 1), Formula.atom 0], ctxR,
    ctxR_satCl, ctxR_noCopyAll_zero, ctxR_not_seqAvoid⟩

/-! ## 6. The uniform endform, the `c = b` obstruction, and the combined input
endform

### The conclusion side is not uniform

`NoCopyAll` is premise-side by construction: every rule clause in §1 mentions
only the rule's explicit *premise* tail and the premises' `NoCopy`.  A
conclusion-side condition is a genuinely different component, and it cannot be
imposed uniformly over the closure of a cut formula: the cut rule places the cut
formula at the head of both premise conclusions, so `SeqAvoid S Γ (a :: Δ)` is
impossible whenever `a ∈ S`.  The two lemmas below are the general form; the
cons corollaries are the shape used in the nested-cut discussion. -/

theorem not_seqAvoid_of_mem_right {S : List Formula} {x : Formula}
    {Γ Δ : List Formula} (hx : x ∈ S) (h : x ∈ Δ) : ¬ SeqAvoid S Γ Δ :=
  fun hs => (hs x hx).2 h

theorem not_seqAvoid_of_mem_left {S : List Formula} {x : Formula}
    {Γ Δ : List Formula} (hx : x ∈ S) (h : x ∈ Γ) : ¬ SeqAvoid S Γ Δ :=
  fun hs => (hs x hx).1 h

theorem not_seqAvoid_cons_right {S : List Formula} {a : Formula}
    {Γ Δ : List Formula} (ha : a ∈ S) : ¬ SeqAvoid S Γ (a :: Δ) :=
  not_seqAvoid_of_mem_right ha List.mem_cons_self

theorem not_seqAvoid_cons_left {S : List Formula} {a : Formula}
    {Γ Δ : List Formula} (ha : a ∈ S) : ¬ SeqAvoid S (a :: Γ) Δ :=
  not_seqAvoid_of_mem_left ha List.mem_cons_self

/-- **The `c = b` obstruction, kernel form.**  The inner cut on `b` puts `b` at
the head of the left premise's right context (`Γ₁ ⊢ a :: b :: Δ₁`).  With
`b ∈ S` the conclusion-side condition `SeqAvoid S Γ₁ (a :: b :: Δ₁)` is
therefore impossible, exactly where the nested `permuteR_sImpR` shape would need
it to carry the premise-side component through the re-fired `→R`. -/
theorem nested_ctx_obstruction {S : List Formula} {a b : Formula}
    {Γ₁ Δ₁ : List Formula} (hb : b ∈ S) :
    ¬ SeqAvoid S Γ₁ (a :: b :: Δ₁) :=
  not_seqAvoid_of_mem_right hb (List.mem_cons_of_mem a List.mem_cons_self)

/-- A re-fired rule whose explicit tail contains `a` cannot satisfy `NoCopy a`. -/
theorem not_noCopy_sImpR {c : Bool} {Γ Δ Δ₁ : List Formula} {x y a : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {P : SDer c (x :: Γ) (y :: Δ₁)} (h : a ∈ Δ₁) :
    ¬ NoCopy a (SDer.sImpR hm hsub P) := by
  intro hn
  simp only [NoCopy] at hn
  exact hn.1 h

/-- **The `permuteR_sImpR` leak.**  This is `GbMDLCutElim.permuteR_sImpR` in the
nested call where the left premise is `u' : Γ₁ ⊢ a :: b :: Δ₁`: the re-fired `→R`
has tail `(b :: Δ₁) ++ S` and conclusion right context `(b :: Δ₁) ++ Δ₂`.
Whatever the inner reduct `U` is, that node violates `NoCopy b`, so the
construction cannot deliver the premise-side component at the inner cut formula
`b`.  Together with `nested_ctx_obstruction` this is the exact dilemma of the
`c = b` position: the conclusion-side hypothesis needed to avoid the leak is
false, and without it the leak is unavoidable. -/
theorem permuteR_sImpR_nested_leak {Γ₁ Δ₁ Γ₂ Δ₂ S : List Formula} {x y b : Formula}
    (hm : Formula.imp x y ∈ Δ₂) (hsubS : ∀ z ∈ S, z ∈ Δ₂)
    (U : SDer true (x :: (Γ₁ ++ Γ₂)) (y :: (b :: Δ₁) ++ S)) :
    ¬ NoCopy b
      (SDer.sImpR (x := x) (y := y) (Γ := Γ₁ ++ Γ₂)
        (Δ := (b :: Δ₁) ++ Δ₂) (Δ₁ := (b :: Δ₁) ++ S)
        (List.mem_append_right _ hm)
        (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ hz
          · exact List.mem_append_right _ (hsubS z hz)) U) :=
  not_noCopy_sImpR (List.mem_append_left _ List.mem_cons_self)

/-! ### The uniform endform at a fixed component list -/

/-- The corrected step at a fixed premise-side component list. -/
def SatClSStepAt (S : List Formula) (k : Nat) : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ),
    SatClS S t → scrk t ≤ k + 1 →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- The uniform step is the conjunction of its instances at fixed component
lists. -/
theorem satClSStep_iff_at (k : Nat) :
    SatClSStep k ↔ ∀ S, SatClSStepAt S k :=
  Iff.rfl

/-- At the empty component list the corrected step is exactly the original
`SatClStep`: this is the precise sense in which the corrected step is the
uniform premise-side strengthening of the existing chain. -/
theorem satClSStepAt_nil_iff (k : Nat) : SatClSStepAt [] k ↔ SatClStep k := by
  constructor
  · intro H Γ Δ t hcl hcrk
    obtain ⟨t', ht', hSat, hNC⟩ := H t ⟨hcl, fun a ha => by simp at ha⟩ hcrk
    exact ⟨t', ht', hSat⟩
  · intro H Γ Δ t hS hcrk
    obtain ⟨t', ht', hSat⟩ := H t hS.1 hcrk
    exact ⟨t', ht', hSat, fun a ha => by simp at ha⟩

/-- If the component is a consequence of saturation for every derivation at
hand, the corrected step follows from the original.  `satCl_not_satClS` shows
this cannot be supplied for `S = sub b` in general, hence the strengthening is
real. -/
theorem satClSStepAt_of_satClStep {S : List Formula} (H : ∀ k, SatClStep k)
    (hcomp : ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), SatCl t → NoCopyAll S t) :
    ∀ k, SatClSStepAt S k := by
  intro k Γ Δ t hS hcrk
  obtain ⟨t', ht', hSat⟩ := H k t hS.1 hcrk
  exact ⟨t', ht', hSat, hcomp t' hSat⟩

/-! ### Composition with `GbMDLInput`: the combined input-side endform

`GbMDLInput` proves the exact decomposition
`InputTransfer ↔ (∀ k, SatClStep k) ∧ InputSatCl`.  Composing it with
`satClStep_of_satClSStep` gives the strongest combined endform this module can
state: the corrected (premise-side) step together with the input closure yields
cut elimination for every cumulative `Der true` derivation.  The exact gap to
unconditional syntactic cut elimination is the component-carrying strengthening
of `SatClStep` to `SatClSStep` (this module's remaining open theorem) on top of
the sibling module's two factors. -/

/-- The sibling decomposition, restated at this module's interface. -/
theorem input_endform_exact :
    InputTransfer ↔ (∀ k, SatClStep k) ∧ InputSatCl :=
  inputTransfer_iff_satClStep_and_inputSatCl

/-- Single-cut admissibility yields exactly the sibling module's two factors:
the original step and the input closure — not the component-carrying step. -/
theorem satClStep_and_inputSatCl_of_singleCut (SC : SingleCut) :
    (∀ k, SatClStep k) ∧ InputSatCl :=
  ⟨satClStep_of_singleCut SC, inputSatCl_of_singleCut SC⟩

/-- The combined hypothesis implies single-cut admissibility. -/
theorem singleCut_of_satClSStep_and_inputSatCl
    (HS : ∀ k, SatClSStep k) (HI : InputSatCl) : SingleCut :=
  singleCut_iff_satClStep_and_inputSatCl.mpr
    ⟨satClStep_of_satClSStep HS, HI⟩

/-- **The exact gap, conditional form.**  If the premise-side component were a
consequence of saturation for every derivation, the component-carrying step and
the input closure would be exactly single-cut admissibility.  The proviso is
refuted in general (`satCl_not_satClS`), and the `c = b` obstruction locates the
failure of the standard reduction at `permuteR_sImpR`. -/
theorem singleCut_iff_satClSStep_and_inputSatCl_of_component
    (hcomp : ∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
      SatCl t → NoCopyAll S t) :
    SingleCut ↔ (∀ k, SatClSStep k) ∧ InputSatCl := by
  constructor
  · intro SC
    obtain ⟨hS, hI⟩ := satClStep_and_inputSatCl_of_singleCut SC
    refine ⟨?_, hI⟩
    intro k
    exact (satClSStep_iff_at k).mpr
      (fun S => satClSStepAt_of_satClStep hS (fun {Γ Δ} t ht => hcomp S t ht) k)
  · rintro ⟨HS, HI⟩
    exact singleCut_of_satClSStep_and_inputSatCl HS HI

/-- The combined hypothesis implies the input transfer (cut elimination for
every cumulative `Der true` derivation). -/
theorem inputTransfer_of_satClSStep_and_inputSatCl
    (HS : ∀ k, SatClSStep k) (HI : InputSatCl) : InputTransfer :=
  inputTransfer_iff_satClStep_and_inputSatCl.mpr
    ⟨satClStep_of_satClSStep HS, HI⟩

/-- The same composition with the sibling module's literal `Der`-shaped input
closure. -/
theorem inputTransfer_of_satClSStep_and_inputSatClDer
    (HS : ∀ k, SatClSStep k) (HI : InputSatClDer) : InputTransfer :=
  inputTransfer_iff_satClStep_and_inputSatClDer.mpr
    ⟨satClStep_of_satClSStep HS, HI⟩

/-- **The combined endform, `Der`-shaped.**  `SatClSStep` for all ranks plus the
sibling module's `Der`-shaped input closure gives cut-free derivability for every
`Der true` sequent. -/
theorem gderiv_of_satClSStep_and_inputSatCl
    (HS : ∀ k, SatClSStep k) (HI : InputSatCl)
    {Γ Δ : List Formula} (t : Der true Γ Δ) : GDeriv Γ Δ :=
  inputTransfer_of_satClSStep_and_inputSatCl HS HI t

/-- **The combined endform with the literal `Der`-shaped input closure.** -/
theorem gderiv_of_satClSStep_and_inputSatClDer
    (HS : ∀ k, SatClSStep k) (HI : InputSatClDer)
    {Γ Δ : List Formula} (t : Der true Γ Δ) : GDeriv Γ Δ :=
  inputTransfer_of_satClSStep_and_inputSatClDer HS HI t


end Scripture.Vedic.GbMDLNestedCut
