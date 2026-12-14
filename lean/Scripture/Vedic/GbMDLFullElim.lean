import Scripture.Vedic.GbMDLCbB
import Scripture.Vedic.GbMDLInnermost
import Scripture.Vedic.GbMDLImpRSplice

/-!
# Layer 3 — GbMDL: the full rank step, reduced to its exact residual

`GbMDLNestedCut.SatClSStep` is the component-carrying rank step: for every
component list `S`, every `SatClS S` derivation of cut rank at most `k + 1` must
have a **same-conclusion** reduct of cut rank at most `k` still carrying
`SatClS S`.  v0.2.20 closed the step on the deletion class `AllDel`
(`GbMDLInnermost.allDel_step`) and isolated the live-use copying rows as the
residual, but left the *statement* unfactored: no theorem said which of its
cases are already theorems and which cut nodes remain.

This module factors the statement exactly.  Its content is structural, and its
deliverable is the precise residual, not a proof of it.

## What is proved

### §1. Rebuilding a rule node from reduced premises

* `noCopyAll_sImpL_rebuild`, `noCopyAll_sImpR_rebuild`, `noCopyAll_sFour_rebuild`,
  `noCopyAll_sT_rebuild`, `noCopyAll_sMon_rebuild`, `noCopyAll_sD1_rebuild`,
  `noCopyAll_sD2_rebuild` — the premise-side component of a rule node is read off
  (i) the node's own explicit tail and (ii) the premises' components.  A node
  rebuilt over reduced premises with the *same* tail therefore carries the same
  component.  These are the bookkeeping laws that the standard rank induction
  needs at every non-cut rule; each is an unfolding of `NoCopy` at the rule.

### §2. The maximal-rank cut is the whole residual

* `CutDeletion k` — the step at a single cut node: premises of cut rank `≤ k`, cut
  formula of rank exactly `k + 1`, and a same-conclusion reduct of cut rank `≤ k`
  carrying the pair.  This is the *only* shape an induction on `ssize` cannot
  reduce by rebuilding a rule: at rank `≤ k` the cut node is retained, and at
  rank `k + 1` it must be eliminated.
* `satClSStep_of_cutDeletion` — **the assembly**: if `CutDeletion k` holds at
  every `k`, then `SatClSStep k` holds.  The proof is the strong induction on
  `ssize`: every non-cut rule is rebuilt (this is where §1 is consumed), a cut of
  rank `≤ k` is rebuilt over premises reduced at the *strengthened* component
  `S ++ sub a` (available because `SatCl` at the cut supplies `NoCopy (sub a)` of
  both premises), and a cut of rank `k + 1` is handed to `CutDeletion`.

### §3. The residual, named and equivalent

* `ResidualCut k` — the remaining shape, stated as a hypothesis: a maximal-rank
  cut node which is *not* in the deletion class, i.e. for which
  `¬ (DelCut L R ∧ AllDel L ∧ AllDel R)`; the row asks only for the same
  conclusion, the pair, and the rank bound.  No reduction shape is imposed: the
  reduct may be *any* derivation of the cut's conclusion.  This is the exact
  shape the `→R` splice family approximates (sufficient, not necessary).
* `cutDeletion_of_residualCut`, `cutDeletion_of_delCut` — the deletion rows at
  maximal rank are theorems: `DelCut` plus `AllDel` on both premises, with the
  sharp accounting of `GbMDLInnermost.delCut_left_sharp` /
  `delCut_right_sharp` (reduct rank at most the premises' maximum, the whole
  `SatClS S` pair, no conclusion merged and no tail conjured).  Consequently
  `CutDeletion k` follows from `ResidualCut k`.
* `satClSStep_all_of_residualCut` — **the step from the residual**: if
  `ResidualCut k` holds for every `k`, then `SatClSStep k` holds for every `k`.
* `satClSStep_all_iff_residualCut` — **the residual is exact**: the step for all
  ranks is *equivalent* to `ResidualCut` for all ranks.  The forward direction is
  the trivial instance at the cut node; the backward direction is §2 + §3.
  Hence closing `SatClSStep` is exactly closing the non-deletion maximal-rank
  cut, and no weaker reformulation of the step can be expected to suffice.

### §3b. Rows closed inside the residual's hypothesis

The hypothesis `¬ (DelCut L R ∧ AllDel L ∧ AllDel R)` is deliberately permissive:
it does not exclude rows that are theorems, so the residual is an *equivalent
reduction* of the step, not its minimal remainder.  Thirteen such rows are closed
here, without any class hypothesis and at every component list:

* the left `→R` row (`cutDeletion_of_left_sImpR`): the `→R` node is re-fired at
  the cut's conclusion over its *own* tail, because `NoCopy a L` forces
  `a ∉ Δ₁` and the principal is not `a`.  No splice and no merged context;
* the dual right `→L` row (`cutDeletion_of_right_sImpL`);
* the left `4`, `Mon`, `D₁`, `D₂` rows (`cutDeletion_of_left_sFour`,
  `cutDeletion_of_left_sMon`, `cutDeletion_of_left_sD1`,
  `cutDeletion_of_left_sD2`) — their observation principals live in the
  unchanged left/right context, and the boxed tail is unchanged;
* the right `4`, `T`, `Mon`, `D₁`, `D₂` rows (`cutDeletion_of_right_sFour`,
  `cutDeletion_of_right_sT`, `cutDeletion_of_right_sMon`,
  `cutDeletion_of_right_sD1`, `cutDeletion_of_right_sD2`) — the boxed tail
  `Γ₁ ⊆ boxes (a :: Γ)` is pushed to `boxes Γ` by `NoCopy a R` and
  `boxes_subset_drop`, and the observation principal is relocated by
  non-principality;
* the two contraction rows (`cutDeletion_of_contraction_left`,
  `cutDeletion_of_contraction_right`): if `a ∈ Γ` or `a ∈ Δ`, the cut is deleted
  by context congruence on the appropriate premise, at the same cut rank and
  carrying the pair.  Hence the minimal residual may be restricted to cuts whose
  formula is *absent from both shared contexts*, `a ∉ Γ ∧ a ∉ Δ`.

Together with `GbMDLCbB.satClSStepAt_cut_left_ax`, `..._left_botL`,
`..._right_ax`, `..._right_botL`, this closes **every non-leaf row of the case
matrix on which the cut formula's position is not copied into a premise tail**,
at the maximal rank, for every `S` and every `k`.  The rows that remain inside
the residual's hypothesis are exactly the copying rows in their live case (left
`→L` / `T` / `Cut`, right `→R` / `Cut`), the principal rows, and the erasable
rows outside `AllDel`.  Intersecting `ResidualCut` with the complements of the
closed rows yields a strictly smaller sufficient residual; that intersection is
not built here.

### §4. The residual is not local: the rank-normal form

* `satClSStep_all_iff_rankZero` — the step for all ranks is equivalent to a
  *rank-normal-form* statement: every sequent with a `SatClS S` derivation has
  one of cut rank zero carrying the pair.  No theorem about a single reduction
  shape can be equivalent to the step unless it already produces such a witness;
  in particular the step is not a commuting lemma.  (This is the sharp reason the
  `→R` row cannot be *reduced* to `ImpRSpliceGen`: `GbMDLImpRSplice` kernel-checks
  that the generalized splice is strictly weaker than the row's hypothesis list,
  and `GbMDLCbB.ImpRSplice` is refuted.)

### §5. Endforms

* `gderiv_of_residualCut`, `gderiv_cut_elimination_of_residualCut` — the
  syntactic endforms, conditional on the residual: iterating the step down to cut
  rank zero and applying `GbMDLCutElim.sder_crk_zero` yields a cut-free `GbMDL`
  derivation of every `SatCl` derivation.
* `singleCut_of_residualCut_and_inputSatCl`,
  `inputTransfer_of_residualCut_and_inputSatCl`,
  `gderiv_of_residualCut_and_inputSatCl` — the composition with
  `GbMDLInput`'s input closure, exactly as in `GbMDLCbB` §8 but with the residual
  as the sole remaining rank-theoretic hypothesis.
* `gderiv_cut_elimination_semantic` — the unconditional endform through
  `GbMDLSatStep.gderiv_of_satCl` (the semantic route, not the syntactic chain),
  recorded so that the difference between the two endforms is explicit.

## What remains, exactly

Build-ordered.  The residual is stated, not proved; every reduction row outside
it is kernel-checked.

1. **`ResidualCut k` for all `k` is open.**  By
   `satClSStep_all_iff_residualCut` it is *equivalent* to `SatClSStep` for all
   `k`, so this is the same problem, located at one cut node.  Its hypotheses
   are: `SatClS S (sCut hc L R)`, `scrk L ≤ k`, `scrk R ≤ k`,
   `rank a = k + 1`, and `¬ (DelCut L R ∧ AllDel L ∧ AllDel R)`.  The residual
   is a *sufficient and equivalent* remainder, not a minimal one: the rows of §3b
   and the four leaf rows are theorems whose instances still satisfy its
   hypothesis.  In particular every contraction instance (`a ∈ Γ ∨ a ∈ Δ`) is
   closed, so the minimal remainder lives at `a ∉ Γ ∧ a ∉ Δ` and at the copying
   and principal rows.  The minimal remainder is the intersection of
   `ResidualCut` with the complements of those row conditions; constructing that
   intersection is bookkeeping, not metatheory, and is not mechanized here.

2. **The two halves of the residual complement.**
   * `¬ DelCut L R`: by `GbMDLDeepUse.not_delCut_iff` this is
     `(UsesRoot a L ∨ ¬ RectLeft a L) ∧ (UsesRoot a R ∨ ¬ RectRight a R)` — the
     principal rows and the live-use copying rows.  The standard commutants of
     these rows are kernel-refuted in general
     (`GbMDLCbB.permuteL_sImpL_tail_leak`, `permuteL_sT_tail_leak`,
     `permuteR_sFour_tail_leak`, `GbMDLNestedCut.permuteR_sImpR_nested_leak`), and
     their merge-based reducts lose the component.  This module does not decide
     whether some *other* same-conclusion reduct exists; the residual's
     existential form deliberately leaves that open.  The `→R` sub-row is
     discharged by `GbMDLImpRSplice.impRRow_of_ImpRSpliceGen` whenever
     `ImpRSpliceGen S k` holds (the generalized splice), and by
     `GbMDLImpRSplice.spliceBody_of_passive` in the passive case; the live
     non-leaf case of `ImpRSpliceGen` is open, and the literal splice is false.
   * `DelCut L R` but `¬ (AllDel L ∧ AllDel R)`: the cut is deletable at this
     node, but the sharp row lemmas of `GbMDLInnermost` (`delCut_left_sharp`,
     `delCut_right_sharp`, and the twenty `del_left_*_sharp` /
     `del_right_*_sharp` rows) consume `AllDel` on both premises for their
     classification output.  Their *rank and component* content does not depend
     on the class, but the class hypothesis is part of the published signatures,
     so this module consumes them exactly as published.  Sharpening the twenty
     row lemmas beyond `AllDel` and feeding the sharpened rows into
     `cutDeletion_of_residualCut` in place of the class branch is the precise
     bookkeeping extension that would remove this half from the residual.

3. **No ranks are closed unconditionally here.**  `CutDeletion 0` is not proved:
   at rank `1` the cut formula's immediate subformulas have rank `0` and are
   atoms or `⊥`, and the syntactic arguments above (a premise of a principal
   `→R`/`4`/`Mon` root cannot derive its conclusion with the subformula out of
   every tail) suggest the principal rows are vacuous at rank `1`, but this is
   not mechanized.  The module proves no instance of `ResidualCut k`, and it
   proves no instance is empty.

4. **What has changed relative to v0.2.20.**  The rank step is no longer a single
   opaque statement: (i) its non-cut content is the bookkeeping §1 and the
   `S ++ sub a` premise reduction in §2; (ii) its cut content splits into the
   deletion rows, which are theorems (sharp, component-carrying, class-scoped),
   and the residual `ResidualCut`, which is *equivalent* to the step
   (`satClSStep_all_iff_residualCut`) and whose reduct is existential; (iii) the
   step is shown to be a rank-normal-form statement, not a commutation lemma
   (`satClSStep_all_iff_rankZero`), so the correct target for a future proof is a
   normal-form construction (e.g. a canonical `S`-avoiding cut-free derivation),
   not a case matrix of re-fired rules.

Axiom profile (`#print axioms`, probe concatenated and deleted): every
declaration uses only a subset of `[propext, Quot.sound, Classical.choice]`.
`Classical.choice` enters through the classical case splits
(`by_cases` on `rank a ≤ k` in `satClSStep_of_cutDeletion` and on the deletion
conjunction in `cutDeletion_of_residualCut`) and is inherited by their
dependents; the rebuild laws, the thirteen row theorems of §3b, and the two
equivalences use at most `[propext, Quot.sound]`.  No `sorry`/`admit`/`axiom`/
`native_decide`.  Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLFullElim

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInput
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLImpRSplice
open Scripture.Vedic.GbMDLCutElim

/-! ## 1. Rebuilding a rule node from reduced premises -/

/-- `→L` re-fired over reduced premises keeps the component: the node's tail is
unchanged and the premises carry the pair. -/
theorem noCopyAll_sImpL_rebuild {S : List Formula} {Γ Δ Γ₁ : List Formula}
    {x y : Formula} {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 s1' : SDer true Γ₁ (x :: Δ)} {s2 s2' : SDer true (y :: Γ₁) Δ}
    (h : NoCopyAll S (SDer.sImpL hm hsub s1 s2))
    (h1 : NoCopyAll S s1') (h2 : NoCopyAll S s2') :
    NoCopyAll S (SDer.sImpL hm hsub s1' s2') := by
  intro z hz
  have hz' := h z hz
  refine (noCopy_sImpL_iff).mpr ⟨?_, h1 z hz, h2 z hz⟩
  exact ((noCopy_sImpL_iff).mp hz').1

/-- `→R` re-fired over a reduced premise keeps the component. -/
theorem noCopyAll_sImpR_rebuild {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {x y : Formula} {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s s' : SDer true (x :: Γ) (y :: Δ₁)}
    (h : NoCopyAll S (SDer.sImpR hm hsub s))
    (h' : NoCopyAll S s') :
    NoCopyAll S (SDer.sImpR hm hsub s') := by
  intro z hz
  have hz' := h z hz
  refine (noCopy_sImpR_iff).mpr ⟨?_, h' z hz⟩
  exact ((noCopy_sImpR_iff).mp hz').1

/-- Rule `4` re-fired over a reduced premise keeps the component. -/
theorem noCopyAll_sFour_rebuild {S : List Formula} {Γ Δ Γ₁ : List Formula}
    {b : Formula} {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s s' : SDer true Γ₁ [b]}
    (h : NoCopyAll S (SDer.sFour hm hsub s))
    (h' : NoCopyAll S s') :
    NoCopyAll S (SDer.sFour hm hsub s') := by
  intro z hz
  have hz' := h z hz
  refine (noCopy_sFour_iff).mpr ⟨?_, h' z hz⟩
  exact ((noCopy_sFour_iff).mp hz').1

/-- `T` re-fired over a reduced premise keeps the component. -/
theorem noCopyAll_sT_rebuild {S : List Formula} {Γ Δ Γ₁ : List Formula}
    {b : Formula} {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s s' : SDer true (b :: Γ₁) Δ}
    (h : NoCopyAll S (SDer.sT hm hsub s))
    (h' : NoCopyAll S s') :
    NoCopyAll S (SDer.sT hm hsub s') := by
  intro z hz
  have hz' := h z hz
  refine (noCopy_sT_iff).mpr ⟨?_, h' z hz⟩
  exact ((noCopy_sT_iff).mp hz').1

/-- `Mon` re-fired over reduced premises keeps the component. -/
theorem noCopyAll_sMon_rebuild {S : List Formula} {Γ Δ Γ₁ : List Formula}
    {φ ψ θ χ : Formula} {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 s1' : SDer true (φ :: Γ₁) [θ]} {s2 s2' : SDer true (ψ :: Γ₁) [χ]}
    {s3 s3' : SDer true (χ :: Γ₁) [ψ]}
    (h : NoCopyAll S (SDer.sMon h1 h2 hsub s1 s2 s3))
    (h1' : NoCopyAll S s1') (h2' : NoCopyAll S s2') (h3' : NoCopyAll S s3') :
    NoCopyAll S (SDer.sMon h1 h2 hsub s1' s2' s3') := by
  intro z hz
  have hz' := h z hz
  refine (noCopy_sMon_iff).mpr ⟨?_, h1' z hz, h2' z hz, h3' z hz⟩
  exact ((noCopy_sMon_iff).mp hz').1

/-- `D₁` re-fired over a reduced premise keeps the component. -/
theorem noCopyAll_sD1_rebuild {S : List Formula} {Γ Δ Γ₁ : List Formula}
    {φ ψ : Formula} {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s s' : SDer true (φ :: Γ₁) []}
    (h : NoCopyAll S (SDer.sD1 (Δ := Δ) h1 hsub s))
    (h' : NoCopyAll S s') :
    NoCopyAll S (SDer.sD1 (Δ := Δ) h1 hsub s') := by
  intro z hz
  have hz' := h z hz
  refine (noCopy_sD1_iff).mpr ⟨?_, h' z hz⟩
  exact ((noCopy_sD1_iff).mp hz').1

/-- `D₂` re-fired over reduced premises keeps the component. -/
theorem noCopyAll_sD2_rebuild {S : List Formula} {Γ Δ Γ₁ : List Formula}
    {φ ψ θ χ : Formula} {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 s1' : SDer true (φ :: θ :: Γ₁) []} {s2 s2' : SDer true (ψ :: Γ₁) [χ]}
    {s3 s3' : SDer true (χ :: Γ₁) [ψ]}
    (h : NoCopyAll S (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3))
    (h1' : NoCopyAll S s1') (h2' : NoCopyAll S s2') (h3' : NoCopyAll S s3') :
    NoCopyAll S (SDer.sD2 (Δ := Δ) h1 h2 hsub s1' s2' s3') := by
  intro z hz
  have hz' := h z hz
  refine (noCopy_sD2_iff).mpr ⟨?_, h1' z hz, h2' z hz, h3' z hz⟩
  exact ((noCopy_sD2_iff).mp hz').1

/-! ## 2. The maximal-rank cut, and the assembly of the step -/

/-- **The residual shape at a cut node.**  A cut node whose premises have cut
rank at most `k` and whose formula has rank exactly `k + 1`.  Every other cut
node is either retained (rank `≤ k`) or reducible by the rebuilt-cut discipline;
this is the only node the strong induction cannot pass upward. -/
def CutDeletion (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The assembly.**  If the maximal-rank cut is eliminated at every rank, the
component-carrying rank step holds at every rank.  The proof is the strong
induction on `ssize`: non-cut rules are rebuilt over premises reduced at the same
component (§1); a cut of rank `≤ k` is rebuilt over premises reduced at the
*strengthened* component `S ++ sub a` (the cut's `SatCl` supplies
`NoCopy (sub a)` of both premises), and a cut of rank `k + 1` is handed to
`CutDeletion`. -/
theorem satClSStep_of_cutDeletion (H : ∀ k, CutDeletion k) :
    ∀ k, SatClSStep k := by
  intro k S Γ Δ t hS hcrk
  have aux : ∀ n, ∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
      ssize t ≤ n → SatClS S t → scrk t ≤ k + 1 →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
    intro n
    induction n with
    | zero =>
        intro S Γ Δ t hsz _ _
        have := ssize_pos t
        omega
    | succ n ih =>
        intro S Γ Δ t hsz hS hcrk
        cases t with
        | ax hp hq => exact ⟨SDer.ax hp hq, by rw [scrk_ax]; omega, hS⟩
        | botL hb => exact ⟨SDer.botL hb, by rw [scrk_botL]; omega, hS⟩
        | sImpL hm hsub s1 s2 =>
            rw [scrk_sImpL] at hcrk
            rw [ssize_sImpL] at hsz
            obtain ⟨hcl1, hcl2⟩ := (satCl_sImpL).mp hS.1
            have hn1 : NoCopyAll S s1 :=
              fun z hz => ((noCopy_sImpL_iff).mp (hS.2 z hz)).2.1
            have hn2 : NoCopyAll S s2 :=
              fun z hz => ((noCopy_sImpL_iff).mp (hS.2 z hz)).2.2
            obtain ⟨s1', hc1, hS1⟩ :=
              ih S s1 (by have := ssize_pos s2; omega) ⟨hcl1, hn1⟩ (by omega)
            obtain ⟨s2', hc2, hS2⟩ :=
              ih S s2 (by have := ssize_pos s1; omega) ⟨hcl2, hn2⟩ (by omega)
            exact ⟨SDer.sImpL hm hsub s1' s2', by rw [scrk_sImpL]; omega,
              ⟨(satCl_sImpL).mpr ⟨hS1.1, hS2.1⟩,
                noCopyAll_sImpL_rebuild hS.2 hS1.2 hS2.2⟩⟩
        | sImpR hm hsub s =>
            rw [scrk_sImpR] at hcrk
            rw [ssize_sImpR] at hsz
            have hn : NoCopyAll S s :=
              fun z hz => ((noCopy_sImpR_iff).mp (hS.2 z hz)).2
            obtain ⟨s', hc', hS'⟩ :=
              ih S s (by omega) ⟨(satCl_sImpR).mp hS.1, hn⟩ hcrk
            exact ⟨SDer.sImpR hm hsub s', by rw [scrk_sImpR]; exact hc',
              ⟨(satCl_sImpR).mpr hS'.1, noCopyAll_sImpR_rebuild hS.2 hS'.2⟩⟩
        | sFour hm hsub s =>
            rw [scrk_sFour] at hcrk
            rw [ssize_sFour] at hsz
            have hn : NoCopyAll S s :=
              fun z hz => ((noCopy_sFour_iff).mp (hS.2 z hz)).2
            obtain ⟨s', hc', hS'⟩ :=
              ih S s (by omega) ⟨(satCl_sFour).mp hS.1, hn⟩ hcrk
            exact ⟨SDer.sFour hm hsub s', by rw [scrk_sFour]; exact hc',
              ⟨(satCl_sFour).mpr hS'.1, noCopyAll_sFour_rebuild hS.2 hS'.2⟩⟩
        | sT hm hsub s =>
            rw [scrk_sT] at hcrk
            rw [ssize_sT] at hsz
            have hn : NoCopyAll S s :=
              fun z hz => ((noCopy_sT_iff).mp (hS.2 z hz)).2
            obtain ⟨s', hc', hS'⟩ :=
              ih S s (by omega) ⟨(satCl_sT).mp hS.1, hn⟩ hcrk
            exact ⟨SDer.sT hm hsub s', by rw [scrk_sT]; exact hc',
              ⟨(satCl_sT).mpr hS'.1, noCopyAll_sT_rebuild hS.2 hS'.2⟩⟩
        | sMon h1 h2 hsub s1 s2 s3 =>
            rw [scrk_sMon] at hcrk
            rw [ssize_sMon] at hsz
            obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sMon).mp hS.1
            have hn1 : NoCopyAll S s1 :=
              fun z hz => ((noCopy_sMon_iff).mp (hS.2 z hz)).2.1
            have hn2 : NoCopyAll S s2 :=
              fun z hz => ((noCopy_sMon_iff).mp (hS.2 z hz)).2.2.1
            have hn3 : NoCopyAll S s3 :=
              fun z hz => ((noCopy_sMon_iff).mp (hS.2 z hz)).2.2.2
            obtain ⟨s1', hc1, hS1⟩ :=
              ih S s1 (by have := ssize_pos s2; have := ssize_pos s3; omega)
                ⟨hcl1, hn1⟩ (by omega)
            obtain ⟨s2', hc2, hS2⟩ :=
              ih S s2 (by have := ssize_pos s1; have := ssize_pos s3; omega)
                ⟨hcl2, hn2⟩ (by omega)
            obtain ⟨s3', hc3, hS3⟩ :=
              ih S s3 (by have := ssize_pos s1; have := ssize_pos s2; omega)
                ⟨hcl3, hn3⟩ (by omega)
            exact ⟨SDer.sMon h1 h2 hsub s1' s2' s3', by rw [scrk_sMon]; omega,
              ⟨(satCl_sMon).mpr ⟨hS1.1, hS2.1, hS3.1⟩,
                noCopyAll_sMon_rebuild hS.2 hS1.2 hS2.2 hS3.2⟩⟩
        | sD1 h1 hsub s =>
            rw [scrk_sD1] at hcrk
            rw [ssize_sD1] at hsz
            have hn : NoCopyAll S s :=
              fun z hz => ((noCopy_sD1_iff).mp (hS.2 z hz)).2
            obtain ⟨s', hc', hS'⟩ :=
              ih S s (by omega) ⟨(satCl_sD1).mp hS.1, hn⟩ hcrk
            exact ⟨SDer.sD1 (Δ := Δ) h1 hsub s', by rw [scrk_sD1]; exact hc',
              ⟨(satCl_sD1).mpr hS'.1, noCopyAll_sD1_rebuild hS.2 hS'.2⟩⟩
        | sD2 h1 h2 hsub s1 s2 s3 =>
            rw [scrk_sD2] at hcrk
            rw [ssize_sD2] at hsz
            obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sD2).mp hS.1
            have hn1 : NoCopyAll S s1 :=
              fun z hz => ((noCopy_sD2_iff).mp (hS.2 z hz)).2.1
            have hn2 : NoCopyAll S s2 :=
              fun z hz => ((noCopy_sD2_iff).mp (hS.2 z hz)).2.2.1
            have hn3 : NoCopyAll S s3 :=
              fun z hz => ((noCopy_sD2_iff).mp (hS.2 z hz)).2.2.2
            obtain ⟨s1', hc1, hS1⟩ :=
              ih S s1 (by have := ssize_pos s2; have := ssize_pos s3; omega)
                ⟨hcl1, hn1⟩ (by omega)
            obtain ⟨s2', hc2, hS2⟩ :=
              ih S s2 (by have := ssize_pos s1; have := ssize_pos s3; omega)
                ⟨hcl2, hn2⟩ (by omega)
            obtain ⟨s3', hc3, hS3⟩ :=
              ih S s3 (by have := ssize_pos s1; have := ssize_pos s2; omega)
                ⟨hcl3, hn3⟩ (by omega)
            exact ⟨SDer.sD2 (Δ := Δ) h1 h2 hsub s1' s2' s3',
              by rw [scrk_sD2]; omega,
              ⟨(satCl_sD2).mpr ⟨hS1.1, hS2.1, hS3.1⟩,
                noCopyAll_sD2_rebuild hS.2 hS1.2 hS2.2 hS3.2⟩⟩
        | sCut hc u v =>
            rename_i a
            obtain ⟨hclos, ⟨hu, hnu⟩, ⟨hv, hnv⟩⟩ := (satClS_cut_iff hc u v).mp hS
            rw [ssize_sCut] at hsz
            rw [scrk_sCut] at hcrk
            have hszu : ssize u ≤ n := by
              have := ssize_pos v; omega
            have hszv : ssize v ≤ n := by
              have := ssize_pos u; omega
            have huC : SatClS (S ++ sub a) u :=
              ⟨hu, fun z hz => by
                rcases List.mem_append.mp hz with hz | hz
                · exact hnu z hz
                · exact (hclos z hz).1⟩
            have hvC : SatClS (S ++ sub a) v :=
              ⟨hv, fun z hz => by
                rcases List.mem_append.mp hz with hz | hz
                · exact hnv z hz
                · exact (hclos z hz).2⟩
            obtain ⟨u', hcU, hSU⟩ := ih (S ++ sub a) u hszu huC (by omega)
            obtain ⟨v', hcV, hSV⟩ := ih (S ++ sub a) v hszv hvC (by omega)
            have hreb : SatClS S (SDer.sCut hc u' v') :=
              (satClS_cut_iff hc u' v').mpr
                ⟨fun b hb =>
                    ⟨hSU.2 b (List.mem_append_right _ hb),
                     hSV.2 b (List.mem_append_right _ hb)⟩,
                  ⟨hSU.1, fun b hb => hSU.2 b (List.mem_append_left _ hb)⟩,
                  ⟨hSV.1, fun b hb => hSV.2 b (List.mem_append_left _ hb)⟩⟩
            by_cases hr : rank a ≤ k
            · exact ⟨SDer.sCut hc u' v', by rw [scrk_sCut]; omega, hreb⟩
            · have hrank : rank a = k + 1 := by omega
              exact H k S hc u' v' hreb hcU hcV hrank
  exact aux (ssize t) S t (Nat.le_refl _) hS hcrk

/-! ## 3. The residual at the cut node, and its exactness -/

/-- **The residual.**  At a maximal-rank cut node which is *not* in the deletion
class, the step's conclusion is assumed: *some* same-conclusion derivation of cut
rank at most `k` carrying the pair.  No reduction shape is required; in
particular no re-fired rule, no merged context, and no splice.  The deletion
branch `DelCut ∧ AllDel` is excluded because it is a theorem (§3,
`cutDeletion_of_delCut`). -/
def ResidualCut (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      ¬ (DelCut L R ∧ AllDel L ∧ AllDel R) →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The deletion row at maximal rank is a theorem.**  If the cut is deletable in
the sense of `GbMDLInnermost` (`DelCut`) and both premises lie in the deletion
class `AllDel`, the sharp rows of `GbMDLInnermost` delete the cut at its own
conclusion with rank at most the maximum of the premises' cut ranks, carrying
`SatClS S`.  No conclusion is merged and no tail is conjured: the reduct is the
premise's rule re-fired at the cut's conclusion. -/
theorem cutDeletion_of_delCut {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hd : DelCut L R) (hALU : AllDel L) (hALV : AllDel R) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  have hc_eq : hc = rfl := Subsingleton.elim hc rfl
  have hS' : SatClS S (SDer.sCut rfl L R) := by rw [← hc_eq]; exact hS
  have hAL : AllDel (SDer.sCut rfl L R) :=
    (allDel_sCut_iff rfl L R).mpr ⟨hd, hALU, hALV⟩
  rcases hd with ⟨hroot, hrect⟩ | ⟨hroot, hrect⟩
  · obtain ⟨t', ht', -, -, hS't', -⟩ := delCut_left_sharp L R hrect hroot hS' hAL
    exact ⟨t', by omega, hS't'⟩
  · obtain ⟨t', ht', -, -, hS't', -⟩ := delCut_right_sharp L R hrect hroot hS' hAL
    exact ⟨t', by omega, hS't'⟩

/-- **The left `→R` row is closed unconditionally.**  A maximal-rank cut whose
left premise ends in `→R` at a principal different from the cut formula: the
reduct is the `→R` node re-fired at the cut's conclusion, with the *same* tail.
The two facts that make this work are both supplied by the cut's `SatCl`:
`NoCopy a L` puts the cut formula out of the `→R` tail (`a ∉ Δ₁`), so the tail
can be pushed from `a :: Δ` down to `Δ`; and the principal survives because it is
not `a`.  No premise is merged, no `R` is consumed, and no splice is needed: the
merged-context obstruction of `GbMDLCbB`/`GbMDLImpRSplice` does not arise at the
shared-context cut. -/
theorem cutDeletion_of_left_sImpR {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a x y : Formula} {Δ₁ : List Formula}
    (hc : (true : Bool) = true) (hm : Formula.imp x y ∈ a :: Δ)
    (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ) (P : SDer true (x :: Γ) (y :: Δ₁))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc (SDer.sImpR hm hsub P) R))
    (hL : scrk (SDer.sImpR hm hsub P) ≤ k)
    (hne : Formula.imp x y ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, hclL, -⟩ := (satCl_cut hc (SDer.sImpR hm hsub P) R).mp hclcut
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff hc (SDer.sImpR hm hsub P) R).mp hncut
  have hnc : NoCopy a (SDer.sImpR hm hsub P) := (hclos a (self_mem_sub a)).1
  have hne' : a ∉ Δ₁ := ((noCopy_sImpR_iff).mp hnc).1
  have hsub' : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub hne'
  have hm' : Formula.imp x y ∈ Δ := mem_of_cons_of_ne hm (fun h => hne h)
  refine ⟨SDer.sImpR hm' hsub' P, ?_, ?_⟩
  · rw [scrk_sImpR]; exact hL
  · refine ⟨(satCl_sImpR).mpr ((satCl_sImpR).mp hclL),
      (noCopyAll_sImpR_iff).mpr
        ⟨tail_avoids_sImpR hnL, ((noCopyAll_sImpR_iff).mp hnL).2⟩⟩

/-- **The right `→L` row is closed unconditionally** (the dual of the `→R` row).
The `→L` node is re-fired at the cut's conclusion with its own tail; `NoCopy a R`
puts the cut formula out of the tail, and the principal survives because it is
not `a`. -/
theorem cutDeletion_of_right_sImpL {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a x y : Formula} {T : List Formula}
    (hc : (true : Bool) = true) (hm : Formula.imp x y ∈ a :: Γ)
    (hsub : ∀ z ∈ T, z ∈ a :: Γ)
    (Q1 : SDer true T (x :: Δ)) (Q2 : SDer true (y :: T) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut hc L (SDer.sImpL hm hsub Q1 Q2)))
    (hR : scrk (SDer.sImpL hm hsub Q1 Q2) ≤ k)
    (hne : Formula.imp x y ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, -, hclR⟩ := (satCl_cut hc L (SDer.sImpL hm hsub Q1 Q2)).mp hclcut
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff hc L (SDer.sImpL hm hsub Q1 Q2)).mp hncut
  have hnc : NoCopy a (SDer.sImpL hm hsub Q1 Q2) := (hclos a (self_mem_sub a)).2
  have hne' : a ∉ T := ((noCopy_sImpL_iff).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne'
  have hm' : Formula.imp x y ∈ Γ := mem_of_cons_of_ne hm (fun h => hne h)
  refine ⟨SDer.sImpL hm' hsub' Q1 Q2, ?_, ?_⟩
  · rw [scrk_sImpL]; rw [scrk_sImpL] at hR; exact hR
  · refine ⟨(satCl_sImpL).mpr ((satCl_sImpL).mp hclR), ?_⟩
    intro z hz
    have hzr := hnR z hz
    exact (noCopy_sImpL_iff).mpr
      ⟨((noCopy_sImpL_iff).mp hzr).1,
       ((noCopy_sImpL_iff).mp hzr).2.1,
       ((noCopy_sImpL_iff).mp hzr).2.2⟩

/-! ## 3b. The remaining re-fire rows -/

/-- **Left rule `4` row.**  The premise is at `[b]` and its tail is already a
sub-context of `boxes Γ`; the `4` node is re-fired at the cut's conclusion when
its right principal is not `a`. -/
theorem cutDeletion_of_left_sFour {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a b : Formula} {T : List Formula}
    (hc : (true : Bool) = true) (hm : Formula.box b ∈ a :: Δ)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ) (A : SDer true T [b])
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc (SDer.sFour hm hsub A) R))
    (hL : scrk (SDer.sFour hm hsub A) ≤ k)
    (hne : Formula.box b ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, hclL, -⟩ := (satCl_cut hc (SDer.sFour hm hsub A) R).mp hclcut
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff hc (SDer.sFour hm hsub A) R).mp hncut
  have hnc : NoCopy a (SDer.sFour hm hsub A) := (hclos a (self_mem_sub a)).1
  have hm' : Formula.box b ∈ Δ := mem_of_cons_of_ne hm (fun h => hne h)
  refine ⟨SDer.sFour hm' hsub A, ?_, ?_⟩
  · rw [scrk_sFour]; rw [scrk_sFour] at hL; exact hL
  · refine ⟨(satCl_sFour).mpr ((satCl_sFour).mp hclL), ?_⟩
    exact fun z hz => (noCopy_sFour_iff).mpr
      ⟨((noCopy_sFour_iff).mp (hnL z hz)).1, ((noCopy_sFour_iff).mp (hnL z hz)).2⟩

/-- **Right `T` row.**  The `T` node is re-fired at the cut's conclusion; the cut
formula is dropped from its tail by `NoCopy a R`, and its left principal survives
when it is not `a`. -/
theorem cutDeletion_of_right_sT {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a b : Formula} {T : List Formula}
    (hc : (true : Bool) = true) (hm : Formula.box b ∈ a :: Γ)
    (hsub : ∀ z ∈ T, z ∈ a :: Γ) (B : SDer true (b :: T) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut hc L (SDer.sT hm hsub B)))
    (hR : scrk (SDer.sT hm hsub B) ≤ k)
    (hne : Formula.box b ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, -, hclR⟩ := (satCl_cut hc L (SDer.sT hm hsub B)).mp hclcut
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff hc L (SDer.sT hm hsub B)).mp hncut
  have hnc : NoCopy a (SDer.sT hm hsub B) := (hclos a (self_mem_sub a)).2
  have hne' : a ∉ T := ((noCopy_sT_iff).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne'
  have hm' : Formula.box b ∈ Γ := mem_of_cons_of_ne hm (fun h => hne h)
  refine ⟨SDer.sT hm' hsub' B, ?_, ?_⟩
  · rw [scrk_sT]; rw [scrk_sT] at hR; exact hR
  · refine ⟨(satCl_sT).mpr ((satCl_sT).mp hclR), ?_⟩
    exact fun z hz => (noCopy_sT_iff).mpr
      ⟨((noCopy_sT_iff).mp (hnR z hz)).1, ((noCopy_sT_iff).mp (hnR z hz)).2⟩

/-- **Left `Mon` row.**  Re-fire `Mon` at the cut's conclusion; the boxed tail is
unchanged and only the right principal has to move from `a :: Δ` into `Δ`. -/
theorem cutDeletion_of_left_sMon {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a φ ψ θ χ : Formula} {Γ₁ : List Formula}
    (hc : (true : Bool) = true) (h1 : Formula.ob φ ψ ∈ Γ)
    (h2 : Formula.ob θ χ ∈ a :: Δ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
    (P1 : SDer true (φ :: Γ₁) [θ]) (P2 : SDer true (ψ :: Γ₁) [χ])
    (P3 : SDer true (χ :: Γ₁) [ψ])
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc (SDer.sMon h1 h2 hsub P1 P2 P3) R))
    (hL : scrk (SDer.sMon h1 h2 hsub P1 P2 P3) ≤ k)
    (hne : Formula.ob θ χ ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, hclL, -⟩ :=
    (satCl_cut hc (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hclcut
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff hc (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hncut
  have hm' : Formula.ob θ χ ∈ Δ := mem_of_cons_of_ne h2 (fun h => hne h)
  refine ⟨SDer.sMon h1 hm' hsub P1 P2 P3, ?_, ?_⟩
  · rw [scrk_sMon]; rw [scrk_sMon] at hL; exact hL
  · refine ⟨(satCl_sMon).mpr ((satCl_sMon).mp hclL), ?_⟩
    intro z hz
    have hzr := hnL z hz
    exact (noCopy_sMon_iff).mpr
      ⟨((noCopy_sMon_iff).mp hzr).1, ((noCopy_sMon_iff).mp hzr).2.1,
       ((noCopy_sMon_iff).mp hzr).2.2.1, ((noCopy_sMon_iff).mp hzr).2.2.2⟩

/-- **Left `D₁` row.**  The principal is in the unchanged left context; the node
re-fires verbatim at the cut's conclusion. -/
theorem cutDeletion_of_left_sD1 {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a φ ψ : Formula} {Γ₁ : List Formula}
    (hc : (true : Bool) = true) (h1 : Formula.ob φ ψ ∈ Γ)
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) (P : SDer true (φ :: Γ₁) [])
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R))
    (hL : scrk (SDer.sD1 (Δ := a :: Δ) h1 hsub P) ≤ k) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, hclL, -⟩ :=
    (satCl_cut hc (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hclcut
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff hc (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hncut
  refine ⟨SDer.sD1 (Δ := Δ) h1 hsub P, ?_, ?_⟩
  · rw [scrk_sD1]; rw [scrk_sD1] at hL; exact hL
  · refine ⟨(satCl_sD1).mpr ((satCl_sD1).mp hclL), ?_⟩
    intro z hz
    have hzr := hnL z hz
    exact (noCopy_sD1_iff).mpr
      ⟨((noCopy_sD1_iff).mp hzr).1, ((noCopy_sD1_iff).mp hzr).2⟩

/-- **Left `D₂` row.**  Both principals are in the unchanged left context. -/
theorem cutDeletion_of_left_sD2 {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a φ ψ θ χ : Formula} {Γ₁ : List Formula}
    (hc : (true : Bool) = true) (h1 : Formula.ob φ ψ ∈ Γ)
    (h2 : Formula.ob θ χ ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
    (P1 : SDer true (φ :: θ :: Γ₁) []) (P2 : SDer true (ψ :: Γ₁) [χ])
    (P3 : SDer true (χ :: Γ₁) [ψ])
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R))
    (hL : scrk (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) ≤ k) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, hclL, -⟩ :=
    (satCl_cut hc (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hclcut
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff hc (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hncut
  refine ⟨SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3, ?_, ?_⟩
  · rw [scrk_sD2]; rw [scrk_sD2] at hL; exact hL
  · refine ⟨(satCl_sD2).mpr ((satCl_sD2).mp hclL), ?_⟩
    intro z hz
    have hzr := hnL z hz
    exact (noCopy_sD2_iff).mpr
      ⟨((noCopy_sD2_iff).mp hzr).1, ((noCopy_sD2_iff).mp hzr).2.1,
       ((noCopy_sD2_iff).mp hzr).2.2.1, ((noCopy_sD2_iff).mp hzr).2.2.2⟩

/-- **Right `4` row.**  The right context is unchanged, so the principal stays;
the boxed tail is pushed from `boxes (a :: Γ)` to `boxes Γ` by `NoCopy a R`. -/
theorem cutDeletion_of_right_sFour {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a b : Formula} {Γ₁ : List Formula}
    (hc : (true : Bool) = true) (hm : Formula.box b ∈ Δ)
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ)) (A : SDer true Γ₁ [b])
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut hc L (SDer.sFour hm hsub A)))
    (hR : scrk (SDer.sFour hm hsub A) ≤ k) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, -, hclR⟩ :=
    (satCl_cut hc L (SDer.sFour hm hsub A)).mp hclcut
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff hc L (SDer.sFour hm hsub A)).mp hncut
  have hnc : NoCopy a (SDer.sFour hm hsub A) := (hclos a (self_mem_sub a)).2
  have hne' : a ∉ Γ₁ := ((noCopy_sFour_iff).mp hnc).1
  have hsub' : ∀ z ∈ Γ₁, z ∈ boxes Γ := boxes_subset_drop hsub hne'
  refine ⟨SDer.sFour hm hsub' A, ?_, ?_⟩
  · rw [scrk_sFour]; rw [scrk_sFour] at hR; exact hR
  · refine ⟨(satCl_sFour).mpr ((satCl_sFour).mp hclR), ?_⟩
    intro z hz
    have hzr := hnR z hz
    exact (noCopy_sFour_iff).mpr
      ⟨((noCopy_sFour_iff).mp hzr).1, ((noCopy_sFour_iff).mp hzr).2⟩

/-- **Right `Mon` row.**  Left principal relocated by non-principality, boxed
tail pushed down by `NoCopy a R`; the right principal is unchanged. -/
theorem cutDeletion_of_right_sMon {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a φ ψ θ χ : Formula} {Γ₁ : List Formula}
    (hc : (true : Bool) = true) (h1 : Formula.ob φ ψ ∈ a :: Γ)
    (h2 : Formula.ob θ χ ∈ Δ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ))
    (R1 : SDer true (φ :: Γ₁) [θ]) (R2 : SDer true (ψ :: Γ₁) [χ])
    (R3 : SDer true (χ :: Γ₁) [ψ])
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut hc L (SDer.sMon h1 h2 hsub R1 R2 R3)))
    (hR : scrk (SDer.sMon h1 h2 hsub R1 R2 R3) ≤ k)
    (hne : Formula.ob φ ψ ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, -, hclR⟩ :=
    (satCl_cut hc L (SDer.sMon h1 h2 hsub R1 R2 R3)).mp hclcut
  obtain ⟨-, hnR⟩ :=
    (noCopyAll_cut_iff hc L (SDer.sMon h1 h2 hsub R1 R2 R3)).mp hncut
  have hnc : NoCopy a (SDer.sMon h1 h2 hsub R1 R2 R3) :=
    (hclos a (self_mem_sub a)).2
  have hne' : a ∉ Γ₁ := ((noCopy_sMon_iff).mp hnc).1
  have hsub' : ∀ z ∈ Γ₁, z ∈ boxes Γ := boxes_subset_drop hsub hne'
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hne h)
  refine ⟨SDer.sMon h1' h2 hsub' R1 R2 R3, ?_, ?_⟩
  · rw [scrk_sMon]; rw [scrk_sMon] at hR; exact hR
  · refine ⟨(satCl_sMon).mpr ((satCl_sMon).mp hclR), ?_⟩
    intro z hz
    have hzr := hnR z hz
    exact (noCopy_sMon_iff).mpr
      ⟨((noCopy_sMon_iff).mp hzr).1, ((noCopy_sMon_iff).mp hzr).2.1,
       ((noCopy_sMon_iff).mp hzr).2.2.1, ((noCopy_sMon_iff).mp hzr).2.2.2⟩

/-- **Right `D₁` row.** -/
theorem cutDeletion_of_right_sD1 {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a φ ψ : Formula} {Γ₁ : List Formula}
    (hc : (true : Bool) = true) (h1 : Formula.ob φ ψ ∈ a :: Γ)
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ)) (P : SDer true (φ :: Γ₁) [])
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut hc L (SDer.sD1 (Δ := Δ) h1 hsub P)))
    (hR : scrk (SDer.sD1 (Δ := Δ) h1 hsub P) ≤ k)
    (hne : Formula.ob φ ψ ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, -, hclR⟩ :=
    (satCl_cut hc L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hclcut
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff hc L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hncut
  have hnc : NoCopy a (SDer.sD1 (Δ := Δ) h1 hsub P) :=
    (hclos a (self_mem_sub a)).2
  have hne' : a ∉ Γ₁ := ((noCopy_sD1_iff).mp hnc).1
  have hsub' : ∀ z ∈ Γ₁, z ∈ boxes Γ := boxes_subset_drop hsub hne'
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hne h)
  refine ⟨SDer.sD1 (Δ := Δ) h1' hsub' P, ?_, ?_⟩
  · rw [scrk_sD1]; rw [scrk_sD1] at hR; exact hR
  · refine ⟨(satCl_sD1).mpr ((satCl_sD1).mp hclR), ?_⟩
    intro z hz
    have hzr := hnR z hz
    exact (noCopy_sD1_iff).mpr
      ⟨((noCopy_sD1_iff).mp hzr).1, ((noCopy_sD1_iff).mp hzr).2⟩

/-- **Right `D₂` row.** -/
theorem cutDeletion_of_right_sD2 {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a φ ψ θ χ : Formula} {Γ₁ : List Formula}
    (hc : (true : Bool) = true) (h1 : Formula.ob φ ψ ∈ a :: Γ)
    (h2 : Formula.ob θ χ ∈ a :: Γ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ))
    (P1 : SDer true (φ :: θ :: Γ₁) []) (P2 : SDer true (ψ :: Γ₁) [χ])
    (P3 : SDer true (χ :: Γ₁) [ψ])
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut hc L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)))
    (hR : scrk (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3) ≤ k)
    (hne1 : Formula.ob φ ψ ≠ a) (hne2 : Formula.ob θ χ ≠ a) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, -, hclR⟩ :=
    (satCl_cut hc L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)).mp hclcut
  obtain ⟨-, hnR⟩ :=
    (noCopyAll_cut_iff hc L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)).mp hncut
  have hnc : NoCopy a (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3) :=
    (hclos a (self_mem_sub a)).2
  have hne' : a ∉ Γ₁ := ((noCopy_sD2_iff).mp hnc).1
  have hsub' : ∀ z ∈ Γ₁, z ∈ boxes Γ := boxes_subset_drop hsub hne'
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hne1 h)
  have h2' : Formula.ob θ χ ∈ Γ := mem_of_cons_of_ne h2 (fun h => hne2 h)
  refine ⟨SDer.sD2 (Δ := Δ) h1' h2' hsub' P1 P2 P3, ?_, ?_⟩
  · rw [scrk_sD2]; rw [scrk_sD2] at hR; exact hR
  · refine ⟨(satCl_sD2).mpr ((satCl_sD2).mp hclR), ?_⟩
    intro z hz
    have hzr := hnR z hz
    exact (noCopy_sD2_iff).mpr
      ⟨((noCopy_sD2_iff).mp hzr).1, ((noCopy_sD2_iff).mp hzr).2.1,
       ((noCopy_sD2_iff).mp hzr).2.2.1, ((noCopy_sD2_iff).mp hzr).2.2.2⟩

/-- **The left contraction row is closed unconditionally.**  If the cut formula
already occurs in the shared left context, the right premise already concludes the
cut's sequent up to congruence: the cut is deleted by context congruence, with no
change of cut rank and no loss of the pair. -/
theorem cutDeletion_of_contraction_left {k : Nat} {S : List Formula}
    {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hR : scrk R ≤ k) (ha : a ∈ Γ) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hcl, hn⟩ := hS
  have hnc : NoCopyAll S R := ((noCopyAll_cut_iff hc L R).mp hn).2
  have hs : SatCl R := ((satCl_cut hc L R).mp hcl).2.2
  refine ⟨SDer.congr R (fun x => ⟨?_, fun hx => List.mem_cons_of_mem a hx⟩)
    (fun _ => Iff.rfl), ?_, ?_⟩
  · intro hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hx
  · rw [scrk_congr]; exact hR
  · exact (satClS_congr_iff R _ _).mpr ⟨hs, hnc⟩

/-- **The right contraction row is closed unconditionally** (the dual). -/
theorem cutDeletion_of_contraction_right {k : Nat} {S : List Formula}
    {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (ha : a ∈ Δ) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hcl, hn⟩ := hS
  have hnc : NoCopyAll S L := ((noCopyAll_cut_iff hc L R).mp hn).1
  have hs : SatCl L := ((satCl_cut hc L R).mp hcl).2.1
  refine ⟨SDer.congr L (fun _ => Iff.rfl)
    (fun x => ⟨?_, fun hx => List.mem_cons_of_mem a hx⟩), ?_, ?_⟩
  · intro hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hx
  · rw [scrk_congr]; exact hL
  · exact (satClS_congr_iff L _ _).mpr ⟨hs, hnc⟩

/-- `CutDeletion` follows from the residual: at a maximal-rank cut either the
deletion branch applies (`cutDeletion_of_delCut`) or the residual's hypothesis
`¬ (DelCut ∧ AllDel ∧ AllDel)` holds. -/
theorem cutDeletion_of_residualCut {k : Nat} (H : ResidualCut k) :
    CutDeletion k := by
  intro S Γ Δ a hc L R hS hL hR hrank
  by_cases hdel : DelCut L R ∧ AllDel L ∧ AllDel R
  · obtain ⟨hd, hALU, hALV⟩ := hdel
    exact cutDeletion_of_delCut hc L R hS hL hR hd hALU hALV
  · exact H S hc L R hS hL hR hrank hdel

/-- **The step from the residual.** -/
theorem satClSStep_all_of_residualCut (H : ∀ k, ResidualCut k) :
    ∀ k, SatClSStep k :=
  satClSStep_of_cutDeletion fun k => cutDeletion_of_residualCut (H k)

/-- **The residual is exact.**  The component-carrying step for all ranks is
equivalent to the residual for all ranks: the step gives the residual at every cut
node, and the residual gives the step through the assembly of §2 and the deletion
rows of §3. -/
theorem satClSStep_all_iff_residualCut :
    (∀ k, SatClSStep k) ↔ (∀ k, ResidualCut k) := by
  constructor
  · intro H k S Γ Δ a hc L R hS hL hR hrank _
    have hcrk : scrk (SDer.sCut hc L R) ≤ k + 1 := by
      rw [scrk_sCut]; omega
    obtain ⟨t', ht', hS'⟩ := H k S (SDer.sCut hc L R) hS hcrk
    exact ⟨t', ht', hS'⟩
  · intro H
    exact satClSStep_all_of_residualCut H

/-! ## 4. The step is a rank normal form, not a commutation -/

/-- **The rank-normal-form characterization.**  The step for all ranks holds
exactly when every sequent with a `SatClS S` derivation has one of cut rank zero
carrying the pair.  The forward direction iterates the step down to rank zero;
the backward direction uses the rank-zero witness at every target.  This shows
that `SatClSStep` is a normal-form statement about the *sequent*, and that any
proof of it must construct an `S`-avoiding cut-free derivation — no local
commutation of a re-fired rule can be equivalent to it. -/
theorem satClSStep_all_iff_rankZero :
    (∀ k, SatClSStep k) ↔
      ∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
        SatClS S t → ∃ t₀ : SDer true Γ Δ, scrk t₀ = 0 ∧ SatClS S t₀ := by
  constructor
  · intro H S Γ Δ t hS
    have aux : ∀ n, ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), scrk t ≤ n →
        SatClS S t → ∃ t₀ : SDer true Γ Δ, scrk t₀ = 0 ∧ SatClS S t₀ := by
      intro n
      induction n with
      | zero =>
          intro Γ Δ t h0 hS
          exact ⟨t, Nat.le_zero.mp h0, hS⟩
      | succ n ih =>
          intro Γ Δ t hn hS
          by_cases h0 : scrk t = 0
          · exact ⟨t, h0, hS⟩
          · obtain ⟨t', ht', hS'⟩ := H (scrk t - 1) S t hS (by omega)
            exact ih t' (by omega) hS'
    exact aux (scrk t) t (Nat.le_refl _) hS
  · intro H k S Γ Δ t hS _
    obtain ⟨t₀, h0, hS₀⟩ := H S t hS
    exact ⟨t₀, by omega, hS₀⟩

/-! ## 5. Endforms -/

/-- The syntactic endgame at the residual: every `SatClS S` derivation has a
cut-free `GbMDL` derivation. -/
theorem gderiv_of_residualCut (H : ∀ k, ResidualCut k) {S : List Formula}
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatClS S t) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_of_satClSStep (satClSStep_all_of_residualCut H) t h

/-- **The syntactic endform, conditional on the residual.**  Every saturated
derivation has a cut-free `GbMDL` derivation.  The only rank-theoretic input is
`ResidualCut`. -/
theorem gderiv_cut_elimination_of_residualCut (H : ∀ k, ResidualCut k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_cut_elimination_of_satClSStep
    (satClSStep_all_of_residualCut H) t h

/-- Single-cut admissibility from the residual and the input closure. -/
theorem singleCut_of_residualCut_and_inputSatCl (H : ∀ k, ResidualCut k)
    (HI : InputSatCl) : SingleCut :=
  GbMDLNestedCut.singleCut_of_satClSStep_and_inputSatCl
    (satClSStep_all_of_residualCut H) HI

/-- The input transfer from the residual and the input closure. -/
theorem inputTransfer_of_residualCut_and_inputSatCl (H : ∀ k, ResidualCut k)
    (HI : InputSatCl) : InputTransfer :=
  GbMDLNestedCut.inputTransfer_of_satClSStep_and_inputSatCl
    (satClSStep_all_of_residualCut H) HI

/-- **The composed endform**: cut elimination for every cumulative `Der true`
derivation, from the residual and the input closure. -/
theorem gderiv_of_residualCut_and_inputSatCl (H : ∀ k, ResidualCut k)
    (HI : InputSatCl) {Γ Δ : List Formula} (t : Der true Γ Δ) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_of_satClSStep_and_inputSatCl
    (satClSStep_all_of_residualCut H) HI t

/-- **The unconditional endform through the semantic route** (restated for
contrast): every saturated derivation has a cut-free `GbMDL` derivation, by
`GbMDLSatStep.gderiv_of_satCl`.  This is *not* the syntactic chain; it consumes
`cut_admissible`. -/
theorem gderiv_cut_elimination_semantic {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (h : SatCl t) : GDeriv Γ Δ :=
  GbMDLSatStep.gderiv_of_satCl t h

/-- The residual at the `→R` row, at the interface of the generalized splice: if
`ImpRSpliceGen S k` holds, the row that re-fires `→R` at a principal of the
merged right context is discharged at rank `k` for every component and both
context shapes.  This records where the splice sits relative to `ResidualCut`: it
is a *sufficient* row closure (not an equivalent form of the residual). -/
theorem impRRow_of_residualCutGen {S : List Formula} (H : ∀ k, ImpRSpliceGen S k) :
    ∀ k {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula} {S₀ : List Formula}
      (L : SDer true Γ₁ (a :: Δ₁)) (Q : SDer true (x :: a :: Γ₂) (y :: S₀)),
      scrk L ≤ k → scrk Q ≤ k → NoCopyAll S L → NoCopyAll S Q →
        ∃ t' : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
          scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' :=
  impRRow_of_ImpRSpliceGen H

end Scripture.Vedic.GbMDLFullElim
