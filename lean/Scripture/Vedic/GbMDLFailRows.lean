import Scripture.Vedic.GbMDLStrengthened
import Scripture.Vedic.GbMDLCutFold
import Scripture.Vedic.GbMDLDeepBranch

/-!
# Layer 3 — GbMDL: the failing-discipline rows — the non-commutant reduct, and
the essential frontier

`GbMDLStrengthened` threads the one-sided tail discipline `Avoid S Γ`
(resp. `Avoid S Δ`) through the induction and leaves in its frontier
`FrontierTailMinusCopy` the three re-firing rows *with their discipline failing*
(`S ∩ Γ ≠ ∅` at a left `→L` / `T` row, `S ∩ Δ ≠ ∅` at a right `→R` row), together
with the two nested rows whose sibling closure fails and the deletable cuts
outside `AllDel`.  At those rows the canonical *commutant* is unavailable: it
re-fires the rule at the merged tail `T ++ Γ` (resp. `Δ ++ Δ₁`, `Γ ++ Γ`), which
contains the component, so `NoCopyAll S` fails (`..._commutation_obstructed`).

This module separates, per failing shape, the reduction routes and decides them.

## What is proved

### §1. The non-commutant reduct: passive-side erasure

* `rowReduct_of_notUses_right`, `rowReduct_of_notUses_left` — **the alternative
  construction**: if the *other* premise does not essentially use the cut formula
  (`¬ Uses a R` at a left-type row, `¬ Uses a L` at a right-type row), the cut is
  *deleted*, not commuted: `GbMDLCbB.erase_left` / `erase_right` drop the cut
  formula from the passive premise's context, and the erased premise itself is
  the reduct.  No explicit tail is created, so `SatClS S` passes unchanged and no
  discipline is consumed.
* `rowReduct_of_passive_side` — the unified form
  `¬ Uses a L ∨ ¬ Uses a R → RowReduct S k Γ Δ`, at any root cut carrying
  `SatClS S` and the premise rank bounds.  This is the exact class of
  frontier-instances that the erasure removes.

### §2. The re-firing rows close under `discipline ∨ passive other side`

Per shape, the row theorem is the disjunction of the two routes:

* `leftImpL_row_of_avoid_or_passive` — left `→L`: `Avoid S Γ ∨ ¬ Uses a R`.
* `leftT_row_of_avoid_or_passive` — left `T`: `Avoid S Γ ∨ ¬ Uses a R`.
* `rightImpR_row_of_avoid_or_passive` — right `→R`: `Avoid S Δ ∨ ¬ Uses a L`.
* `leftCut_row_of_subB_or_passive`, `rightCut_row_of_subB_or_passive` — the
  nested rows: sibling closure `NoCopyAll (sub b) R` (resp. `L`) **or** passive
  other side.

So each of the five rows is closed at every failing-discipline instance on which
the erasure route applies.  The rank residual `MergeStepUpTo k n` and the inner
node bounds are consumed only by the disciplined branch; the passive branch is a
rank-preserving deletion.

### §3. The occupied failing row, resolved

The `GbMDLStrengthened` witness `obsS`/`obsΓ`/`obsΔ`/`obsT`/`obsP1`/`obsP2`/
`obsR` is a live-use left `→L` row whose component meets the cut's left context,
so its discipline fails and its canonical commutant loses the component.  Its
right premise is `⊥L` and hence passive in the cut formula:

* `obsL`, `obsCut` — the row's left premise and cut node.
* `obs_satClS` — the cut carries `SatClS obsS` (so the row data hold).
* `obs_right_passive` — `¬ Uses (atom 1) obsR`.
* `obs_rowReduct` — `RowReduct obsS 0 obsΓ obsΔ`: **a non-commutant reduct
  exists**, obtained by erasing the cut formula from `obsR` (the erased premise
  is `⊥L` at `obsΓ`).
* `obs_failing_row_resolved` — the packaged verdict: the discipline fails, the
  canonical commutant fails, and yet the row has a reduct.

### §4. The route verdicts at the remaining (essential) case

When the discipline fails *and* the other premise uses the cut formula, the
erasure is unavailable.  The other named routes are decided:

* `leftImpL_not_rootUse`, `leftT_not_rootUse`, `leftCut_not_rootUse` — the
  failing left rows are strictly deep uses (`a ∉ Γ` and the root principal is not
  `a`), so `UsesRoot a L` fails.
* `leftImpL_not_principalPair`, `leftT_not_principalPair`,
  `leftCut_not_principalPair` — hence `PrincipalPairImpBox a L R` fails, so the
  implication/box principal reduction does not cover the row (and the deep-branch
  fold `GbMDLDeepBranch.impRFold_of_usesRoot` reads the cut's *left* premise at a
  root `→R` at `a`, which these rows do not have).
* `copyRow_cut_rank_succ` — any route that re-fires the cut on `a` between
  premises of cut rank `≤ k` has cut rank exactly `k + 1` (the `scrk` of a cut
  counts the cut formula), one step above the row's discipline: the rank cannot
  be paid by re-cutting `a`.

### §5. The reduced frontier

* `FrontierFailRows k` — `FrontierTailMinusCopy k` plus the two hypotheses
  `Uses a L` and `Uses a R`: the range of the frontier on which neither premise
  is passive, i.e. the genuinely essential (and still possibly discipline-failing)
  instances.
* `frontierTail_of_frontierFailRows` — the reduced frontier implies the
  strengthened frontier: outside its range one premise is passive and §1 deletes
  the cut.
* `frontierFailRows_of_frontierTail` — the converse inclusion (fewer instances).
* `satClSStep_all_iff_frontierFailRows` — **the exact reduction**: the
  component-carrying rank step for all ranks is equivalent to the frontier
  restricted to the essential instances.
* `frontierFailRows_of_frontierMinusObligation` — the frontier without the
  obligation-root pairs is an instance of the reduced frontier.
* `gderiv_of_frontierFailRows`, `gderiv_cut_elimination_of_frontierFailRows` —
  the syntactic endforms from the reduced frontier.

### §6. An inhabited essential failing row (the reduced frontier is not vacuous)

`essA = atom 0 → atom 1` (`k = 0`), `essZ = atom 2 → atom 2`,
`essΓ = [essZ, atom 2]`,
`essΔ = [atom 1, atom 1 → atom 1, atom 0 → atom 0]`:

* `essL`, `essR`, `essCut` — a left `→L` row at `essZ` whose second premise uses
  `essA` at a root `→R` (deep in `essL`), and a right premise `essR` that
  root-uses `essA` at `→L`.  Both premises use the cut formula, so neither
  erasure applies; the discipline fails (`essZ ∈ essS ∩ essΓ`); the cut carries
  `SatClS essS` (`ess_satClS`) and `rank essA = 0 + 1`.
* `ess_not_principalPair` — the row is outside `PrincipalPairImpBox`
  (`¬ UsesRoot essA essL`).
* `ess_not_copyRowDisciplined` — the row is outside the disciplined class.
* `ess_not_delCut`, `ess_allDel_L`, `ess_allDel_R`,
  `ess_not_obligationRootPair` — the row is outside the deletion class
  (`AllDel` holds on both premises, the cut itself is not `DelCut`) and outside
  the obligation-root pairs.
* `ess_rowReduct` — yet the row has a reduct: `essReduct` is the cut-free
  `→R` derivation at `atom 1 → atom 1 ∈ essΔ`.
* `ess_failing_row_essential` — the packaged witness: both premises use the cut
  formula, the discipline fails, the cut carries `SatClS`, and the row has a
  reduct.  So the essential case of the reduced frontier is inhabited and is
  *not* refuted; the passive route is genuinely unavailable there.
* `ess_frontierFail_antecedents` — the full antecedent list of
  `FrontierFailRows 0` holds at the witness data (non-deletion, `AllDel` on both
  premises, `a ∉ Γ`, `a ∉ Δ`, no principal pair, no obligation pair, outside the
  disciplined class, both premises use the cut formula, `SatClS`, the rank
  bounds and the rank equation), **and** the row has a reduct.  Hence the
  reduced frontier's range is inhabited and every one of its antecedent
  hypotheses is consistent.

## What remains, exactly

1. **The passive half of every failing row is closed** (§1–§2), unconditionally
   and at the row's own rank; the ruled-out sub-class is exhibited on the
   occupied row (§3).  The canonical commutant is not needed.
2. **The essential half remains**: a failing-discipline re-firing (or nested)
   row with `Uses a L` and `Uses a R`.  There the erasure route is dead by its
   own hypothesis, the principal-pair route is excluded (`¬ UsesRoot a L`), the
   deep-branch fold reads the wrong premise root, and a re-fired cut on `a` costs
   exactly `k + 1`.  No further construction is supplied here, and no
   counterexample is known: the reduced frontier is exactly this class plus the
   deletable cuts outside `AllDel`.  §6 exhibits an inhabited instance of the
   essential half at which the row is nonetheless true, so the reduced frontier
   is neither vacuous nor refuted by that witness; what is missing is a uniform
   reduct at the essential rows.
3. **The residual reduction is exact but not a closure**: `FrontierFailRows`
   is equivalent to `SatClSStep` for all ranks, so it names the frontier member
   without deciding it.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLFailRows

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLEndgame
open Scripture.Vedic.GbMDLCopyRows
open Scripture.Vedic.GbMDLStrengthened
open Scripture.Vedic.GbMDLObligationPairs

/-! ## 1. The non-commutant reduct: passive-side erasure -/

/-- **The cut is deleted, not commuted, when the right premise is passive in the
cut formula.**  The reduct is the cut formula erasure of the right premise
(`GbMDLCbB.erase_left`): same conclusion, the right premise's cut rank, `SatCl`
and every component preserved, no explicit tail conjured and no discipline
consumed. -/
theorem rowReduct_of_notUses_right {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hk : scrk R ≤ k) (hnot : ¬ Uses a R) :
    RowReduct S k Γ Δ := by
  have hSe : SatClS S (SDer.sCut rfl L R) := by
    rw [Subsingleton.elim hc rfl] at hS
    exact hS
  exact satClSStepAt_cut_of_notUses L R hnot hSe hk

/-- **The dual deletion**, when the left premise is passive in the cut formula. -/
theorem rowReduct_of_notUses_left {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hk : scrk L ≤ k) (hnot : ¬ Uses a L) :
    RowReduct S k Γ Δ := by
  have hSe : SatClS S (SDer.sCut rfl L R) := by
    rw [Subsingleton.elim hc rfl] at hS
    exact hS
  exact satClSStepAt_cut_of_notUses_left L R hnot hSe hk

/-- **The unified passive-side deletion** at a root cut: if either premise is
passive in the cut formula, the component-carrying reduct exists at the row's
own premise-rank bound.  This is the exact alternative to the commutant at the
failing rows. -/
theorem rowReduct_of_passive_side {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (h : ¬ Uses a L ∨ ¬ Uses a R) : RowReduct S k Γ Δ := by
  rcases h with hnot | hnot
  · exact rowReduct_of_notUses_left hc L R hS hL hnot
  · exact rowReduct_of_notUses_right hc L R hS hR hnot

/-! ## 2. The re-firing rows close under `discipline ∨ passive other side` -/

/-- **The left `→L` row: tail discipline, or the right premise is passive.** -/
theorem leftImpL_row_of_avoid_or_passive {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (hL : scrk (SDer.sImpL hm hsub P1 P2) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a P1 ∨ Uses a P2)
    (hav : Avoid S Γ ∨ ¬ Uses a R)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (leftImpLCut₁ P1 R) ≤ n)
    (hs2 : ssize (leftImpLCut₂ P2 R) ≤ n) :
    RowReduct S k Γ Δ := by
  rcases hav with hav | hnot
  · exact leftImpL_row_of_avoid hm hsub P1 P2 R hS hL hR hrank huse hav H hs1 hs2
  · exact rowReduct_of_notUses_right rfl _ R hS hR hnot

/-- **The left `T` row: tail discipline, or the right premise is passive.** -/
theorem leftT_row_of_avoid_or_passive {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (hL : scrk (SDer.sT hm hsub B) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a B)
    (hav : Avoid S Γ ∨ ¬ Uses a R)
    (H : MergeStepUpTo k n) (hs : ssize (leftTCut B R) ≤ n) :
    RowReduct S k Γ Δ := by
  rcases hav with hav | hnot
  · exact leftT_row_of_avoid hm hsub B R hS hL hR hrank huse hav H hs
  · exact rowReduct_of_notUses_right rfl _ R hS hR hnot

/-- **The right `→R` row: tail discipline, or the left premise is passive.** -/
theorem rightImpR_row_of_avoid_or_passive {S : List Formula} {k n : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a Q)
    (hav : Avoid S Δ ∨ ¬ Uses a L)
    (H : MergeStepUpTo k n) (hs : ssize (rightImpRCut L Q) ≤ n) :
    RowReduct S k Γ Δ := by
  rcases hav with hav | hnot
  · exact rightImpR_row_of_avoid hm hsub Q L hS hL hR hrank huse hav H hs
  · exact rowReduct_of_notUses_left rfl L _ hS hL hnot

/-- **The left `Cut` (nested) row: sibling closure, or the right premise is
passive.**  The passive branch needs neither the sibling closure nor an inner
residual. -/
theorem leftCut_row_of_subB_or_passive {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (h : NoCopyAll (sub b) R ∨ ¬ Uses a R)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (leftCutCut₁ u R) ≤ n)
    (hs2 : ssize (leftCutCut₂ v R) ≤ n) :
    RowReduct S k Γ Δ := by
  rcases h with hB | hnot
  · exact leftCut_row_of_inner_of_subB hc u v R hS hL hR hrank huse hB H hs1 hs2
  · exact rowReduct_of_notUses_right rfl _ R hS hR hnot

/-- **The right `Cut` (nested) row: sibling closure, or the left premise is
passive.** -/
theorem rightCut_row_of_subB_or_passive {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (h : NoCopyAll (sub b) L ∨ ¬ Uses a L)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (rightCutCut₁ L u) ≤ n)
    (hs2 : ssize (rightCutCut₂ L v) ≤ n) :
    RowReduct S k Γ Δ := by
  rcases h with hB | hnot
  · exact rightCut_row_of_inner_of_subB hc u v L hS hL hR hrank huse hB H hs1 hs2
  · exact rowReduct_of_notUses_left rfl L _ hS hL hnot

/-! ## 3. The occupied failing row, resolved -/

/-- The occupied row's left premise: `→L` at the principal `atom 0 → atom 1`,
over the tail `obsT`. -/
abbrev obsL : SDer true obsΓ (Formula.atom 1 :: obsΔ) :=
  SDer.sImpL obs_hm obs_hsub obsP1 obsP2

/-- The occupied cut node. -/
abbrev obsCut : SDer true obsΓ obsΔ :=
  SDer.sCut rfl obsL obsR

/-- The occupied premise uses the position `atom 1` deeply (`obsP2` is the
initial sequent on `atom 1`). -/
theorem obsL_uses : Uses (Formula.atom 1) obsL :=
  Or.inr (Or.inr obs_huse)

theorem obs_satClS : SatClS obsS obsCut := by
  have hclL : SatCl obsL := by
    unfold obsL obsP1 obsP2
    simp only [SatCl]
    exact ⟨trivial, trivial⟩
  have hclR : SatCl obsR := by
    unfold obsR
    simp only [SatCl]
  refine ⟨?_, ?_⟩
  · rw [obsCut, satCl_cut]
    refine ⟨?_, hclL, hclR⟩
    intro b hb
    simp only [sub, List.mem_singleton] at hb
    subst hb
    refine ⟨?_, ?_⟩
    · unfold obsL obsT obsP1 obsP2
      simp only [NoCopy]
      exact ⟨by simp [obsT], trivial, trivial⟩
    · unfold obsR
      simp only [NoCopy]
  · rw [obsCut, noCopyAll_cut_iff]
    refine ⟨?_, ?_⟩
    · intro z hz
      simp only [obsS, List.mem_singleton] at hz
      subst hz
      unfold obsL obsT obsP1 obsP2
      simp only [NoCopy]
      exact ⟨by simp [obsT], trivial, trivial⟩
    · intro z hz
      simp only [obsS, List.mem_singleton] at hz
      subst hz
      unfold obsR
      simp only [NoCopy]

/-- The occupied row's right premise is passive in the cut formula `atom 1`. -/
theorem obs_right_passive : ¬ Uses (Formula.atom 1) obsR := by
  unfold obsR
  simp only [Uses]
  intro h
  cases h

/-- **The occupied failing row has a reduct**: the erasure route deletes the cut
and the erased right premise (a `⊥L` at `obsΓ`) is the reduct. -/
theorem obs_rowReduct : RowReduct obsS 0 obsΓ obsΔ :=
  rowReduct_of_notUses_right rfl obsL obsR obs_satClS (by simp [obsR]) obs_right_passive

/-- **The occupied falling row, packaged**: the discipline fails, the canonical
commutant loses the component, and a non-commutant reduct exists. -/
theorem obs_failing_row_resolved :
    ¬ Avoid obsS obsΓ ∧
      ¬ NoCopyAll obsS (leftImpLComm obs_hm obs_hsub obsP1 obsP2 obsR) ∧
      RowReduct obsS 0 obsΓ obsΔ :=
  ⟨obs_avoid_fails,
    leftImpL_commutation_obstructed obs_hm obs_hsub obsP1 obsP2 obsR obs_hzS obs_hzΓ,
    obs_rowReduct⟩

/-! ## 4. The route verdicts at the essential case -/

/-- The failing left `→L` row is never a root use: under `a ∉ Γ` the root
principal `x → y` is not `a`.  (This is the hypothesis the deep-branch fold
`GbMDLDeepBranch.impRFold_of_usesRoot` reads on the cut's left premise.) -/
theorem leftImpL_not_rootUse {a x y : Formula} {Γ Δ T : List Formula}
    (hm : Formula.imp x y ∈ Γ) (haΓ : a ∉ Γ) :
    ∀ {hsub : ∀ z ∈ T, z ∈ Γ} {P1 : SDer true T (x :: a :: Δ)}
      {P2 : SDer true (y :: T) (a :: Δ)},
      ¬ UsesRoot a (SDer.sImpL hm hsub P1 P2) :=
  not_usesRoot_sImpL hm haΓ

/-- The failing left `T` row is never a root use. -/
theorem leftT_not_rootUse {a b : Formula} {Γ Δ T : List Formula}
    (hm : Formula.box b ∈ Γ) (haΓ : a ∉ Γ) :
    ∀ {hsub : ∀ z ∈ T, z ∈ Γ} {B : SDer true (b :: T) (a :: Δ)},
      ¬ UsesRoot a (SDer.sT hm hsub B) :=
  not_usesRoot_sT hm haΓ

/-- The failing left `Cut` (nested) row is never a root use. -/
theorem leftCut_not_rootUse {a b : Formula} {Γ Δ : List Formula}
    (hc : (true : Bool) = true)
    {u : SDer true Γ (b :: a :: Δ)} {v : SDer true (b :: Γ) (a :: Δ)} :
    ¬ UsesRoot a (SDer.sCut hc u v) :=
  not_usesRoot_sCut hc

/-- Hence the principal-pair route (`PrincipalPairImpBox`, which needs
`UsesRoot a L`) does not cover the failing left `→L` row. -/
theorem leftImpL_not_principalPair {a x y : Formula} {Γ Δ T : List Formula}
    (hm : Formula.imp x y ∈ Γ) (haΓ : a ∉ Γ)
    {hsub : ∀ z ∈ T, z ∈ Γ} {P1 : SDer true T (x :: a :: Δ)}
    {P2 : SDer true (y :: T) (a :: Δ)} (R : SDer true (a :: Γ) Δ) :
    ¬ PrincipalPairImpBox a (SDer.sImpL hm hsub P1 P2) R :=
  copyRow_not_principalPair _ R (not_usesRoot_sImpL hm haΓ)

/-- The principal-pair route does not cover the failing left `T` row. -/
theorem leftT_not_principalPair {a b : Formula} {Γ Δ T : List Formula}
    (hm : Formula.box b ∈ Γ) (haΓ : a ∉ Γ)
    {hsub : ∀ z ∈ T, z ∈ Γ} {B : SDer true (b :: T) (a :: Δ)}
    (R : SDer true (a :: Γ) Δ) :
    ¬ PrincipalPairImpBox a (SDer.sT hm hsub B) R :=
  copyRow_not_principalPair _ R (not_usesRoot_sT hm haΓ)

/-- The principal-pair route does not cover the failing left `Cut` row. -/
theorem leftCut_not_principalPair {a b : Formula} {Γ Δ : List Formula}
    (hc : (true : Bool) = true) {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} (R : SDer true (a :: Γ) Δ) :
    ¬ PrincipalPairImpBox a (SDer.sCut hc u v) R :=
  copyRow_not_principalPair _ R (not_usesRoot_sCut hc)

/-- **The rank obstruction of every re-cutting route.**  A cut on `a` between
premises of cut rank `≤ k` has cut rank exactly `k + 1`; since `scrk` counts the
cut formula, no construction that re-fires the cut on `a` can land at the row's
rank `≤ k`. -/
theorem copyRow_cut_rank_succ {k : Nat} {Γ Δ : List Formula} {a : Formula}
    {U : SDer true Γ (a :: Δ)} {V : SDer true (a :: Γ) Δ}
    (hU : scrk U ≤ k) (hV : scrk V ≤ k) (hr : rank a = k + 1) :
    scrk (SDer.sCut rfl U V) = k + 1 :=
  scrk_sCut_of_rank_succ hU hV hr

/-! ## 5. The reduced frontier: the essential instances -/

/-- **The frontier of the failing rows that survive the passive erasure.**  This
is `FrontierTailMinusCopy` with the two hypotheses `Uses a L` and `Uses a R`: the
undisciplined rows on which neither premise is passive.  (The five copying rows
have `Uses a L` resp. `Uses a R` by their live-use conjunct, so for them the
extra left/right hypothesis is automatic; it removes exactly the instances that
§1 deletes.) -/
def FrontierFailRows (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      ¬ (DelCut L R ∧ AllDel L ∧ AllDel R) →
      a ∉ Γ → a ∉ Δ → ¬ PrincipalPairImpBox a L R →
      ¬ ObligationRootPair Γ Δ a L R →
      ¬ CopyRowDisciplined S Γ Δ a L R →
      Uses a L → Uses a R →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The reduced frontier implies the strengthened frontier**: outside its
range one of the premises is passive and the passive-side deletion of §1 gives
the reduct. -/
theorem frontierTail_of_frontierFailRows (H : ∀ k, FrontierFailRows k) :
    ∀ k, FrontierTailMinusCopy k := by
  intro k S Γ Δ a hc L R hS hL hR hrank hnd haΓ haΔ hpp hob hcd
  by_cases hUL : Uses a L
  · by_cases hUR : Uses a R
    · exact H k S hc L R hS hL hR hrank hnd haΓ haΔ hpp hob hcd hUL hUR
    · exact rowReduct_of_notUses_right hc L R hS hR hUR
  · exact rowReduct_of_notUses_left hc L R hS hL hUL

/-- The strengthened frontier gives every reduced-frontier instance by
forgetting the two essentiality hypotheses. -/
theorem frontierFailRows_of_frontierTail (H : ∀ k, FrontierTailMinusCopy k) :
    ∀ k, FrontierFailRows k := by
  intro k S Γ Δ a hc L R hS hL hR hrank hnd haΓ haΔ hpp hob hcd _ _
  exact H k S hc L R hS hL hR hrank hnd haΓ haΔ hpp hob hcd

/-- **The exact reduction**: the component-carrying rank step for all ranks is
equivalent to the reduced frontier of the essential instances. -/
theorem satClSStep_all_iff_frontierFailRows :
    (∀ k, SatClSStep k) ↔ (∀ k, FrontierFailRows k) :=
  ⟨fun H => frontierFailRows_of_frontierTail (satClSStep_all_iff_frontierTail.mp H),
    fun H => satClSStep_all_iff_frontierTail.mpr (frontierTail_of_frontierFailRows H)⟩

/-- The frontier without the obligation-root pairs is an instance of the reduced
frontier (its extra conclusion is available for every instance). -/
theorem frontierFailRows_of_frontierMinusObligation
    (H : ∀ k, FrontierCutMinusObligation k) : ∀ k, FrontierFailRows k :=
  frontierFailRows_of_frontierTail (frontierTail_of_frontierMinusObligation H)

/-- The syntactic endform from the reduced frontier: every derivation carrying
the pair `SatClS S` has a cut-free `GbMDL` derivation. -/
theorem gderiv_of_frontierFailRows (H : ∀ k, FrontierFailRows k)
    {S : List Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatClS S t) :
    GDeriv Γ Δ :=
  gderiv_of_frontierTail (frontierTail_of_frontierFailRows H) t h

/-- The syntactic endform from the reduced frontier: every saturated derivation
has a cut-free `GbMDL` derivation. -/
theorem gderiv_cut_elimination_of_frontierFailRows (H : ∀ k, FrontierFailRows k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  gderiv_cut_elimination_of_frontierTail (frontierTail_of_frontierFailRows H) t h

/-! ## 6. An inhabited essential failing row -/

/-- The cut formula of the witness: `atom 0 → atom 1` (rank one, `k = 0`). -/
abbrev essA : Formula := Formula.imp (Formula.atom 0) (Formula.atom 1)

/-- The component formula, also the `→L` principal of the witness: `atom 2 → atom 2`. -/
abbrev essZ : Formula := Formula.imp (Formula.atom 2) (Formula.atom 2)

/-- The cut's left context. -/
abbrev essΓ : List Formula := [essZ, Formula.atom 2]

/-- The cut's right context; `atom 1 → atom 1` is the escape principal of the
reduct. -/
abbrev essΔ : List Formula :=
  [Formula.atom 1, Formula.imp (Formula.atom 1) (Formula.atom 1),
    Formula.imp (Formula.atom 0) (Formula.atom 0)]

/-- The component, meeting the left context at `essZ`. -/
abbrev essS : List Formula := [essZ]

/-- The `→L` tail. -/
abbrev essT : List Formula := [Formula.atom 2]

theorem ess_z_mem_Γ : essZ ∈ essΓ := by simp [essΓ]

theorem ess_sub : ∀ z ∈ essT, z ∈ essΓ := by
  intro z hz
  simp [essT] at hz
  subst hz
  simp [essΓ]

/-- First `→L` premise: the initial sequent on `atom 2`. -/
def essP1 : SDer true essT (Formula.atom 2 :: essA :: essΔ) :=
  SDer.ax (p := 2) (by simp [essT]) (by simp [essΔ])

/-- The inner `→R` on `atom 1 → atom 1`, whose antecedent `atom 1` is added by
the rule (never a tail). -/
def essQ : SDer true
    [Formula.atom 0, Formula.atom 2, Formula.atom 2]
    (Formula.atom 1 :: [Formula.imp (Formula.atom 1) (Formula.atom 1)]) :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
    (Γ := [Formula.atom 0, Formula.atom 2, Formula.atom 2])
    (Δ := [Formula.atom 1, Formula.imp (Formula.atom 1) (Formula.atom 1)])
    (Δ₁ := []) (by simp) (by simp)
    (SDer.ax (p := 1) (by simp) (by simp))

/-- Second `→L` premise: `→R` at the cut formula `essA`, using it deeply. -/
def essP2 : SDer true (Formula.atom 2 :: essT) (essA :: essΔ) :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 1)
    (Γ := Formula.atom 2 :: essT) (Δ := essA :: essΔ)
    (Δ₁ := [Formula.imp (Formula.atom 1) (Formula.atom 1)])
    (by simp [essA, essΔ]) (by simp) essQ

/-- The live-use left `→L` row. -/
def essL : SDer true essΓ (essA :: essΔ) :=
  SDer.sImpL (Γ := essΓ) (Δ := essA :: essΔ) (Γ₁ := essT)
    (x := Formula.atom 2) (y := Formula.atom 2) ess_z_mem_Γ ess_sub essP1 essP2

/-- First `→L` premise of the right premise: `→R` on `atom 0 → atom 0`. -/
def essR1 : SDer true [] (Formula.atom 0 :: essΔ) :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 0)
    (Γ := []) (Δ := Formula.atom 0 :: essΔ) (Δ₁ := [])
    (by simp [essΔ]) (by simp)
    (SDer.ax (p := 0) (by simp) (by simp))

/-- Second `→L` premise of the right premise: the initial sequent on `atom 1`. -/
def essR2 : SDer true (Formula.atom 1 :: []) essΔ :=
  SDer.ax (p := 1) (by simp) (by simp [essΔ])

/-- The right premise, rooted at `→L` at the cut formula (a root use). -/
def essR : SDer true (essA :: essΓ) essΔ :=
  SDer.sImpL (Γ := essA :: essΓ) (Δ := essΔ) (Γ₁ := [])
    (x := Formula.atom 0) (y := Formula.atom 1) (by simp) (by simp) essR1 essR2

/-- The cut node of the witness. -/
abbrev essCut : SDer true essΓ essΔ := SDer.sCut rfl essL essR

theorem ess_satCl_L : SatCl essL := by
  simp [essL, essP1, essP2, essQ, SatCl]

theorem ess_satCl_R : SatCl essR := by
  simp [essR, essR1, essR2, SatCl]

theorem ess_noCopy_a_L : NoCopy essA essL := by
  unfold essL essT essP1 essP2 essQ
  simp only [NoCopy]
  decide

theorem ess_noCopy_atom0_L : NoCopy (Formula.atom 0) essL := by
  unfold essL essT essP1 essP2 essQ
  simp only [NoCopy]
  decide

theorem ess_noCopy_atom1_L : NoCopy (Formula.atom 1) essL := by
  unfold essL essT essP1 essP2 essQ
  simp only [NoCopy]
  decide

theorem ess_noCopy_a_R : NoCopy essA essR := by
  unfold essR essR1 essR2
  simp only [NoCopy]
  decide

theorem ess_noCopy_atom0_R : NoCopy (Formula.atom 0) essR := by
  unfold essR essR1 essR2
  simp only [NoCopy]
  decide

theorem ess_noCopy_atom1_R : NoCopy (Formula.atom 1) essR := by
  unfold essR essR1 essR2
  simp only [NoCopy]
  decide

theorem ess_noCopyAll_L : NoCopyAll essS essL := by
  intro z hz
  simp only [essS, List.mem_singleton] at hz
  subst hz
  unfold essL essT essP1 essP2 essQ
  simp only [NoCopy]
  decide

theorem ess_noCopyAll_R : NoCopyAll essS essR := by
  intro z hz
  simp only [essS, List.mem_singleton] at hz
  subst hz
  unfold essR essR1 essR2
  simp only [NoCopy]
  decide

/-- **The witness cut carries `SatClS essS`.** -/
theorem ess_satClS : SatClS essS essCut := by
  refine ⟨?_, ?_⟩
  · unfold essCut
    rw [satCl_cut]
    refine ⟨?_, ess_satCl_L, ess_satCl_R⟩
    intro b hb
    rcases mem_sub_imp (x := Formula.atom 0) (y := Formula.atom 1) hb with rfl | hb0 | hb1
    · exact ⟨ess_noCopy_a_L, ess_noCopy_a_R⟩
    · rcases mem_sub_atom hb0 with rfl
      exact ⟨ess_noCopy_atom0_L, ess_noCopy_atom0_R⟩
    · rcases mem_sub_atom hb1 with rfl
      exact ⟨ess_noCopy_atom1_L, ess_noCopy_atom1_R⟩
  · unfold essCut
    rw [noCopyAll_cut_iff]
    exact ⟨ess_noCopyAll_L, ess_noCopyAll_R⟩

/-- The cut's left premise uses the cut formula deeply (at the root `→R` of its
second premise). -/
theorem ess_uses_a_L : Uses essA essL :=
  Or.inr (Or.inr (Or.inl rfl))

/-- The cut's right premise root-uses the cut formula at `→L`. -/
theorem ess_uses_a_R : Uses essA essR :=
  Or.inl rfl

theorem ess_rootUse_R : UsesRoot essA essR := by
  unfold essR
  simp only [UsesRoot]

/-- The discipline fails: `essZ` lies in both `essS` and `essΓ`. -/
theorem ess_discipline_fails : ¬ Avoid essS essΓ :=
  fun h => h essZ (by simp [essS]) (by simp [essΓ])

theorem ess_a_not_mem_Γ : essA ∉ essΓ := by
  simp [essA, essZ, essΓ]

theorem ess_a_not_mem_Δ : essA ∉ essΔ := by
  simp [essA, essΔ]

theorem ess_not_rootUse_L : ¬ UsesRoot essA essL := by
  unfold essL
  simp only [UsesRoot]
  decide

theorem ess_rank : rank essA = 0 + 1 := by
  simp [essA, rank_imp]

theorem ess_scrk_L : scrk essL ≤ 0 := by
  simp [essL, essP1, essP2, essQ]

theorem ess_scrk_R : scrk essR ≤ 0 := by
  simp [essR, essR1, essR2]

theorem ess_not_principalPair : ¬ PrincipalPairImpBox essA essL essR :=
  leftImpL_not_principalPair ess_z_mem_Γ ess_a_not_mem_Γ essR

theorem ess_not_copyRowDisciplined :
    ¬ CopyRowDisciplined essS essΓ essΔ essA essL essR := by
  rintro (⟨-, hav⟩ | ⟨⟨Δ₁, x, y, hm, hsub, Q, heq, huse⟩, -⟩
    | ⟨b, hc, u, v, heq, huse, hB⟩ | ⟨b, hc, u, v, heq, huse, hB⟩)
  · exact ess_discipline_fails hav
  · unfold essR at heq
    cases heq
  · unfold essL at heq
    cases heq
  · unfold essR at heq
    cases heq

/-- The left premise's root does not copy the position, but it does use the cut
formula deeply, so `RectLeft` fails. -/
theorem ess_not_rectLeft : ¬ RectLeft essA essL := by
  unfold essL
  exact (not_rectLeft_sImpL_iff (a := essA) (hm := ess_z_mem_Γ) (hsub := ess_sub)
    (P1 := essP1) (P2 := essP2)).mpr (Or.inr (Or.inl rfl))

/-- The cut is not in the deletion class: the left premise is a live-use copying
row and the right premise is a root use. -/
theorem ess_not_delCut : ¬ DelCut essL essR := by
  rintro (⟨-, hr⟩ | ⟨hnot, -⟩)
  · exact ess_not_rectLeft hr
  · exact hnot ess_rootUse_R

theorem ess_allDel_P1 : AllDel essP1 := by
  simp [AllDel, essP1]

theorem ess_allDel_Q : AllDel essQ := by
  simp [AllDel, essQ]

theorem ess_allDel_P2 : AllDel essP2 := by
  simp [AllDel, essP2, ess_allDel_Q]

theorem ess_allDel_L : AllDel essL := by
  simp [AllDel, essL, ess_allDel_P1, ess_allDel_P2]

theorem ess_allDel_R1 : AllDel essR1 := by
  simp [AllDel, essR1]

theorem ess_allDel_R2 : AllDel essR2 := by
  simp [AllDel, essR2]

theorem ess_allDel_R : AllDel essR := by
  simp [AllDel, essR, ess_allDel_R1, ess_allDel_R2]

/-- The obligation-root rows all start at `Mon`/`D₁`/`D₂`, so the `→L`/`→L`
row of the witness is outside the obligation-root pairs. -/
theorem ess_not_obligationRootPair : ¬ ObligationRootPair essΓ essΔ essA essL essR := by
  rintro (h | h | h)
  · obtain ⟨φ, ψ, θ, χ, φ₁, ψ₁, θ', χ', ΓL, ΓR, ha, hE, h1L, h2L, hsubL,
      L1, L2, L3, h1R, h2R, hsubR, R1, R2, R3, hpair⟩ := h
    obtain ⟨hLnode, -⟩ := hpair
    unfold essL at hLnode
    cases hLnode
  · obtain ⟨φ, ψ, θ, χ, φ₁, ψ₁, ΓL, ΓR, ha, h1L, h2L, hsubL,
      L1, L2, L3, h1R, hsubR, R1, hpair⟩ := h
    obtain ⟨hLnode, -⟩ := hpair
    unfold essL at hLnode
    cases hLnode
  · obtain ⟨φ, ψ, θ, χ, φ₂, ψ₂, θ₂, χ₂, ΓL, ΓR, ha, h1L, h2L, hsubL,
      L1, L2, L3, h1R, h2R, hsubR, R1, R2, R3, hpair⟩ := h
    obtain ⟨hLnode, -⟩ := hpair
    unfold essL at hLnode
    cases hLnode

/-- The cut-free reduct of the witness: `→R` at `atom 1 → atom 1 ∈ essΔ`. -/
def essReduct : SDer true essΓ essΔ :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
    (Γ := essΓ) (Δ := essΔ) (Δ₁ := [])
    (by simp [essΔ]) (by simp)
    (SDer.ax (p := 1) (by simp [essΓ]) (by simp))

theorem ess_reduct_satClS : SatClS essS essReduct := by
  refine ⟨by simp [essReduct, SatCl], ?_⟩
  intro z hz
  simp only [essS, List.mem_singleton] at hz
  subst hz
  unfold essReduct
  simp only [NoCopy]
  decide

/-- **The witness row has a reduct** at the row's rank `k = 0`. -/
theorem ess_rowReduct : RowReduct essS 0 essΓ essΔ :=
  ⟨essReduct, by simp [essReduct], ess_reduct_satClS⟩

/-- **An inhabited essential failing row.**  Both premises use the cut formula
(so neither erasure applies), the discipline fails, the cut carries `SatClS`,
the row is outside the principal pair and outside the disciplined class, and the
row still has a reduct.  Hence the essential half of the reduced frontier is
inhabited and the row is not refuted there. -/
theorem ess_failing_row_essential :
    Uses essA essL ∧ Uses essA essR ∧ ¬ Avoid essS essΓ ∧
      SatClS essS essCut ∧ rank essA = 0 + 1 ∧
      ¬ PrincipalPairImpBox essA essL essR ∧
      ¬ CopyRowDisciplined essS essΓ essΔ essA essL essR ∧
      RowReduct essS 0 essΓ essΔ :=
  ⟨ess_uses_a_L, ess_uses_a_R, ess_discipline_fails, ess_satClS, ess_rank,
    ess_not_principalPair, ess_not_copyRowDisciplined, ess_rowReduct⟩

/-- **The reduced frontier's antecedent list is inhabited at the witness**, and
the row has a reduct: every hypothesis of `FrontierFailRows 0` holds at the
witness data.  The essential range of the reduced frontier is therefore
non-vacuous and the row is true there. -/
theorem ess_frontierFail_antecedents :
    ¬ (DelCut essL essR ∧ AllDel essL ∧ AllDel essR) ∧
      essA ∉ essΓ ∧ essA ∉ essΔ ∧
      ¬ PrincipalPairImpBox essA essL essR ∧
      ¬ ObligationRootPair essΓ essΔ essA essL essR ∧
      ¬ CopyRowDisciplined essS essΓ essΔ essA essL essR ∧
      Uses essA essL ∧ Uses essA essR ∧
      SatClS essS essCut ∧ scrk essL ≤ 0 ∧ scrk essR ≤ 0 ∧
      rank essA = 0 + 1 ∧ RowReduct essS 0 essΓ essΔ :=
  ⟨fun h => ess_not_delCut h.1, ess_a_not_mem_Γ, ess_a_not_mem_Δ,
    ess_not_principalPair, ess_not_obligationRootPair, ess_not_copyRowDisciplined,
    ess_uses_a_L, ess_uses_a_R, ess_satClS, ess_scrk_L, ess_scrk_R, ess_rank,
    ess_rowReduct⟩


end Scripture.Vedic.GbMDLFailRows

