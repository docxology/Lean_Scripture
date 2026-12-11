import Scripture.Vedic.GbMDLCbB
import Scripture.Vedic.GbMDLDeepUse

/-!
# Layer 3 — GbMDL: the `→R` splice — exact scope, refutation, and the corrected residual

`GbMDLCbB.ImpRSplice` names, as *the* residual of the merged-conclusion rank step
at the right `→R` row, a reduct of the cut on `a` between `L : Γ₁ ⊢ a :: Δ₁` and
the *cut-side* premise `Q : x :: a :: Γ₂ ⊢ y :: S₀` (the `→R` premise shape with
the cut formula still in its left context) whose right context is a sub-context
of the merged conclusion `Δ₁ ++ Δ₂` and avoids the component `S`.  Three facts
about it were kernel-checked in the sibling modules:

* `GbMDLCbB.splice_sImpR_of_passive` proves the splice when `a` is **passive** in
  `Q` (the erasure of `a` from `Q`'s left context is then a derivation);
* `GbMDLCbB.permuteR_sImpR_step_of_splice` proves that *if* the splice exists it
  discharges the row;
* `GbMDLDeepUse.deep_right_sImpR_commutation_obstructed` proves that the standard
  merge-based commutant of the row loses the component (its re-fired `→R` carries
  the conjured tail `Δ₁ ++ S₀`), so the row needs a genuinely different reduct.

This module decides the residual.  **It is false as stated**: there are
instances at which every hypothesis of `ImpRSplice` holds — indeed every
hypothesis of `permuteR_sImpR_step_of_splice`, with `Q` using the cut formula
*live* — and yet no spliced premise exists.  The failure is not an artefact of
missing `→R`-node data: the trimmed premise `x :: (Γ₁ ++ Γ₂) ⊢ y :: Δ₁'` must be
a *valid* sequent, and the avoidance clause `Δ₁' ∩ S = ∅` can delete exactly the
formula of `Δ₁` that keeps `L`'s conclusion valid.  A single world falsifying the
`S`-members of the merged right context refutes the splice (§1's criterion).

The module then repairs the frontier.  The residual pins the re-fired `→R`
principal to the parent's `imp x y`; the row does not need that.  Reading the
principal off the merged conclusion context (`imp x' y' ∈ Δ₁ ++ Δ₂`) gives
`ImpRSpliceGen`, which still discharges the row (§3) and which is satisfied at
the very instance where the literal splice fails, via the leaf class
`spliceGenBody_of_top_mem`.  The passive splice of `GbMDLCbB` is recovered at
this module's general interface (`Γ₁ ≠ Γ₂`), so the two ends of the corrected
residual — passivity and the leaf classes — are theorems; the live, non-leaf
case is the exact remaining state.  §5 closes the loop on the negative side: the
refuting instance is *inside the rank step's hypothesis region* (the parent
merged cut is saturated, carries the component, and has cut rank `2 = 1 + 1`),
the step's conclusion holds at it, and the literal splice does not — so the
residual is strictly stronger than the row it was meant to name.

## What is proved

### §1. The splice conclusion and its semantic obstruction

* `SpliceBody` — the body of `ImpRSplice` at one instance, as a predicate
  (`SpliceBody S k Γ₁ Δ₁ Γ₂ Δ₂ x y`);
  `impRSplice_iff_spliceBody` — the literal residual is exactly its universal
  closure over derivations, so `¬ SpliceBody …` at one instance refutes it.
* `not_spliceBody_of_countervaluation` — **the obstruction criterion.**  If one
  world of one finite m-model satisfies the spliced left context `x :: (Γ₁ ++ Γ₂)`,
  falsifies `y`, and falsifies every formula of `Δ₁ ++ Δ₂` that is not in `S`,
  then no spliced premise exists, because `SDer.sound` forces the trimmed premise
  to hold at that world.  This is the exact price of the component's avoidance
  clause: the splice is a *validity* statement about a trimmed sequent, not a
  syntactic consequence of `NoCopyAll`.  In particular the rule-relocation
  machinery of `GbMDLInputSat` (`RelocStep`, `Discharge`) cannot supply the
  splice: relocation preserves the conclusion, hence the sequent, while the
  criterion refutes the sequent itself.
* `step_of_spliceGen` — the assembly lemma: any spliced premise at *some*
  principal of the merged right context re-fires `→R` into a same-conclusion
  reduct at cut rank `≤ k`.

### §2. The literal residual is false

* `spliceL`, `spliceQ` — the kernel terms of the counterexample:
  `a = ⊤ → ⊥` (rank `2`, always false), `S = [⊤]`, `Δ₁ = [⊤]`, `Γ₁ = Γ₂ = S₀ = []`,
  `x = atom 4`, `y = atom 2`, `Δ₂ = [atom 4 → atom 2]`.  `L : [] ⊢ (⊤→⊥), ⊤` and
  `Q : atom 4, (⊤→⊥) ⊢ atom 2`.
* `spliceQ_uses` — `Q` uses `⊤ → ⊥` **live**, as the principal of its `→L` node:
  the instance is in the live class, not in the passive class of `GbMDLCbB`.
* `spliceCounter_step_hypotheses` — the full hypothesis list of
  `permuteR_sImpR_step_of_splice` holds at the instance (`hm`, `hsubS`, both
  `scrk` bounds, both `NoCopyAll` component obligations, `SatCl Q`).
* `spliceCounter_no_splice` — no splice at the instance:
  `¬ SpliceBody [⊤] k [] [⊤] [] [atom 4 → atom 2] (atom 4) (atom 2)` for every `k`.
* `impRSplice_false` — **`¬ ImpRSplice [⊤] k` for every `k`.**  The residual of
  `GbMDLCbB` §7 and `GbMDLDeepUse` "What remains" 1 is not a theorem of the
  calculus; no proof of it can exist, and the route through
  `permuteR_sImpR_step_of_splice` is closed in this direction.

### §3. The corrected residual

* `SpliceGenBody`, `ImpRSpliceGen` — the residual with the re-fired principal read
  off the merged conclusion context (`imp x' y' ∈ Δ₁ ++ Δ₂`) instead of pinned to
  the parent's `imp x y`.  This is the weakest `→R`-shaped obligation that
  suffices, and it no longer demands a reduct of a shape the calculus cannot
  supply.
* `impRRow_of_ImpRSpliceGen` — the uniform form: `ImpRSpliceGen S` for all ranks
  discharges the `→R` row for every rank, with the row's own hypotheses.
* `spliceGenBody_of_spliceBody` — the literal splice implies the generalized one
  at any instance whose parent principal lies in the merged context, so the
  corrected residual is a genuine weakening of the refuted one.
* `spliceGenBody_of_top_mem`, `spliceGenBody_of_selfImp_mem` — **the leaf classes,
  unconditionally**: if the merged right context contains `⊤ = ⊥ → ⊥` (resp.
  `p → p` with `atom p` in the merged left context), the generalized splice holds
  with empty tail.  These are the classes in which the row is discharged without
  any passivity hypothesis.
* `spliceGenBody_counter` — the generalized splice holds at the refuted instance,
  with the re-fired principal `⊤ ∈ Δ₁`; `spliceCounter_reduct` is the resulting
  explicit reduct of the row.  Hence the literal residual is strictly stronger
  than the row: `splice → row` is `permuteR_sImpR_step_of_splice`, but
  `row → splice` fails, so the "equivalence" recorded in `GbMDLCbB` §7 is false
  in the direction `row → splice`.

### §4. The passive splice at the general interface

* `spliceBody_of_passive` — **the passive residual, proved at `ImpRSplice`'s own
  interface**: for arbitrary `Γ₁`, `Γ₂` (the sibling module's statement has the
  same context on both sides), with only data the row supplies (the parent
  `→R` node's `NoCopyAll S`, which gives the tail avoidance, plus `¬ Uses a Q`,
  `NoCopy a Q`, `SatCl Q`), the spliced premise exists with `Δ₁' = S₀`.
* `splice_of_passive_step` — consequently every passive instance of the row is
  discharged at cut rank `≤ k`.
* `spliceGenBody_of_passive` — the passive case is an instance of the corrected
  residual `ImpRSpliceGen` as well (with the parent's principal).
* `not_impRSplice_uniform` — `¬ ∀ k, ImpRSplice [⊤] k`, the uniform form of the
  refutation.

### §5. The refuted instance lies inside the rank step

* `spliceR`, `spliceCounter_rank`, `spliceCounter_parent_scrk` — the parent merged
  cut `SDer.merge spliceL spliceR` on the rank-`2` formula `⊤ → ⊥` has cut rank
  `2 = 1 + 1`.
* `spliceCounter_parent_satCl`, `spliceCounter_parent_satClS` — the parent cut is
  `SatCl` and carries the component `[⊤]`, so the instance satisfies the rank
  step's invariant at `k = 1`.
* `spliceCounter_reduct_at_rank` — the rank step's *conclusion* holds at that
  derivation: its conclusion has a reduct at cut rank `≤ 1` carrying `SatClS [⊤]`.
* `spliceCounter_inside_rank_step` — the three together with
  `¬ ImpRSplice [⊤] 1`: the refutation is not an artefact of leaving the rank
  step's hypothesis region, so the literal residual is strictly stronger than the
  `→R` row of `SatClSStep` and cannot be substituted for it.

Axiom profile (`#print axioms`, probes concatenated and deleted): all `46`
declarations are a subset of `[propext, Quot.sound]` (`39` use both, `4` only
`propext`, `3` none); no `Classical.choice`, no `sorry`/`admit`/`axiom`/
`native_decide`.  Layer: **L3**.

## What remains, exactly

Build-ordered, with the exact state of each item:

1. **The live, non-leaf case of `ImpRSpliceGen` is open.**  What is closed: the
   passive case (`spliceBody_of_passive`, every component list and both context
   shapes), the leaf-principal classes (`⊤` and `p → p`, with no hypothesis on
   `Q` at all), and — negatively — the literal residual `ImpRSplice`, which is
   *false* (`impRSplice_false`).  What is open: a component list `S`, a merged
   conclusion `Δ₁ ++ Δ₂` and a premise `Q` such that (i) `a` is used live in `Q`,
   (ii) no formula of `Δ₁ ++ Δ₂` is a principal of the two leaf classes above,
   and (iii) the trimmed premise is valid.  There the generalized splice is
   exactly the `→R` row of `SatClSStep`; no reduction is known and none is
   claimed here.
2. **The corrected residual is sufficient, not necessary.**  `ImpRSpliceGen`
   yields the row (`step_of_spliceGen`); the converse fails in principle because
   a reduct of the merged conclusion need not end in `→R` at all.  A closure of
   `SatClSStep` must therefore be a case analysis on the *reduct* (all rules),
   not merely on a re-fired `→R`.  §5 makes this strictness kernel-checked
   *inside the rank step's own hypothesis region*: at the counterexample the
   parent cut is `SatClS [⊤]` of cut rank `2 = 1 + 1`, the step's conclusion
   holds (`spliceCounter_reduct_at_rank`), and the literal splice fails.  So
   `permuteR_sImpR_step_of_splice` is a valid implication whose converse is
   refuted, and `ImpRSplice` is not an equivalent form of the row.
3. **The obstruction criterion is the tool for the negative side.**
   `not_spliceBody_of_countervaluation` turns any single counter-world into a
   refutation; §2's instance is its first use.  Any future candidate splice
   statement should be tested against it before being proposed as a residual.
4. **Downstream, nothing breaks.**  `GbMDLCbB` §8's compositions
   (`gderiv_cut_elimination_of_satClSStep`, `singleCut_of_satClSStep_and_inputSatCl`,
   `gderiv_of_satClSStep_and_inputSatCl`) take `SatClSStep` as a hypothesis and
   are untouched; what changes is the *route*: `→R` splices must go through the
   generalized form or the full reduct case matrix, and the principal cannot be
   pinned to the parent's.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLImpRSplice

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLDeepUse

/-! ## 1. The splice conclusion and its semantic obstruction -/

/-- The body of `GbMDLCbB.ImpRSplice` at one instance: the existence of a spliced
premise `U' : x :: (Γ₁ ++ Γ₂) ⊢ y :: Δ₁'` whose right context is a sub-context of
the merged conclusion `Δ₁ ++ Δ₂`, avoids the component `S`, and carries the
invariant at cut rank `≤ k`. -/
def SpliceBody (S : List Formula) (k : Nat) (Γ₁ Δ₁ Γ₂ Δ₂ : List Formula)
    (x y : Formula) : Prop :=
  ∃ (Δ₁' : List Formula) (U' : SDer true (x :: (Γ₁ ++ Γ₂)) (y :: Δ₁')),
    (∀ z ∈ Δ₁', z ∈ Δ₁ ++ Δ₂) ∧ (∀ z ∈ S, z ∉ Δ₁') ∧ scrk U' ≤ k ∧
      SatCl U' ∧ NoCopyAll S U'

/-- The literal residual is the universal closure of `SpliceBody` over the
premises and the hypotheses of `ImpRSplice`. -/
theorem impRSplice_iff_spliceBody (S : List Formula) (k : Nat) :
    ImpRSplice S k ↔
      ∀ {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula} {S₀ : List Formula}
        (L : SDer true Γ₁ (a :: Δ₁)) (Q : SDer true (x :: a :: Γ₂) (y :: S₀)),
        scrk L ≤ k → scrk Q ≤ k → NoCopyAll S L → NoCopyAll S Q →
          SpliceBody S k Γ₁ Δ₁ Γ₂ Δ₂ x y :=
  Iff.rfl

/-- **The countervaluation obstruction.**  If one world satisfies the spliced left
context, falsifies `y`, and falsifies every formula of the merged right context
`Δ₁ ++ Δ₂` outside the component `S`, then no spliced premise exists.  This
isolates the exact semantic content of the component's avoidance clause: the
trimmed premise must itself be valid, so the splice is not a syntactic
consequence of `NoCopyAll` alone. -/
theorem not_spliceBody_of_countervaluation {n : Nat} {F : Frame n} (hF : MFrame F)
    {val : Nat → Fin n → Bool} {S : List Formula} {k : Nat}
    {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {x y : Formula} (w : Fin n)
    (hx : F.eval val x w = true)
    (hΓ : ∀ z ∈ Γ₁ ++ Γ₂, F.eval val z w = true)
    (hy : F.eval val y w = false)
    (hΔ : ∀ z ∈ Δ₁ ++ Δ₂, z ∉ S → F.eval val z w = false) :
    ¬ SpliceBody S k Γ₁ Δ₁ Γ₂ Δ₂ x y := by
  rintro ⟨Δ₁', U', hsub, hav, -⟩
  have hholds : Holds F val (x :: (Γ₁ ++ Γ₂)) (y :: Δ₁') :=
    SDer.sound U' n F hF val
  obtain ⟨δ, hδ, hδt⟩ := hholds w (by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact hΓ z hz)
  rcases List.mem_cons.mp hδ with rfl | hδ
  · rw [hy] at hδt
    exact Bool.false_ne_true hδt
  · have hm : δ ∈ Δ₁ ++ Δ₂ := hsub δ hδ
    have hnS : δ ∉ S := fun hzS => hav δ hzS hδ
    rw [hΔ δ hm hnS] at hδt
    exact Bool.false_ne_true hδt

/-- **The generalized splice discharges the `→R` row.**  Re-fire `→R` at a spliced
principal `imp x' y' ∈ Δ₁ ++ Δ₂` with the spliced premise `U'`; the component
clause `Δ₁' ∩ S = ∅` is exactly `→R`'s tail law.  This lemma is neutral about
which principal is used — the literal residual fixes it, the corrected residual
of §3 does not. -/
theorem step_of_spliceGen {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {S : List Formula}
    {Δ₁' : List Formula} {x' y' : Formula}
    (hm' : Formula.imp x' y' ∈ Δ₁ ++ Δ₂) (hsub : ∀ z ∈ Δ₁', z ∈ Δ₁ ++ Δ₂)
    (hav : ∀ z ∈ S, z ∉ Δ₁')
    {U' : SDer true (x' :: (Γ₁ ++ Γ₂)) (y' :: Δ₁')}
    (hcrk : scrk U' ≤ k) (hcl : SatCl U') (hn : NoCopyAll S U') :
    ∃ t' : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
      scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' := by
  refine ⟨SDer.sImpR (x := x') (y := y') (Γ := Γ₁ ++ Γ₂) (Δ := Δ₁ ++ Δ₂)
    (Δ₁ := Δ₁') hm' hsub U', ?_, ?_, ?_⟩
  · rw [scrk_sImpR]
    exact hcrk
  · exact (satCl_sImpR).mpr hcl
  · exact (noCopyAll_sImpR_iff).mpr ⟨hav, hn⟩

/-! ## 2. The literal residual is false

The counterexample lives at cut rank `rank a = 2` (`a = ⊤ → ⊥`, always false),
with `S = [⊤]`, `Δ₁ = [⊤]`: `⊤` is the only formula that makes `L`'s conclusion
valid, and `S` forbids it in the spliced right context.  The component is
nonempty and the use is live, so neither the passive splice nor an empty
component can rescue the instance. -/

/-- The counterexample's left premise: `[] ⊢ (⊤ → ⊥), ⊤`, a `→R` on `⊤` whose
premise is `⊥`-left. -/
def spliceL : SDer true ([] : List Formula) (Formula.neg Formula.top :: [Formula.top]) :=
  SDer.sImpR (x := Formula.bot) (y := Formula.bot)
    (Γ := ([] : List Formula)) (Δ := Formula.neg Formula.top :: [Formula.top])
    (Δ₁ := ([] : List Formula))
    (by decide) (by simp)
    (SDer.botL (by simp : Formula.bot ∈ (Formula.bot :: [] : List Formula)))

/-- The counterexample's cut-side premise: `atom 4, (⊤ → ⊥) ⊢ atom 2`, a `→L` on
`⊤ → ⊥` whose second premise is `⊥`-left. -/
def spliceQ : SDer true (Formula.atom 4 :: Formula.neg Formula.top :: [])
    (Formula.atom 2 :: []) :=
  SDer.sImpL (x := Formula.top) (y := Formula.bot)
    (Γ := Formula.atom 4 :: Formula.neg Formula.top :: [])
    (Δ := Formula.atom 2 :: []) (Γ₁ := ([] : List Formula))
    (by decide) (by simp)
    (SDer.sImpR (x := Formula.bot) (y := Formula.bot)
      (Γ := ([] : List Formula)) (Δ := Formula.top :: Formula.atom 2 :: [])
      (Δ₁ := ([] : List Formula))
      (by decide) (by simp)
      (SDer.botL (by simp)))
    (SDer.botL (by simp))

theorem spliceL_scrk : scrk spliceL = 0 := by
  simp only [spliceL, scrk_sImpR, scrk_botL]

theorem spliceQ_scrk : scrk spliceQ = 0 := by
  simp only [spliceQ, scrk_sImpL, scrk_sImpR, scrk_botL, Nat.max_self]

theorem spliceL_satCl : SatCl spliceL := by
  simp [spliceL, SatCl]

theorem spliceQ_satCl : SatCl spliceQ := by
  simp [spliceQ, SatCl]

theorem spliceL_noCopyAll : NoCopyAll [Formula.top] spliceL := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  simp [spliceL, NoCopy]

theorem spliceQ_noCopyAll : NoCopyAll [Formula.top] spliceQ := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  simp [spliceQ, NoCopy]

/-- `spliceQ` uses the cut formula **live**: `⊤ → ⊥` is the principal of its
`→L` node.  Hence the counterexample is not in the passive class of
`GbMDLCbB.splice_sImpR_of_passive`. -/
theorem spliceQ_uses : Uses (Formula.neg Formula.top) spliceQ := by
  simp only [spliceQ, Uses]
  exact Or.inl rfl

/-- The one-world frame of the countervaluation: universal accessibility, empty
obligation neighbourhood. -/
def counterFrame : Frame 1 where
  R := fun _ _ => true
  eta := fun _ _ _ => false

theorem counterFrame_mFrame : MFrame counterFrame where
  refl := fun _ => rfl
  trans := fun _ _ _ _ _ => rfl
  sub := fun _ _ _ h => absurd h Bool.false_ne_true
  up := fun _ _ _ _ h => absurd h Bool.false_ne_true
  noEmpty := fun _ _ => rfl
  noCompl := fun _ _ _ h => absurd h Bool.false_ne_true

/-- The countervaluation: `atom 4` true, every other atom false. -/
def counterVal : Nat → Fin 1 → Bool := fun p _ => decide (p = 4)

theorem counterVal_four :
    counterFrame.eval counterVal (Formula.atom 4) (0 : Fin 1) = true := by
  decide

theorem counterVal_two :
    counterFrame.eval counterVal (Formula.atom 2) (0 : Fin 1) = false := by
  decide

theorem counterVal_imp_four_two :
    counterFrame.eval counterVal
      (Formula.imp (Formula.atom 4) (Formula.atom 2)) (0 : Fin 1) = false := by
  decide

theorem counterVal_top :
    counterFrame.eval counterVal Formula.top (0 : Fin 1) = true := by
  decide

theorem spliceCounter_no_splice (k : Nat) :
    ¬ SpliceBody [Formula.top] k ([] : List Formula) [Formula.top]
        ([] : List Formula) [Formula.imp (Formula.atom 4) (Formula.atom 2)]
        (Formula.atom 4) (Formula.atom 2) := by
  refine not_spliceBody_of_countervaluation (F := counterFrame) counterFrame_mFrame
    (val := counterVal) (S := [Formula.top]) (w := (0 : Fin 1)) ?_ ?_ ?_ ?_
  · exact counterVal_four
  · intro z hz
    simp at hz
  · exact counterVal_two
  · intro z hz hzS
    rcases List.mem_append.mp hz with hz | hz
    · have hzt : z = Formula.top := by simpa using hz
      subst hzt
      exact absurd (by simp : Formula.top ∈ [Formula.top]) hzS
    · have hzt : z = Formula.imp (Formula.atom 4) (Formula.atom 2) := by
        simpa using hz
      rw [hzt]
      exact counterVal_imp_four_two

/-- **The literal residual is false.**  For every cut rank `k`,
`ImpRSplice [⊤] k` fails: the counterexample satisfies all of its hypotheses
(`scrk` bounds at `0`, both `NoCopyAll` component obligations, `SatCl` on `Q`). -/
theorem impRSplice_false (k : Nat) : ¬ ImpRSplice [Formula.top] k := by
  intro H
  have hb : SpliceBody [Formula.top] k ([] : List Formula) [Formula.top]
      ([] : List Formula) [Formula.imp (Formula.atom 4) (Formula.atom 2)]
      (Formula.atom 4) (Formula.atom 2) :=
    (impRSplice_iff_spliceBody [Formula.top] k).mp H spliceL spliceQ
      (by rw [spliceL_scrk]; omega) (by rw [spliceQ_scrk]; omega)
      spliceL_noCopyAll spliceQ_noCopyAll
  exact spliceCounter_no_splice k hb

/-- The counterexample instance is inside the hypothesis list of
`GbMDLCbB.permuteR_sImpR_step_of_splice` at rank `k = 1` (where the parent cut
formula `⊤ → ⊥` has rank `2 = k + 1`): the `→R` principal membership, its tail
inclusion, both `scrk` bounds, both `NoCopyAll` component obligations, and
`SatCl Q`. -/
theorem spliceCounter_step_hypotheses :
    Formula.imp (Formula.atom 4) (Formula.atom 2) ∈
        [Formula.imp (Formula.atom 4) (Formula.atom 2)] ∧
      (∀ z ∈ ([] : List Formula),
        z ∈ [Formula.imp (Formula.atom 4) (Formula.atom 2)]) ∧
      scrk spliceL ≤ 1 ∧ scrk spliceQ ≤ 1 ∧
      NoCopyAll [Formula.top] spliceL ∧ NoCopyAll [Formula.top] spliceQ ∧
      SatCl spliceQ := by
  exact ⟨by simp, by simp, by simp [spliceL_scrk], by simp [spliceQ_scrk],
    spliceL_noCopyAll, spliceQ_noCopyAll, spliceQ_satCl⟩

/-! ## 3. The corrected residual -/

/-- The generalized splice body: the same data as `SpliceBody`, but the re-fired
`→R` principal is *some* implication of the merged right context `Δ₁ ++ Δ₂`,
not necessarily the parent's `imp x y`. -/
def SpliceGenBody (S : List Formula) (k : Nat) (Γ₁ Δ₁ Γ₂ Δ₂ : List Formula) : Prop :=
  ∃ (Δ₁' : List Formula) (x' y' : Formula)
    (U' : SDer true (x' :: (Γ₁ ++ Γ₂)) (y' :: Δ₁')),
    Formula.imp x' y' ∈ Δ₁ ++ Δ₂ ∧ (∀ z ∈ Δ₁', z ∈ Δ₁ ++ Δ₂) ∧
      (∀ z ∈ S, z ∉ Δ₁') ∧ scrk U' ≤ k ∧ SatCl U' ∧ NoCopyAll S U'

/-- **The corrected residual.**  The re-fired principal is read off the merged
conclusion context.  This is the weakest `→R`-shaped obligation that suffices for
the row (see `step_of_spliceGen`), and it is not refuted by §2's counterexample. -/
def ImpRSpliceGen (S : List Formula) (k : Nat) : Prop :=
  ∀ {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula} {S₀ : List Formula}
    (L : SDer true Γ₁ (a :: Δ₁)) (Q : SDer true (x :: a :: Γ₂) (y :: S₀))
    (_hL : scrk L ≤ k) (_hQ : scrk Q ≤ k) (_hnL : NoCopyAll S L)
    (_hnQ : NoCopyAll S Q),
    SpliceGenBody S k Γ₁ Δ₁ Γ₂ Δ₂

/-- **The uniform form**: `ImpRSpliceGen` at every rank discharges the `→R` row of
the merged-conclusion rank step for every component list and every rank, with the
row's own hypotheses (`SatCl Q`, the `→R` principal membership `hm`, the tail
inclusion `hsubS`). -/
theorem impRRow_of_ImpRSpliceGen {S : List Formula} (H : ∀ k, ImpRSpliceGen S k) :
    ∀ k {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula} {S₀ : List Formula}
      (L : SDer true Γ₁ (a :: Δ₁)) (Q : SDer true (x :: a :: Γ₂) (y :: S₀)),
      scrk L ≤ k → scrk Q ≤ k → NoCopyAll S L → NoCopyAll S Q →
        ∃ t' : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
          scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' := by
  intro k Γ₁ Δ₁ Γ₂ Δ₂ a x y S₀ L Q hL hQ hnL hnQ
  obtain ⟨Δ₁', x', y', U', hm', hsub, hav, hcrk, hcl, hn⟩ := H k L Q hL hQ hnL hnQ
  exact step_of_spliceGen hm' hsub hav hcrk hcl hn

/-- **The literal splice implies the generalized one** at any instance whose
`→R` principal lies in the merged right context: the corrected residual is a
genuine weakening of the refuted statement. -/
theorem spliceGenBody_of_spliceBody {S : List Formula} {k : Nat}
    {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ₁ ++ Δ₂) (h : SpliceBody S k Γ₁ Δ₁ Γ₂ Δ₂ x y) :
    SpliceGenBody S k Γ₁ Δ₁ Γ₂ Δ₂ := by
  obtain ⟨Δ₁', U', hsub, hav, hcrk, hcl, hn⟩ := h
  exact ⟨Δ₁', x, y, U', hm, hsub, hav, hcrk, hcl, hn⟩

/-- **The leaf class `⊤`.**  If the merged right context contains `⊤ = ⊥ → ⊥`, the
generalized splice holds *unconditionally*, with empty tail and the re-fired
principal `⊤`: the `→R` premise at principal `⊤` is the `⊥`-left leaf, which
carries every component and every cut rank. -/
theorem spliceGenBody_of_top_mem {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {S : List Formula} (hm : Formula.top ∈ Δ₁ ++ Δ₂) :
    SpliceGenBody S k Γ₁ Δ₁ Γ₂ Δ₂ := by
  refine ⟨[], Formula.bot, Formula.bot,
    SDer.botL (by simp), hm, by simp, by simp, by simp, ?_, ?_⟩
  · simp only [SatCl]
  · intro z hz
    simp only [NoCopy]

/-- **The leaf class `p → p`.**  If the merged right context contains `atom p →
atom p` and `atom p` occurs in the merged left context, the generalized splice
holds unconditionally, with empty tail: the `→R` premise at principal `atom p →
atom p` is the initial sequent. -/
theorem spliceGenBody_of_selfImp_mem {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {S : List Formula} {p : Nat}
    (hm : Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ₁ ++ Δ₂)
    (hp : Formula.atom p ∈ Γ₁ ++ Γ₂) :
    SpliceGenBody S k Γ₁ Δ₁ Γ₂ Δ₂ := by
  refine ⟨[], Formula.atom p, Formula.atom p,
    SDer.ax (List.mem_cons_of_mem _ hp) List.mem_cons_self, hm,
    by simp, by simp, by simp, ?_, ?_⟩
  · simp only [SatCl]
  · intro z hz
    simp only [NoCopy]

/-- **The generalized splice holds at the refuted instance**, with the re-fired
principal `⊤ ∈ Δ₁` (not the parent's `atom 4 → atom 2`).  Together with
`impRSplice_false` this pins the difference between the literal and the corrected
residual. -/
theorem spliceGenBody_counter (k : Nat) :
    SpliceGenBody [Formula.top] k ([] : List Formula) [Formula.top]
      ([] : List Formula) [Formula.imp (Formula.atom 4) (Formula.atom 2)] :=
  spliceGenBody_of_top_mem (by simp)

/-- **The row is discharged at the refuted instance.**  An explicit reduct of the
merged conclusion `[] ⊢ ⊤, (atom 4 → atom 2)` at cut rank `0`, carrying `SatCl`
and the component `[⊤]` — obtained from the generalized splice at the principal
`⊤ ∈ Δ₁`, not from the parent's `→R`.  Hence the literal residual is strictly
stronger than the row. -/
theorem spliceCounter_reduct :
    ∃ t' : SDer true (([] : List Formula) ++ ([] : List Formula))
        ([Formula.top] ++ [Formula.imp (Formula.atom 4) (Formula.atom 2)]),
      scrk t' ≤ 0 ∧ SatCl t' ∧ NoCopyAll [Formula.top] t' := by
  refine ⟨SDer.sImpR (x := Formula.bot) (y := Formula.bot)
    (Γ := ([] : List Formula))
    (Δ := [Formula.top] ++ [Formula.imp (Formula.atom 4) (Formula.atom 2)])
    (Δ₁ := [Formula.imp (Formula.atom 4) (Formula.atom 2)])
    (by decide) (by simp)
    (SDer.botL (by simp : Formula.bot ∈ (Formula.bot :: [] : List Formula))),
    ?_, ?_, ?_⟩
  · simp
  · simp only [SatCl]
  · intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    simp only [NoCopy]
    exact ⟨by decide, trivial⟩

/-! ## 4. The passive splice at the general interface -/

/-- **The passive splice at `ImpRSplice`'s own interface.**  When the cut formula
is passive in the cut-side premise (`¬ Uses a Q`), the erasure of `GbMDLCbB` gives
the spliced premise at the *unchanged* right context `S₀`; the only data the row
supplies beyond passivity are `NoCopy a Q` (from the parent cut's `SatCl`) and
the parent `→R` node's component (`NoCopyAll S`), which yields the tail avoidance
`S ∩ S₀ = ∅`.  The left premise `L` is untouched, and `Δ₁' = S₀ ⊆ Δ₂ ⊆ Δ₁ ++ Δ₂`
covers arbitrary `Γ₁ ≠ Γ₂`. -/
theorem spliceBody_of_passive {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula}
    {S₀ S : List Formula} (L : SDer true Γ₁ (a :: Δ₁))
    (Q : SDer true (x :: a :: Γ₂) (y :: S₀))
    (_hL : scrk L ≤ k) (hQ : scrk Q ≤ k) (_hnL : NoCopyAll S L)
    (hm : Formula.imp x y ∈ Δ₂) (hsubS : ∀ z ∈ S₀, z ∈ Δ₂)
    (hnR : NoCopyAll S (SDer.sImpR hm hsubS Q))
    (hnot : ¬ Uses a Q) (hncQ : NoCopy a Q) (hclQ : SatCl Q) :
    SpliceBody S k Γ₁ Δ₁ Γ₂ Δ₂ x y := by
  have havS₀ : ∀ z ∈ S, z ∉ S₀ := tail_avoids_sImpR hnR
  have hnSQ : NoCopyAll S Q :=
    ((noCopyAll_sImpR_iff (P := Q) (hm := hm) (hsub := hsubS) (A := S)).mp hnR).2
  have hsw : ∀ z, z ∈ x :: a :: Γ₂ ↔ z ∈ a :: (x :: Γ₂) :=
    fun z => mem_cons_swap x a Γ₂ z
  have hnSQc : NoCopyAll S (SDer.congr Q hsw (fun _ => Iff.rfl)) :=
    noCopyAll_congr Q hnSQ hsw (fun _ => Iff.rfl)
  obtain ⟨Q', hQ's, hQ'c, hQ'n⟩ :=
    erase_left (SDer.congr Q hsw (fun _ => Iff.rfl))
      (fun h => hnot ((uses_congr_iff Q hsw (fun _ => Iff.rfl)).mp h))
      (NoCopy_congr Q hncQ hsw (fun _ => Iff.rfl))
      ((satCl_congr_iff Q hsw (fun _ => Iff.rfl)).mpr hclQ)
  have hmono : ∀ z, z ∈ x :: Γ₂ → z ∈ x :: (Γ₁ ++ Γ₂) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hz)
  refine ⟨S₀, SDer.mono Q' hmono (fun z hz => hz), ?_, havS₀, ?_, ?_, ?_⟩
  · intro z hz
    exact List.mem_append_right _ (hsubS z hz)
  · rw [scrk_mono, hQ's, scrk_congr]
    exact hQ
  · exact satCl_mono Q' hQ'c hmono (fun z hz => hz)
  · exact noCopyAll_mono Q' (fun z hz => hQ'n z (hnSQc z hz)) hmono (fun z hz => hz)

/-- **The passive instance of the `→R` row is discharged.**  With `L`, `Q`,
`Δ₂`, `S₀` as in `permuteR_sImpR_step_of_splice` and passivity of `a` in `Q`, the
merged conclusion has a reduct at cut rank `≤ k` carrying `SatCl` and `S`. -/
theorem splice_of_passive_step {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula}
    {S₀ S : List Formula} (L : SDer true Γ₁ (a :: Δ₁))
    (Q : SDer true (x :: a :: Γ₂) (y :: S₀))
    (hm : Formula.imp x y ∈ Δ₂) (hsubS : ∀ z ∈ S₀, z ∈ Δ₂)
    (hnR : NoCopyAll S (SDer.sImpR hm hsubS Q))
    (hnot : ¬ Uses a Q) (hncQ : NoCopy a Q) (hclQ : SatCl Q)
    (hL : scrk L ≤ k) (hQ : scrk Q ≤ k) (hnL : NoCopyAll S L) :
    ∃ t' : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
      scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨Δ₁', U', hsub, hav, hcrk, hcl, hn⟩ :=
    spliceBody_of_passive L Q hL hQ hnL hm hsubS hnR hnot hncQ hclQ
  exact step_of_spliceGen (List.mem_append_right _ hm) hsub hav hcrk hcl hn

/-- **The passive case of the corrected residual.**  With `x' = x`, `y' = y` and
`Δ₁' = S₀`, the passive splice of §4 is an instance of `SpliceGenBody` — so the
corrected residual holds wherever the sibling module's splice holds. -/
theorem spliceGenBody_of_passive {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {a x y : Formula} {S₀ S : List Formula}
    (L : SDer true Γ₁ (a :: Δ₁)) (Q : SDer true (x :: a :: Γ₂) (y :: S₀))
    (hm : Formula.imp x y ∈ Δ₂) (hsubS : ∀ z ∈ S₀, z ∈ Δ₂)
    (hnR : NoCopyAll S (SDer.sImpR hm hsubS Q))
    (hnot : ¬ Uses a Q) (hncQ : NoCopy a Q) (hclQ : SatCl Q)
    (hL : scrk L ≤ k) (hQ : scrk Q ≤ k) (hnL : NoCopyAll S L) :
    SpliceGenBody S k Γ₁ Δ₁ Γ₂ Δ₂ := by
  obtain ⟨Δ₁', U', hsub, hav, hcrk, hcl, hn⟩ :=
    spliceBody_of_passive L Q hL hQ hnL hm hsubS hnR hnot hncQ hclQ
  exact ⟨Δ₁', x, y, U', List.mem_append_right _ hm, hsub, hav, hcrk, hcl, hn⟩

/-- The uniform form of `impRSplice_false`: the literal residual fails for the
component list `[⊤]` at some rank, hence not for all ranks. -/
theorem not_impRSplice_uniform : ¬ ∀ k, ImpRSplice [Formula.top] k :=
  fun H => impRSplice_false 0 (H 0)

/-! ## 5. The refuted instance lies inside the rank step

The counterexample is not an artefact of leaving the step's hypothesis region:
the parent merged cut on `⊤ → ⊥` is `SatCl`, carries the component `[⊤]`, and has
cut rank `2 = 1 + 1` (the rank step's own rank hypothesis at `k = 1`).  The step's
conclusion is satisfied at that derivation (§3's reduct at cut rank `0`), while
the literal splice is not (§2).  Hence `ImpRSplice` is strictly stronger than
`SatClSStep` at the `→R` row and cannot be substituted for it. -/

/-- The counterexample's right premise of the parent cut: `→R` on
`atom 4 → atom 2` over `spliceQ`, at the cut formula's own context. -/
def spliceR : SDer true (Formula.neg Formula.top :: ([] : List Formula))
    [Formula.imp (Formula.atom 4) (Formula.atom 2)] :=
  SDer.sImpR (x := Formula.atom 4) (y := Formula.atom 2)
    (Γ := Formula.neg Formula.top :: ([] : List Formula))
    (Δ := [Formula.imp (Formula.atom 4) (Formula.atom 2)])
    (Δ₁ := ([] : List Formula)) (by simp) (by simp) spliceQ

theorem spliceR_scrk : scrk spliceR = 0 := by
  simp only [spliceR, scrk_sImpR, spliceQ_scrk]

theorem spliceR_satCl : SatCl spliceR := by
  simp [spliceR, SatCl, spliceQ_satCl]

theorem spliceR_noCopyAll : NoCopyAll [Formula.top] spliceR := by
  rw [spliceR, noCopyAll_sImpR_iff]
  exact ⟨by simp, spliceQ_noCopyAll⟩

/-- The cut formula `⊤ → ⊥` has rank `2`, so the parent cut is a rank-`(1+1)`
instance of the rank step. -/
theorem spliceCounter_rank : rank (Formula.neg Formula.top) = 2 := by
  simp [Formula.neg, Formula.top, rank_imp, rank_bot]

theorem spliceCounter_parent_scrk : scrk (SDer.merge spliceL spliceR) = 2 := by
  rw [scrk_merge, spliceL_scrk, spliceR_scrk, spliceCounter_rank]
  simp

theorem spliceCounter_parent_satCl : SatCl (SDer.merge spliceL spliceR) := by
  rw [satCl_merge_iff]
  refine ⟨?_, spliceL_satCl, spliceR_satCl⟩
  intro b hb
  exact ⟨by simp [spliceL, NoCopy], by simp [spliceR, spliceQ, NoCopy]⟩

theorem spliceCounter_parent_satClS :
    SatClS [Formula.top] (SDer.merge spliceL spliceR) :=
  ⟨spliceCounter_parent_satCl,
    (noCopyAll_merge_iff spliceL spliceR).mpr ⟨spliceL_noCopyAll, spliceR_noCopyAll⟩⟩

theorem spliceCounter_parent_scrk_le :
    scrk (SDer.merge spliceL spliceR) ≤ 1 + 1 := by
  rw [spliceCounter_parent_scrk]
  omega

/-- The step's conclusion at the counterexample's parent derivation: a reduct of
the same conclusion at cut rank `≤ 1` carrying the pair. -/
theorem spliceCounter_reduct_at_rank :
    ∃ t' : SDer true (([] : List Formula) ++ ([] : List Formula))
        ([Formula.top] ++ [Formula.imp (Formula.atom 4) (Formula.atom 2)]),
      scrk t' ≤ 1 ∧ SatClS [Formula.top] t' := by
  obtain ⟨t', hcrk, hcl, hn⟩ := spliceCounter_reduct
  exact ⟨t', by omega, hcl, hn⟩

/-- **The refuted instance is inside the rank step.**  The parent merged cut is
`SatClS [⊤]` and has cut rank `2 = 1 + 1`; the step's conclusion holds at it; and
the splice that `ImpRSplice` demands does not. -/
theorem spliceCounter_inside_rank_step :
    SatClS [Formula.top] (SDer.merge spliceL spliceR) ∧
      scrk (SDer.merge spliceL spliceR) ≤ 1 + 1 ∧
      (∃ t' : SDer true (([] : List Formula) ++ ([] : List Formula))
          ([Formula.top] ++ [Formula.imp (Formula.atom 4) (Formula.atom 2)]),
        scrk t' ≤ 1 ∧ SatClS [Formula.top] t') ∧
      ¬ ImpRSplice [Formula.top] 1 :=
  ⟨spliceCounter_parent_satClS, spliceCounter_parent_scrk_le,
    spliceCounter_reduct_at_rank, impRSplice_false 1⟩

end Scripture.Vedic.GbMDLImpRSplice
