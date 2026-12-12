import Scripture.Vedic.GbMDLEscapeFold
import Scripture.Vedic.GbMDLCutFold

/-!
# Layer 3 — GbMDL: the deep-use fold at the `→R` root — the essential use is
not the obstruction

`GbMDLEscapeFold` reduced the root-use `→R` row of the residual to
`DeepUseFold`: the escape fold `ImpRFold S k Γ Δ z w` at an escape principal
`z → w ∈ Δ` whose `→R` premise `R' : z :: a :: Γ ⊢ w :: Δ'` essentially uses the
cut formula `a` (`Uses a R'`).  Its §2 closed the *passive* case at the row's own
rank and §6 exhibited an inhabited deep-use instance where the fold exists, so
the case was neither vacuous nor refuted, and the rank was known not to be the
blocker.

This module re-opens the deep-use fold with the semantic side of the calculus and
finds that the essential use is **not** the obstruction either.  What remains is
exactly the component discipline `NoCopyAll S` — the requirement that the fold's
derivation avoid every formula of `S` in its explicit tails — and that
requirement is *strictly stronger than derivability*, kernel-checked below.

## What is proved

### §1. The semantic fold

* `eval_imp_false` — a false implication has a true antecedent and a false
  consequent.
* `sValid_escapeFold` — **the fold's sequent is valid, unconditionally**.  At the
  escape shape the sequent `z :: Γ ⊢ w :: Δ₁ ++ Δ'` is `SValid`: at a world where
  the cut formula `a = x → y` is true, the premise `R'` yields `w` or a member of
  `Δ' ⊆ Δ`; where `a` is false, `x` is true and `y` false, and `Q` — valid by
  `SDer.sound` — yields a member of `Δ₁`.  Only `Q`, `R'`, `a = x → y` and
  `Δ' ⊆ Δ` are consumed: no rank, no deletion hypothesis, no component.

### §2. The empty component is a theorem, at every rank

* `sder_cutfree_of_sValid` — validity gives a cut-free, saturated `SDer` of the
  same sequent, by `GbMDL.completeness`, `GbMDLSatVariant.deriv_iff` and the
  cut-free lift (`sder_liftTrue_scrk`, `sder_liftTrue_satCl`): cut rank `0`,
  `SatCl`, no `sorry`-style ingredient.
* `impRFold_nil` — **the deep-use fold at `S = []` holds at every rank**, with no
  `Uses` hypothesis at all: the fold's witness is the semantic derivation at the
  wholesale tail `Δ₁ ++ Δ'`.  The rank bound `≤ k` is free because the witness is
  cut-free.
* `DeepUseFoldNil`, `deepUseFold_nil` — the same statement in the exact
  hypothesis shape of `DeepUseFold` with the component fixed to `[]`.

So at the empty component the answer to the module's open question is **yes**:
every inhabited instance of the deep-use shape admits the fold at the row's rank.
The essential use is not what blocks the fold.

### §3. Two closed sub-cases of the general component

* `impRFold_of_mem_left` — if `a ∈ Γ`, the contexts `z :: a :: Γ` and `z :: Γ`
  have the same members, so `SDer.congr` transports `R'` to the fold's target at
  the row's own rank and with the premise's own tail `Δ'`.  This holds for every
  component `S` and **regardless of `Uses a R'`**: the left contraction of the
  cut formula is not part of the obstruction.
* `impRFold_of_escape_eq_cut` — if the escape principal *is* the cut formula
  (`z → w = a`), the fold is `impRFold_self` (`GbMDLResidualRoot`).

### §4. The exact residual and the row

* `DeepUseFoldResidual` — the deep-use fold at an escape principal, restricted to
  row data with `a ∉ Γ` and `a ∉ Δ`: the only instances the row cannot otherwise
  close (`rowReduct_of_mem_left`, `rowReduct_of_mem_right`) and the only ones the
  two congruences of §3 do not reach.
* `deepUseFoldResidual_of_deepUseFold` — `DeepUseFold` restricts to it.
* `CutFoldObligation` — the `Cut`-root obligation verbatim.
* `rootImpRRow_of_cutFold_deepUseResidual` — **the reduced row**: `RootImpRRow`
  follows from `DeepUseFoldResidual` and `CutFoldObligation` alone.  The
  `→L`-at-the-cut-formula root is discharged by
  `GbMDLCutFold.rowReduct_R_sImpL_root`, every other root by
  `GbMDLResidualRoot`, and in the `→R` root the passive case is
  `impRFold_of_notUses`, the `a ∈ Γ` case §3's congruence, the `a ∈ Δ` case
  `rowReduct_of_mem_right`, leaving only the residual.

### §5. The obstruction: `NoCopyAll S` is the whole remaining content

* `NoCopyDerivable` — a cut-free, saturated, `S`-avoiding derivation.
* `impRFold_of_noCopyDerivable` — such a derivation of the fold's target *is* the
  fold at every rank.
* `noCopyDerivable_nil` — at `S = []` it is equivalent to validity, by §2.
* `FoldTransfer`, `impRFold_of_foldTransfer`, `deepUseFoldResidual_of_foldTransfer`
  — the residual follows from the `S`-avoiding transfer at the fold's specific
  target; the bridge consumes nothing else.
* `atom0_mem_left_of_mem_right` — **atomic availability**: over the left context
  `[atom 0 → atom 1, atom 0]`, an occurrence of `atom 0` in the right context of a
  rank-zero derivation originates in the left context.
* `noCopy_atom0_of_atom1_mem` — **the `NoCopy` obstruction**: over that left
  context and an atom-or-`⊥` right context, if `atom 1` occurs on the right while
  `atom 0` does not, then *every* rank-zero derivation copies `atom 0` into some
  explicit tail.  The `→L` step that introduces `atom 1` must carry the
  antecedent `atom 0` in its premise tail.
* `not_noCopyDerivable_distinguished` — **the `S`-avoiding transfer is not a
  consequence of validity**: `[atom 0 → atom 1, atom 0] ⊢ [atom 1]` is derivable
  (`derivable_distinguished`) but has no rank-zero `NoCopyAll [atom 0]`
  derivation.

Hence at a nonempty component the residual is *not* a semantic or derivability
obligation: it is exactly the input-side tail discipline, the same phenomenon
`GbMDLInput`/`GbMDLInputSat` isolate for the general input transfer
(`fullTail_satCl_false`, `left_tail_trim_false`, `right_tail_trim_false`).
`GbMDLEscapeFold`'s rank lower bound (`escapeCut_scrk_eq`) and §2 here together
rule out the other two candidates: the rank step and the essential use.

### §6. Non-vacuity at a nonempty component

`GbMDLEscapeFold`'s deep-use instance satisfies `SatClS [atom 0] instCut`, has
`a ∉ Γ`, `a ∉ Δ`, `Uses a R'`, and admits the fold:

* `inst_satClS_atom0` — `SatClS [atom 0] instCut`;
* `inst_impRFold_atom0` — `ImpRFold [atom 0] 0 instΓ instΔ (atom 0) (atom 2)`;
* `inst_deepUseResidual_witness` — the whole residual hypothesis list plus the
  conclusion, at `S = [atom 0] ≠ []`.

So the residual is inhabited with a nonempty component, and its conclusion holds
there; it is refined, not refuted.  What it is *not* is a consequence of the row
data: §5's refuted segment shows the `NoCopyAll`-transfer it reduces to is a
genuine extra ingredient.

## What remains, exactly

1. **`DeepUseFoldResidual` is open exactly at `NoCopyAll S`.**  Its semantic side
   is a theorem (§1), its `S = []` instance is a theorem (§2), its `a ∈ Γ`
   instance is a theorem (§3), and its `a ∈ Δ` instances are closed at the row
   level (§4).  The `S`-avoiding transfer that would close it is strictly stronger
   than validity (§5) and is the input-side tail discipline, not an essential-use
   or rank phenomenon.
2. **`CutFoldObligation` remains open**, unchanged from `GbMDLCutFold`.
   `rootImpRRow_of_cutFold_deepUseResidual` keeps it as an explicit hypothesis
   and no longer needs any `→L`-at-the-cut-formula hypothesis.
3. **No counterexample.**  The residual is inhabited at a nonempty component with
   its conclusion true (§6); nothing here refutes `RootImpRRow` or
   `DeepUseFoldResidual`.  The refutation of §5 is of the *transfer premise*, not
   of the residual: a row instance whose fold target is the refuted segment is
   not constructed here, because the fold's own validity (`sValid_escapeFold`)
   forces the target to be `z :: Γ ⊢ w :: Δ₁ ++ Δ'`-shaped and valid.

**Frontier sentence.**  `ResidualCut`'s root-use `→R` row reduces exactly to the
`Cut`-root fold and to `DeepUseFoldResidual` (the deep-use fold at `a ∉ Γ`,
`a ∉ Δ`); the deep-use fold is a theorem at the empty component at every rank and
at `a ∈ Γ` for every component, so the essential use is not the obstruction: the
residual's remaining content is the `S`-avoiding tail discipline `NoCopyAll S`,
which is strictly stronger than validity and is kernel-checked to fail at a
derivable segment (`[atom 0 → atom 1, atom 0] ⊢ [atom 1]`), while the rank step is
inadequate (`escapeCut_scrk_eq`) and the case is inhabited with a nonempty
component.

## Build order

1. §1's `eval_imp_false`, then `sValid_escapeFold`.
2. §2's `sder_cutfree_of_sValid`, `impRFold_nil`, `DeepUseFoldNil`,
   `deepUseFold_nil`.
3. §3's two congruence folds.
4. §4's residual, the `CutFold` obligation, and the row theorem.
5. §5's transfer bridges, the availability lemma, the `NoCopy` obstruction, and
   the refuted segment.
6. §6's instance, in the order `SatClS`, the fold, the residual witness.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom set
is a subset of `[propext, Classical.choice, Quot.sound]`; `Classical.choice`
enters only through `GbMDL.completeness` (the semantic route) and the `by_cases`
on `Uses` in §4.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLDeepUseFold

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLEscapeFold
open Scripture.Vedic.GbMDLCutFold

/-! ## 1. The semantic fold -/

/-- If an implication is false at a world, its antecedent is true and its
consequent is false. -/
theorem eval_imp_false {n : Nat} {F : Frame n} {val : Nat → Fin n → Bool}
    {x y : Formula} {w : Fin n} (h : F.eval val (Formula.imp x y) w = false) :
    F.eval val x w = true ∧ F.eval val y w = false := by
  simp only [Frame.eval] at h
  constructor <;>
    (cases hx : F.eval val x w <;> cases hy : F.eval val y w <;> simp_all)

/-- **The semantic fold.**  At the escape shape the fold's sequent
`z :: Γ ⊢ w :: Δ₁ ++ Δ'` is valid: if the cut formula is true at a world the
premise `R'` yields `w` or a member of `Δ'`; if it is false, `Q` yields a member
of `Δ₁`.  Only `Q`, `R'`, `a = x → y` and the tail inclusion `Δ' ⊆ Δ` are used. -/
theorem sValid_escapeFold {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {Q : SDer true (x :: Γ) (y :: Δ₁)} {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (ha : a = Formula.imp x y) (hsub' : ∀ v ∈ Δ', v ∈ Δ) :
    SValid (z :: Γ) (w :: Δ₁ ++ Δ') := by
  intro n F hF val w0 hΓ
  have hΓz : F.eval val z w0 = true := hΓ z List.mem_cons_self
  have hΓ' : ∀ γ ∈ Γ, F.eval val γ w0 = true := fun γ hγ =>
    hΓ γ (List.mem_cons_of_mem z hγ)
  by_cases haT : F.eval val a w0 = true
  · have hctx : ∀ γ ∈ z :: a :: Γ, F.eval val γ w0 = true := by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact hΓz
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact haT
      · exact hΓ' γ hγ
    obtain ⟨δ, hδ, hδt⟩ := SDer.sound R' n F hF val w0 hctx
    rcases List.mem_cons.mp hδ with heq | hδ
    · exact ⟨δ, List.mem_cons.mpr (Or.inl heq), hδt⟩
    · exact ⟨δ, List.mem_cons_of_mem w (List.mem_append_right _ hδ), hδt⟩
  · have haF : F.eval val a w0 = false := by
      cases h : F.eval val a w0 with
      | true => exact absurd h haT
      | false => rfl
    have himp : F.eval val (Formula.imp x y) w0 = false := by rw [← ha]; exact haF
    obtain ⟨hxT, hyF⟩ := eval_imp_false himp
    have hctx : ∀ γ ∈ x :: Γ, F.eval val γ w0 = true := by
      intro γ hγ
      rcases List.mem_cons.mp hγ with rfl | hγ
      · exact hxT
      · exact hΓ' γ hγ
    obtain ⟨δ, hδ, hδt⟩ := SDer.sound Q n F hF val w0 hctx
    rcases List.mem_cons.mp hδ with rfl | hδ
    · rw [hδt] at hyF
      exact Bool.noConfusion hyF
    · exact ⟨δ, List.mem_cons_of_mem w (List.mem_append_left _ hδ), hδt⟩

/-! ## 2. Validity to a cut-free derivation, and the empty component -/

/-- **Validity gives a cut-free, saturated derivation** (cut rank `0`): semantic
completeness plus the cut-free lift of the saturated variant. -/
theorem sder_cutfree_of_sValid {Γ Δ : List Formula} (h : SValid Γ Δ) :
    ∃ U : SDer true Γ Δ, scrk U = 0 ∧ SatCl U := by
  have hd : GDeriv Γ Δ := GbMDL.completeness h
  obtain ⟨t⟩ := (GbMDLSatVariant.deriv_iff (c := false)).mp hd
  exact ⟨SDer.liftTrue t, sder_liftTrue_scrk t, sder_liftTrue_satCl t⟩

/-- **The fold at rank `k` for the empty component.**  At the escape shape the
fold exists at every rank, with the wholesale tail `Δ₁ ++ Δ'` and no `Uses`
hypothesis: the semantic witness of §1 is cut-free. -/
theorem impRFold_nil {k : Nat} {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y)
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS [] (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R'))) :
    ImpRFold [] k Γ Δ z w := by
  obtain ⟨-, -, -, -, -, -, -, hnaΔ⟩ := rootImpR_invariants hS
  have hΔ₁Δ : ∀ v ∈ Δ₁, v ∈ Δ := fun v hv => by
    rcases List.mem_cons.mp (hsub v hv) with heq | hin
    · exact absurd (heq ▸ hv) hnaΔ
    · exact hin
  have hsubTail : ∀ v ∈ Δ₁ ++ Δ', v ∈ Δ := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hΔ₁Δ v h
    · exact hsub' v h
  obtain ⟨U, hscrk, hsat⟩ :=
    sder_cutfree_of_sValid (sValid_escapeFold (Q := Q) (R' := R') ha hsub')
  refine ⟨Δ₁ ++ Δ', U, hsubTail, by simp, ?_, hsat, ?_⟩
  · rw [hscrk]; omega
  · intro v hv; simp at hv

/-- **The empty-component deep-use fold**, in the exact hypothesis shape of
`GbMDLEscapeFold.DeepUseFold` with the component fixed to `[]`. -/
def DeepUseFoldNil : Prop :=
  ∀ (k : Nat) {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ')),
    SatClS [] (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
    scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
    ImpRFold [] k Γ Δ z w

/-- **The deep-use fold is a theorem for the empty component, at every rank.**
The answer to `GbMDLEscapeFold`'s open question is positive here, and the
essential use is not consumed at all. -/
theorem deepUseFold_nil : DeepUseFoldNil := by
  intro k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hS hR
  exact impRFold_nil ha hS

/-! ## 3. The two closed escape sub-cases -/

/-- **The fold when the cut formula is in the fold's left context.**  The
contexts `z :: a :: Γ` and `z :: Γ` have the same members, so the premise
transports by congruence — no erasure and no use analysis.  This holds for every
component `S` and regardless of `Uses a R'`. -/
theorem impRFold_of_mem_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k)
    (hmem : a ∈ Γ) :
    ImpRFold S k Γ Δ z w := by
  obtain ⟨-, hclR, -, hnR, -, -, -, -⟩ := rootImpR_invariants hS
  have hclR' : SatCl R' := (satCl_sImpR).mp hclR
  have hav : ∀ v ∈ S, v ∉ Δ' := ((noCopyAll_sImpR_iff).mp hnR).1
  have hnR' : NoCopyAll S R' := ((noCopyAll_sImpR_iff).mp hnR).2
  have hscrk : scrk R' ≤ k := by
    rw [scrk_sImpR] at hR
    exact hR
  have hΓ : ∀ v, v ∈ (z :: a :: Γ) ↔ v ∈ (z :: Γ) := by
    intro v
    constructor
    · intro hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_of_mem z hmem
      · exact List.mem_cons_of_mem z hv
    · intro hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem z (List.mem_cons_of_mem a hv)
  refine ⟨Δ', SDer.congr R' hΓ (fun _ => Iff.rfl), hsub', hav, ?_, ?_, ?_⟩
  · rw [scrk_congr R' hΓ (fun _ => Iff.rfl)]
    exact hscrk
  · exact (satCl_congr_iff R' hΓ (fun _ => Iff.rfl)).mpr hclR'
  · intro v hv
    exact (noCopyAll_congr_iff R' hΓ (fun _ => Iff.rfl)).mpr hnR' v hv

/-- **The fold at the cut formula as escape principal** is the parent's
principal fold: rewrite `z → w = a = x → y` and apply `impRFold_self`. -/
theorem impRFold_of_escape_eq_cut {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (ha : a = Formula.imp x y) (hEq : Formula.imp z w = a) :
    ImpRFold S k Γ Δ z w := by
  have h : Formula.imp z w = Formula.imp x y := hEq.trans ha
  obtain ⟨hz, hw⟩ := Formula.imp.inj h
  subst hz
  subst hw
  exact impRFold_self hS hL

/-! ## 4. The exact residual and the reduced row -/

/-- **The essential-use residual**: the deep-use fold at an escape principal, at
row data with the cut formula in neither conclusion context — the only instances
the row cannot close by the contraction rows and the only ones §3's congruences
do not reach. -/
def DeepUseFoldResidual : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ Δ' : List Formula}
    {a x y z w : Formula} (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ')),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
    scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
    Uses a R' → a ∉ Γ → a ∉ Δ → ImpRFold S k Γ Δ z w

/-- `DeepUseFold` restricts to the residual. -/
theorem deepUseFoldResidual_of_deepUseFold (H : DeepUseFold) : DeepUseFoldResidual := by
  intro S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hS hR hU hΓmem hΔmem
  exact H S k ha hm hsub Q hm' hsub' R' hS hR hU

/-- The `Cut`-root obligation, verbatim from `rootImpRRow_of_folds`. -/
def CutFoldObligation : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sCut rfl R1 R2)) →
    scrk (SDer.sCut rfl R1 R2) ≤ k →
    CutFold S k Γ Δ c

/-- **The row follows from the deep-use residual and the `Cut` fold**, with the
`→L`-at-the-cut-formula root closed by `rowReduct_R_sImpL_root` and every closed
escape sub-case dispatched before the residual is invoked. -/
theorem rootImpRRow_of_cutFold_deepUseResidual
    (Hdeep : DeepUseFoldResidual) (Hcut : CutFoldObligation) :
    RootImpRRow := by
  intro S k Γ Δ Δ₁ a x y ha hm hsub Q R hS hL hR hrank hnd
  by_cases hmemΓ : a ∈ Γ
  · exact rowReduct_of_mem_left hS hR hmemΓ
  · cases R with
    | ax hp hq =>
        exact rowReduct_R_ax (S := S) (k := k) (ha := ha) (hp := hp) (hq := hq)
    | botL hb =>
        exact rowReduct_R_botL (S := S) (k := k) (ha := ha) (hb := hb)
    | sImpL hm' hsub' R1 R2 =>
        rcases List.mem_cons.mp hm' with heq | hin
        · exact rowReduct_R_sImpL_root (ha := ha) (hEq := heq) hS hL hR hrank
        · exact rowReduct_R_sImpL (ha := ha) hS hR (fun h => hmemΓ (h ▸ hin))
    | sImpR hm' hsub' R' =>
        by_cases hU : Uses a R'
        · by_cases hmemΔ : a ∈ Δ
          · exact rowReduct_of_mem_right hS hL (ha ▸ hmemΔ)
          · exact rowReduct_of_impRFold (hm' := hm')
              (Hdeep S k ha hm hsub Q hm' hsub' R' hS hR hU hmemΓ hmemΔ)
        · exact rowReduct_of_impRFold (hm' := hm') (impRFold_of_notUses hS hR hU)
    | sFour hm' hsub' R' => exact rowReduct_R_sFour (ha := ha) hS hR
    | sT hm' hsub' R' => exact rowReduct_R_sT (ha := ha) hS hR
    | sMon h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sMon (ha := ha) hS hR
    | sD1 h1 hsub' R' => exact rowReduct_R_sD1 (ha := ha) hS hR
    | sD2 h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sD2 (ha := ha) hS hR
    | sCut hc' R1 R2 =>
        exact rowReduct_of_cutFold (rank_le_of_scrk_sCut hR)
          (Hcut S k ha hm hsub Q R1 R2 hS hR)

/-! ## 5. The obstruction: `NoCopyAll` is the remaining ingredient -/

/-- A cut-free, saturated, `S`-avoiding derivation. -/
def NoCopyDerivable (S : List Formula) (Γ Δ : List Formula) : Prop :=
  ∃ u : SDer true Γ Δ, scrk u = 0 ∧ SatCl u ∧ NoCopyAll S u

/-- Such a derivation of the fold's target **is** the fold, at every rank. -/
theorem impRFold_of_noCopyDerivable {S : List Formula} {k : Nat}
    {Γ Δ Δ₁' : List Formula} {z w : Formula}
    (hsub : ∀ v ∈ Δ₁', v ∈ Δ) (hav : ∀ v ∈ S, v ∉ Δ₁')
    (H : NoCopyDerivable S (z :: Γ) (w :: Δ₁')) :
    ImpRFold S k Γ Δ z w := by
  obtain ⟨u, hscrk, hsat, hn⟩ := H
  exact ⟨Δ₁', u, hsub, hav, by omega, hsat, hn⟩

/-- At the empty component the `S`-avoiding derivability is exactly validity. -/
theorem noCopyDerivable_nil {Γ Δ : List Formula} (h : SValid Γ Δ) :
    NoCopyDerivable [] Γ Δ := by
  obtain ⟨u, hscrk, hsat⟩ := sder_cutfree_of_sValid h
  exact ⟨u, hscrk, hsat, fun v hv => by simp at hv⟩

/-- The `S`-avoiding transfer at the fold's own target. -/
def FoldTransfer (S : List Formula) (Γ Δ : List Formula) (z w : Formula) : Prop :=
  ∃ Δ₁' : List Formula, (∀ v ∈ Δ₁', v ∈ Δ) ∧ (∀ v ∈ S, v ∉ Δ₁') ∧
    NoCopyDerivable S (z :: Γ) (w :: Δ₁')

/-- **The residual follows from the `S`-avoiding transfer** at the fold's
specific target `z :: Γ ⊢ w :: Δ₁ ++ Δ'`: the transfer's first component is
`FoldTransfer`, its rank is zero, and at the empty component §1 supplies the
target's validity. -/
theorem deepUseFoldResidual_of_foldTransfer
    (Htr : ∀ (S : List Formula) {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
      (ha : a = Formula.imp x y) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (hsub' : ∀ v ∈ Δ', v ∈ Δ),
      FoldTransfer S Γ Δ z w) :
    DeepUseFoldResidual := by
  intro S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hS hR hU hΓmem hΔmem
  obtain ⟨Δ₁', hsubT, hav, hD⟩ := Htr (S := S) (Γ := Γ) (Δ := Δ) (Δ₁ := Δ₁) (Δ' := Δ')
    ha hsub hsub'
  exact impRFold_of_noCopyDerivable hsubT hav hD

/-- At a left context of the two-membered shape, an implication member is the
distinguished one. -/
theorem eq_distinguished_imp {Γ : List Formula} {c d : Formula}
    (hΓ : ∀ z ∈ Γ, z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1))
    (hm : Formula.imp c d ∈ Γ) : c = Formula.atom 0 ∧ d = Formula.atom 1 := by
  rcases hΓ _ hm with h | h
  · cases h
  · exact Formula.imp.inj h

/-- **Atomic availability.**  Over the distinguished left context, an occurrence
of `atom 0` in the right context originates in the left context of a rank-zero
derivation. -/
theorem atom0_mem_left_of_mem_right :
    ∀ {Γ Δ : List Formula} (u : SDer true Γ Δ)
      (hΓ : ∀ z ∈ Γ, z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1))
      (hΔ : ∀ z ∈ Δ, (∃ p, z = Formula.atom p) ∨ z = Formula.bot)
      (hscrk : scrk u = 0) (hmem : Formula.atom 0 ∈ Δ),
      Formula.atom 0 ∈ Γ := by
  intro Γ Δ u
  induction u with
  | ax hp hq =>
      intro hΓ hΔ hscrk hmem
      rcases hΓ _ hp with h | h
      · exact h ▸ hp
      · cases h
  | botL hb =>
      intro hΓ hΔ hscrk hmem
      rcases hΓ _ hb with h | h
      · cases h
      · cases h
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro hΓ hΔ hscrk hmem
      obtain ⟨hx, hy⟩ := eq_distinguished_imp hΓ hm
      subst hx
      subst hy
      have hscrk1 : scrk s1 = 0 := by
        have h := hscrk
        rw [scrk_sImpL] at h
        omega
      exact hsub _ (ih1 (fun z hz => hΓ z (hsub z hz))
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl ⟨0, rfl⟩
          · exact hΔ z hz) hscrk1 List.mem_cons_self)
  | sImpR hm hsub s ih =>
      intro hΓ hΔ hscrk hmem
      rcases hΔ _ hm with ⟨p, hp⟩ | hb
      · cases hp
      · cases hb
  | sFour hm hsub s ih =>
      intro hΓ hΔ hscrk hmem
      rcases hΔ _ hm with ⟨p, hp⟩ | hb
      · cases hp
      · cases hb
  | sT hm hsub s ih =>
      intro hΓ hΔ hscrk hmem
      rcases hΓ _ hm with h | h
      · cases h
      · cases h
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ hscrk hmem
      rcases hΓ _ h1 with h | h
      · cases h
      · cases h
  | sD1 h1 hsub s ih =>
      intro hΓ hΔ hscrk hmem
      rcases hΓ _ h1 with h | h
      · cases h
      · cases h
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ hscrk hmem
      rcases hΓ _ h1 with h | h
      · cases h
      · cases h
  | sCut hc s1 s2 ih1 ih2 =>
      intro hΓ hΔ hscrk hmem
      rename_i c
      have hrc : rank c = 0 := by
        have h := hscrk
        rw [scrk_sCut] at h
        omega
      have hc0 : c = Formula.bot ∨ ∃ p, c = Formula.atom p :=
        (rank_eq_zero_iff c).mp hrc
      have hscrk1 : scrk s1 = 0 := by
        have h := hscrk
        rw [scrk_sCut] at h
        omega
      exact ih1 hΓ (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · rcases hc0 with hb | ⟨p, hp⟩
          · exact Or.inr hb
          · exact Or.inl ⟨p, hp⟩
        · exact hΔ z hz) hscrk1 (List.mem_cons_of_mem c hmem)

/-- **The `NoCopy` obstruction.**  Over the distinguished left context and an
atom-or-`⊥` right context, if `atom 1` occurs on the right while `atom 0` does
not, then *every* rank-zero derivation copies `atom 0` into some explicit tail:
the `→L` step that introduces `atom 1` must carry the antecedent `atom 0` in its
premise tail. -/
theorem noCopy_atom0_of_atom1_mem :
    ∀ {Γ Δ : List Formula} (u : SDer true Γ Δ)
      (hΓ : ∀ z ∈ Γ, z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1))
      (hΔ : ∀ z ∈ Δ, (∃ p, z = Formula.atom p) ∨ z = Formula.bot)
      (hscrk : scrk u = 0) (hmem1 : Formula.atom 1 ∈ Δ)
      (hmem0 : Formula.atom 0 ∉ Δ),
      ¬ NoCopy (Formula.atom 0) u := by
  intro Γ Δ u
  induction u with
  | ax hp hq =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΔ _ hq with ⟨p, hp'⟩ | hb
      · rcases hΓ _ hp with h | h
        · exact hmem0 (h ▸ hq)
        · cases h
      · cases hb
  | botL hb =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΓ _ hb with h | h
      · cases h
      · cases h
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      obtain ⟨hx, hy⟩ := eq_distinguished_imp hΓ hm
      subst hx
      subst hy
      simp only [NoCopy] at hn
      obtain ⟨hna, hn1, hn2⟩ := hn
      have hscrk1 : scrk s1 = 0 := by
        have h := hscrk
        rw [scrk_sImpL] at h
        omega
      exact absurd (atom0_mem_left_of_mem_right s1
        (fun z hz => hΓ z (hsub z hz))
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl ⟨0, rfl⟩
          · exact hΔ z hz) hscrk1 List.mem_cons_self) hna
  | sImpR hm hsub s ih =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΔ _ hm with ⟨p, hp⟩ | hb
      · cases hp
      · cases hb
  | sFour hm hsub s ih =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΔ _ hm with ⟨p, hp⟩ | hb
      · cases hp
      · cases hb
  | sT hm hsub s ih =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΓ _ hm with h | h
      · cases h
      · cases h
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΓ _ h1 with h | h
      · cases h
      · cases h
  | sD1 h1 hsub s ih =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΓ _ h1 with h | h
      · cases h
      · cases h
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rcases hΓ _ h1 with h | h
      · cases h
      · cases h
  | sCut hc s1 s2 ih1 ih2 =>
      intro hΓ hΔ hscrk hmem1 hmem0 hn
      rename_i c
      obtain ⟨hn1, hn2⟩ := (noCopy_sCut_iff hc s1 s2).mp hn
      have hrc : rank c = 0 := by
        have h := hscrk
        rw [scrk_sCut] at h
        omega
      have hc0 : c = Formula.bot ∨ ∃ p, c = Formula.atom p :=
        (rank_eq_zero_iff c).mp hrc
      have hscrk1 : scrk s1 = 0 := by
        have h := hscrk
        rw [scrk_sCut] at h
        omega
      have hscrk2 : scrk s2 = 0 := by
        have h := hscrk
        rw [scrk_sCut] at h
        omega
      by_cases hc0' : c = Formula.atom 0
      · exact ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl hc0'
          · exact hΓ z hz) hΔ hscrk2 hmem1 hmem0 hn2
      · exact ih1 hΓ (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · rcases hc0 with hb | ⟨p, hp⟩
            · exact Or.inr hb
            · exact Or.inl ⟨p, hp⟩
          · exact hΔ z hz) hscrk1 (List.mem_cons_of_mem c hmem1)
          (fun hz => by
            rcases List.mem_cons.mp hz with heq | hz
            · exact hc0' heq.symm
            · exact hmem0 hz) hn1

/-- **The `S`-avoiding transfer is not a consequence of derivability.**  The
sequent `[atom 0 → atom 1, atom 0] ⊢ [atom 1]` is derivable
(`derivable_distinguished`), but no rank-zero derivation avoids `atom 0` in every
explicit tail: the `→L` step that introduces `atom 1` necessarily copies the
antecedent `atom 0` into its premise tail. -/
theorem not_noCopyDerivable_distinguished :
    ¬ NoCopyDerivable [Formula.atom 0]
      [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
      [Formula.atom 1] := by
  rintro ⟨u, hscrk, -, hn⟩
  have hΓ : ∀ z ∈ [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0],
      z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1) := by
    intro z hz
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hΔ : ∀ z ∈ [Formula.atom 1],
      (∃ p, z = Formula.atom p) ∨ z = Formula.bot := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact Or.inl ⟨1, rfl⟩
  have hmem1 : Formula.atom 1 ∈ ([Formula.atom 1] : List Formula) := by simp
  have hmem0 : Formula.atom 0 ∉ ([Formula.atom 1] : List Formula) := by simp
  exact noCopy_atom0_of_atom1_mem u hΓ hΔ hscrk hmem1 hmem0
    (hn (Formula.atom 0) (by simp))

/-- The refuted segment is derivable: `→L` at the distinguished implication over
two initial sequents, with the explicit tail `[atom 0]`.  Its validity is
therefore not in question; only the tail discipline fails. -/
theorem derivable_distinguished :
    Nonempty (SDer true [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
      [Formula.atom 1]) :=
  ⟨SDer.sImpL (x := Formula.atom 0) (y := Formula.atom 1)
    (Γ := [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0])
    (Δ := [Formula.atom 1]) (Γ₁ := [Formula.atom 0])
    (by simp) (by simp)
    (SDer.ax (p := 0) (Γ := [Formula.atom 0]) (Δ := Formula.atom 0 :: [Formula.atom 1])
      (by simp) (by simp))
    (SDer.ax (p := 1) (Γ := Formula.atom 1 :: [Formula.atom 0])
      (Δ := [Formula.atom 1]) (by simp) (by simp))⟩

/-! ## 6. Non-vacuity at a nonempty component -/

/-- `GbMDLEscapeFold`'s deep-use instance also satisfies the component
`S = [atom 0]`: every explicit tail of the cut is empty or the reflexivity
principal `atom 1 → atom 1`. -/
theorem inst_noCopyAll_atom0 :
    NoCopyAll [Formula.atom 0] GbMDLEscapeFold.instCut := by
  intro a ha
  rw [List.mem_singleton] at ha
  subst ha
  rw [GbMDLEscapeFold.instCut, noCopy_sCut_iff]
  refine ⟨?_, ?_⟩
  · rw [GbMDLEscapeFold.instL, noCopy_sImpR_iff]
    exact ⟨by simp, GbMDLEscapeFold.noCopy_instQ⟩
  · rw [GbMDLEscapeFold.instR, noCopy_sImpR_iff]
    refine ⟨?_, ?_⟩
    · simp [GbMDLEscapeFold.instΔ', GbMDLEscapeFold.instC]
    · simp [GbMDLEscapeFold.instR', GbMDLEscapeFold.instP1,
        GbMDLEscapeFold.instP2, NoCopy]

/-- `SatClS [atom 0]` of the instance's cut. -/
theorem inst_satClS_atom0 :
    SatClS [Formula.atom 0] GbMDLEscapeFold.instCut :=
  ⟨GbMDLEscapeFold.inst_satCl, inst_noCopyAll_atom0⟩

/-- **The fold exists at the instance for the nonempty component**: the initial
sequent `atom 2` at the empty tail. -/
theorem inst_impRFold_atom0 :
    ImpRFold [Formula.atom 0] 0 GbMDLEscapeFold.instΓ GbMDLEscapeFold.instΔ
      (Formula.atom 0) (Formula.atom 2) := by
  let hU : SDer true (Formula.atom 0 :: GbMDLEscapeFold.instΓ) [Formula.atom 2] :=
    SDer.ax (p := 2) (Γ := Formula.atom 0 :: GbMDLEscapeFold.instΓ)
      (Δ := [Formula.atom 2])
      (by simp [GbMDLEscapeFold.instΓ]) (by simp)
  refine ⟨[], hU, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [hU]
  · simp [hU, SatCl]
  · intro v hv
    rw [List.mem_singleton] at hv
    rw [hv]
    simp [hU, NoCopy]

/-- **The residual is inhabited with a nonempty component and the cut formula in
neither conclusion context.**  All residual hypotheses hold (`SatClS`, the rank
bound, `Uses a R'`, `a ∉ Γ`, `a ∉ Δ`) and its conclusion holds too, so the
residual is refined, not vacuous and not refuted. -/
theorem inst_deepUseResidual_witness :
    SatClS [Formula.atom 0] GbMDLEscapeFold.instCut ∧
      scrk GbMDLEscapeFold.instL ≤ 0 ∧ scrk GbMDLEscapeFold.instR ≤ 0 ∧
      rank GbMDLEscapeFold.instA = 0 + 1 ∧
      GbMDLEscapeFold.instA ∉ GbMDLEscapeFold.instΓ ∧
      GbMDLEscapeFold.instA ∉ GbMDLEscapeFold.instΔ ∧
      Formula.imp (Formula.atom 0) (Formula.atom 2) ∈ GbMDLEscapeFold.instΔ ∧
      Uses GbMDLEscapeFold.instA GbMDLEscapeFold.instR' ∧
      ImpRFold [Formula.atom 0] 0 GbMDLEscapeFold.instΓ GbMDLEscapeFold.instΔ
        (Formula.atom 0) (Formula.atom 2) :=
  ⟨inst_satClS_atom0, GbMDLEscapeFold.inst_scrk_L, GbMDLEscapeFold.inst_scrk_R,
    GbMDLEscapeFold.inst_rank,
    by simp [GbMDLEscapeFold.instA, GbMDLEscapeFold.instΓ],
    by simp [GbMDLEscapeFold.instA, GbMDLEscapeFold.instΔ, GbMDLEscapeFold.instC],
    by simp [GbMDLEscapeFold.instΔ], GbMDLEscapeFold.inst_deepUse,
    inst_impRFold_atom0⟩

end Scripture.Vedic.GbMDLDeepUseFold
