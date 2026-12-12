import Scripture.Vedic.GbMDLEssentialRoot
import Scripture.Vedic.GbMDLTargetRank

/-!
# Layer 3 — GbMDL: the deep-use escape fold under the branch discipline

`GbMDLEssentialRoot` decided the `→L`-root shape of the `Cut`-root obligation in
branch terms: the fold premise at rank `k` is exactly its two branch sequents
`x :: Γ ⊢ y :: c :: Δ` and `x :: c :: Γ ⊢ y :: Δ`, and the branch-to-premise
construction cuts only the *components* `x` and `y` of the cut formula
`a = x → y`, whose ranks are `≤ k`.  `GbMDLEscapeFold`/`GbMDLDeepUseFold`
reduced the root-use `→R` row to `DeepUseFoldResidual`, and `GbMDLTargetRank`
pinned the latter to the rank-parameterized target transfer whose drop follows
from `SatClSStep`.  This module dualizes the branch discipline to the `→R`-root
deep-use shape and decides the root half of the residual.

## What is proved

### §1. The dual branch obligation — and why it is *free* at the `→R` root

* `EscapeBranch S k Γ Δ a z w` — the mirror of
  `GbMDLEssentialRoot.LeftBranch` at the escape fold: a derivation
  `z :: a :: Γ ⊢ w :: Δ'` with `Δ' ⊆ Δ` avoiding `S`, cut rank `≤ k`,
  saturated, avoiding `sub a` and `S` in every explicit tail.  The `sub a`
  clause mirrors `LeftBranch`'s `sub a` clause: it is exactly what the row's cut
  on `a` (respectively the cuts on `x`, `y`) demands of the branch.
* `escapeBranch_of_row` — **the branch is the row's own premise, hence free**:
  unlike `GbMDLEssentialRoot.leftBranch_of_off_sub` (which needs the off-`sub a`
  `Q`-tail closure), the `→R`-root branch is discharged by
  `rootImpR_invariants` alone.  Its sequent is a *super-context* of the fold's
  target, exactly as `LeftBranch`'s was a super-context of the fold premise.

### §2. The branch construction closes every root-use shape at the row's rank

The mirror of `foldLeft_of_leftBranch` *fails* at the `→R` root as a
same-rank construction from the branch alone: the only uniform cut that recovers
the fold from the branch is the cut on `a` itself, of rank `k + 1`
(`GbMDLResidualRoot.escapeReduct_at_succ`, `GbMDLEscapeFold.escapeCut_scrk_eq`).
The polarity is inverted: at the `→L` root the retained premises `A`, `B` supply
`x` on the *right* and `y` on the *left*, which is exactly the branch sequent
`x :: Γ ⊢ y :: c :: Δ`, so `leftBranch_of_foldLeft_closed`'s construction cuts
only `x`, `y`; at the `→R` branch the retained premise `Q` supplies `x` on the
*left* and `y` on the *right*, the opposite sides, so the branch sequent
`z :: a :: Γ ⊢ w :: Δ'` cannot be cut down to the fold's target without cutting
`a`.  But at the shapes where `a` is used at the *root* of the branch, the branch
discipline decomposes the cut on `a` exactly as `GbMDLCutFold.rowReduct_R_sImpL_root`
decomposes the row:

* `impRFold_of_sImpL_root` — if the branch roots at `→L` at `a` (premises
  `Γ₁ ⊢ x :: w :: Δ'` and `y :: Γ₁ ⊢ w :: Δ'`), the fold exists at rank `k` by
  weakening `Q` to `x :: z :: Γ ⊢ y :: w :: (Δ₁ ++ Δ')` and cutting on `y`
  and then on `x`.  Every cut formula is a component of `a`, so its rank is
  `≤ k`; the branch construction is rank-inadequate only at the *single* cut on
  `a`, which this shape avoids.
* `impRFold_of_sImpR_root` — if the branch roots at `→R` at `a`, then
  `a ∉ Δ` forces `w = a`, and the fold's target `z :: Γ ⊢ a :: Δ₁++Δ'` is the
  `→R` node at `a` over the (weakened) `Q` — no cut at all.
* `impRFold_of_usesRoot` — the case matrix: `UsesRoot a R'` (with
  `a = x → y` and `a ∉ Δ`) always yields the fold at rank `k`.

### §3. The exact residual: strictly deep use

`DeepUse a R'` is `Uses a R' ∧ ¬ UsesRoot a R'` (`GbMDLDeepUse.deepUse_iff`).

* `RankedStrictDeepFoldResidual` — `DeepUseFoldResidual` restricted to
  strictly-deep uses and carrying the row's data (the left premise's rank bound,
  the rank equation `rank a = k + 1`, and the two conclusion-context exclusions);
  the equation is what bounds the component cuts of §2.
* `RankedDeepUseFoldResidual`, `rankedDeepUseFoldResidual_of_deepUseFoldResidual`
  — the ranked deep-use residual, and the unranked residual carries it.
* `rankedDeepUseFoldResidual_iff_rankedStrict` — **the exact reduction**: the
  ranked deep-use residual is *exactly* its strictly-deep part, because the
  passive case is `impRFold_of_notUses` and the root-use case is §2.
* `strictDeep_of_deepUseFoldResidual` — so `DeepUseFoldResidual` implies the
  strictly-deep ranked residual.
* `rankedStrictDeep_of_rankZeroOnInhabited` — and the `GbMDLTargetRank`
  rank-zero target transfer on inhabited shapes implies it too (no rank drop).
* `rootImpRRow_of_cutFold_rankedStrict` — the row follows from the strictly-deep
  ranked residual and the `Cut`-root obligation.  This is the roadmap row: the
  `→R` root now rests on deep use only.

### §4. The TargetRank unconditional fragment, dualized into the residual

* `impRFold_of_avoid_univ` — **an unconditional residual sub-case**: whenever the
  component avoids the fold target's subformula universe
  `univ (z :: Γ) (w :: (Δ₁ ++ Δ'))`, the fold exists at every rank, by
  `GbMDLDeepUseFold.sValid_escapeFold` plus the cut-free preservation law
  `GbMDLTargetRank.foldTargetTransfer_zero_of_avoid_univ`.  This strictly
  extends the known empty-component fragment (any component disjoint from the
  target universe qualifies).
* `exists_mem_univ_of_not_impRFold` — hence every failure of the fold at a row
  instance must have its component meet the target universe.  So the residual's
  remaining content is the *intersection* of `S` with that universe — and, by
  §3, a strictly-deep use of `a`.

### §5. Non-vacuity

* `inst_impRFold_via_sImpL_root` — `GbMDLEscapeFold`'s §6 instance (whose
  premise is `→L` at the cut formula, at the nonempty component `[atom 0]`) is
  re-derived through `impRFold_of_sImpL_root` from its branch data, so §2's
  theorem is not vacuous and subsumes the module's direct witness.  Note that
  this instance is itself a *root-use* instance, so it lies in §2's now-closed
  part: the strictly-deep residual's non-vacuity is **not** established here.

## What remains, exactly

1. **The strictly-deep ranked residual** `RankedStrictDeepFoldResidual`: the
   branch's use of `a` is not at its root, so the §2 decomposition does not
   apply; the erasure needs `¬ Uses a R'`, which fails; the only uniform
   remaining construction is the cut on `a` of rank `k + 1`, outside the row's
   discipline.  No counterexample and no construction is known at this shape.
   It is implied by `DeepUseFoldResidual`
   (`strictDeep_of_deepUseFoldResidual`) and by `RankZeroOnInhabited`
   (`rankedStrictDeep_of_rankZeroOnInhabited`); the converse implications are
   not available, since the ranked residual carries hypotheses the unranked one
   omits.  The library's only exhibited inhabited row instance at the `→R` root
   (`GbMDLEscapeFold`'s §6 instance) is a root-use instance, hence closed by §2;
   **no inhabited strictly-deep instance is exhibited here**, so the reduction
   narrows the residual without deciding its new surface's non-vacuity.
2. **`CutFoldObligation`** (the `Cut` root) is unchanged; by
   `GbMDLEssentialRoot` its `→L`-root shape is exactly its two branch
   obligations, and `rootImpRRow_of_cutFold_rankedStrict` keeps it as an explicit
   hypothesis.
3. **No refutation**: §1's branch is free, §2's root shapes are theorems, §4's
   avoid-universe fragment is a theorem, and §5's instance is closed; nothing
   here refutes `RootImpRRow` or the residual.

**Frontier sentence.**  The dual branch obligation at the `→R`-root deep-use
shape is the row's own premise (`EscapeBranch`, `escapeBranch_of_row`), free but
rank-inadequate: the uniform branch-to-fold construction is the cut on `a`
itself, of rank exactly `k + 1`, and the polarity of `Q` (x left, y right) is
opposite to the `→L`-root branch sequent (x right, y left), so
`leftBranch_of_foldLeft_closed`-style transport is unavailable; the root-use
shapes are nevertheless theorems at the row's rank `k`
(`impRFold_of_sImpL_root` by the component cuts `cut R1 (cut Q R2)`,
`impRFold_of_sImpR_root` by the `→R` node at `a`, packaged as
`impRFold_of_usesRoot`), so the *ranked* deep-use residual is exactly its
strictly-deep part (`rankedDeepUseFoldResidual_iff_rankedStrict`), the unranked
one implies it, and the row follows from that part and the `Cut`-root obligation
(`rootImpRRow_of_cutFold_rankedStrict`), equivalently from the rank-zero target
transfer (`rootImpRRow_of_rankZeroOnInhabited`) or from the library's two open
inputs (`rootImpRRow_of_satClSStep_of_inputSatCl`); unconditionally the residual
is a theorem whenever `S` avoids the target universe (`impRFold_of_avoid_univ`),
so every failure must meet that universe (`exists_mem_univ_of_not_impRFold`),
and the root-use theorem is non-vacuous at the inhabited instance
(`inst_impRFold_via_sImpL_root`).

## Build order

1. §1's `EscapeBranch`, `escapeBranch_of_row`.
2. §2's `impRFold_of_sImpL_root`, `impRFold_of_sImpR_root`,
   `impRFold_of_usesRoot`.
3. §3's `RankedStrictDeepFoldResidual`, the two residuals, the two bridges, the
   equivalence, and the row theorem.
4. §4's avoid-universe fold and its failure localisation.
5. §5's instance.
6. §6's two roadmap compositions.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLDeepBranch

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLEscapeFold
open Scripture.Vedic.GbMDLDeepUseFold
open Scripture.Vedic.GbMDLDeepUseTransfer
open Scripture.Vedic.GbMDLTargetRank
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLInputSat

/-! ## 1. The dual branch obligation -/

/-- The **escape branch** of the `→R`-root deep-use shape: the mirror of
`GbMDLEssentialRoot.LeftBranch` at the escape fold `ImpRFold S k Γ Δ z w`.  Its
sequent `z :: a :: Γ ⊢ w :: Δ'` is the row's premise `R'`, i.e. a super-context
of the fold's target `z :: Γ ⊢ w :: Δ₁'`, exactly as `LeftBranch`'s sequent is a
super-context of the `→L` fold premise.  The closure over `sub a` mirrors
`LeftBranch`'s: it is what the cut on `a` demands of the branch. -/
def EscapeBranch (S : List Formula) (k : Nat) (Γ Δ : List Formula) (a z w : Formula) :
    Prop :=
  ∃ Δ' : List Formula, (∀ v ∈ Δ', v ∈ Δ) ∧ (∀ v ∈ S, v ∉ Δ') ∧
    ∃ B : SDer true (z :: a :: Γ) (w :: Δ'),
      scrk B ≤ k ∧ SatCl B ∧ (∀ b ∈ sub a, NoCopy b B) ∧ NoCopyAll S B

/-- **The escape branch is free**: it is exactly the row's `→R` premise,
unpacked once by `rootImpR_invariants`.  This is the dual of
`GbMDLEssentialRoot.leftBranch_of_off_sub`; the latter needs the off-`sub a`
`Q`-tail closure, whereas here the branch is *given metadata* of the row. -/
theorem escapeBranch_of_row {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k) :
    EscapeBranch S k Γ Δ a z w := by
  obtain ⟨-, hclR, -, hnR, -, -, -, -⟩ := rootImpR_invariants hS
  obtain ⟨hclos, -, -⟩ :=
    (satCl_cut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')).mp hS.1
  have hclR' : SatCl R' := (satCl_sImpR).mp hclR
  have hnR' : NoCopyAll S R' := ((noCopyAll_sImpR_iff).mp hnR).2
  have hav : ∀ v ∈ S, v ∉ Δ' := ((noCopyAll_sImpR_iff).mp hnR).1
  have hscrk : scrk R' ≤ k := by
    rw [scrk_sImpR] at hR
    exact hR
  refine ⟨Δ', hsub', hav, R', hscrk, hclR', ?_, hnR'⟩
  intro b hb
  exact ((noCopy_sImpR_iff (a := b)).mp (hclos b hb).2).2

/-! ## 2. The branch construction at the root-use shapes -/

/-- **The `→L`-root-use shape of the escape branch is a theorem at the row's
rank.**  The branch
`R' = →L` at `a = x → y` over `Γ₁ ⊢ x :: w :: Δ'` and `y :: Γ₁ ⊢ w :: Δ'` is
decomposed into the branch-shaped derivations `Q`, `R1`, `R2`; the fold's target
`z :: Γ ⊢ w :: (Δ₁ ++ Δ')` is the mirror of
`GbMDLCutFold.rowReduct_R_sImpL_root`'s reduct `cut R1' (cut Q' R2')`, cutting
only on the components `x` and `y` (ranks `≤ k` from `rank a = k + 1`), never on
`a` itself.  All closures are read off the row's `SatClS`. -/
theorem impRFold_of_sImpL_root {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' Γ₁ : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (hm₀ : Formula.imp x y ∈ z :: a :: Γ)
    (hsub₀ : ∀ v ∈ Γ₁, v ∈ z :: a :: Γ)
    (R1 : SDer true Γ₁ (x :: w :: Δ'))
    (R2 : SDer true (y :: Γ₁) (w :: Δ'))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub'
        (SDer.sImpL (Γ := z :: a :: Γ) (Δ := w :: Δ') (Γ₁ := Γ₁) hm₀ hsub₀ R1 R2))))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub'
        (SDer.sImpL (Γ := z :: a :: Γ) (Δ := w :: Δ') (Γ₁ := Γ₁) hm₀ hsub₀ R1 R2)) ≤ k)
    (hrank : rank a = k + 1) :
    ImpRFold S k Γ Δ z w := by
  let R' : SDer true (z :: a :: Γ) (w :: Δ') :=
    SDer.sImpL (Γ := z :: a :: Γ) (Δ := w :: Δ') (Γ₁ := Γ₁) hm₀ hsub₀ R1 R2
  have hS' : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) := hS
  obtain ⟨hclQ, hclR, hnQ, hnR, hav, -, hnaR, hnaΔ₁⟩ := rootImpR_invariants hS'
  obtain ⟨hclos, -, -⟩ :=
    (satCl_cut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')).mp hS'.1
  have hclR' : SatCl R' := (satCl_sImpR).mp hclR
  obtain ⟨hclR1, hclR2⟩ := (satCl_sImpL).mp hclR'
  have hnR' : NoCopyAll S R' := ((noCopyAll_sImpR_iff).mp hnR).2
  have hnR1 : NoCopyAll S R1 := fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hnR' b hb)).2.1
  have hnR2 : NoCopyAll S R2 := fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hnR' b hb)).2.2
  have hnaR' : NoCopy a R' := ((noCopy_sImpR_iff (a := a)).mp hnaR).2
  have hnaΓ₁ : a ∉ Γ₁ := ((noCopy_sImpL_iff (a := a)).mp hnaR').1
  have hQk : scrk Q ≤ k := by simpa using hL
  have hΓ₁ : ∀ v ∈ Γ₁, v ∈ z :: Γ := by
    intro v hv
    rcases List.mem_cons.mp (hsub₀ v hv) with heq | hv'
    · exact heq.symm ▸ List.mem_cons_self
    · rcases List.mem_cons.mp hv' with heq | hv''
      · exact absurd (heq ▸ hv) hnaΓ₁
      · exact List.mem_cons_of_mem z hv''
  have hΔ₁Δ : ∀ v ∈ Δ₁, v ∈ Δ := mem_of_sub_cons_of_not_mem hsub hnaΔ₁
  have hxA : x ∈ sub a := by rw [ha]; exact sub_imp_left (self_mem_sub x)
  have hyA : y ∈ sub a := by rw [ha]; exact sub_imp_right (self_mem_sub y)
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ ha hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ ha hrank
  have hQl : ∀ v ∈ x :: Γ, v ∈ x :: z :: Γ := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem z hv)
  have hQr : ∀ v ∈ y :: Δ₁, v ∈ y :: w :: (Δ₁ ++ Δ') := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_cons_of_mem w (List.mem_append_left Δ' hv))
  have hR1r : ∀ v ∈ x :: w :: Δ', v ∈ x :: w :: (Δ₁ ++ Δ') := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_of_mem x List.mem_cons_self
      · exact List.mem_cons_of_mem x
          (List.mem_cons_of_mem w (List.mem_append_right Δ₁ hv))
  have hR2l : ∀ v ∈ y :: Γ₁, v ∈ y :: x :: z :: Γ := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_cons_of_mem x (hΓ₁ v hv))
  have hR2r : ∀ v ∈ w :: Δ', v ∈ w :: (Δ₁ ++ Δ') := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem w (List.mem_append_right Δ₁ hv)
  let Q' : SDer true (x :: z :: Γ) (y :: w :: (Δ₁ ++ Δ')) := SDer.mono Q hQl hQr
  let R1' : SDer true (z :: Γ) (x :: w :: (Δ₁ ++ Δ')) := SDer.mono R1 hΓ₁ hR1r
  let R2' : SDer true (y :: x :: z :: Γ) (w :: (Δ₁ ++ Δ')) := SDer.mono R2 hR2l hR2r
  let C1 : SDer true (x :: z :: Γ) (w :: (Δ₁ ++ Δ')) := SDer.sCut rfl Q' R2'
  let E : SDer true (z :: Γ) (w :: (Δ₁ ++ Δ')) := SDer.sCut rfl R1' C1
  have hcloseQ : ∀ b ∈ sub a, NoCopy b Q :=
    fun b hb => ((noCopy_sImpR_iff (a := b)).mp (hclos b hb).1).2
  have hcloseR' : ∀ b ∈ sub a, NoCopy b R' :=
    fun b hb => ((noCopy_sImpR_iff (a := b)).mp (hclos b hb).2).2
  have hcloseR1 : ∀ b ∈ sub a, NoCopy b R1 :=
    fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hcloseR' b hb)).2.1
  have hcloseR2 : ∀ b ∈ sub a, NoCopy b R2 :=
    fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hcloseR' b hb)).2.2
  have hR1k : scrk R1 ≤ k := by
    have h := hR
    rw [scrk_sImpR, scrk_sImpL] at h
    omega
  have hR2k : scrk R2 ≤ k := by
    have h := hR
    rw [scrk_sImpR, scrk_sImpL] at h
    omega
  have hQ'k : scrk Q' ≤ k := by rw [scrk_mono]; exact hQk
  have hR1'k : scrk R1' ≤ k := by rw [scrk_mono]; exact hR1k
  have hR2'k : scrk R2' ≤ k := by rw [scrk_mono]; exact hR2k
  have hC1k : scrk C1 ≤ k := by
    simp only [C1, scrk_sCut]
    omega
  have hEk : scrk E ≤ k := by
    simp only [E, scrk_sCut]
    omega
  have hQ'sat : SatCl Q' := (satCl_mono_iff Q hQl hQr).mpr hclQ
  have hR1'sat : SatCl R1' := (satCl_mono_iff R1 hΓ₁ hR1r).mpr hclR1
  have hR2'sat : SatCl R2' := (satCl_mono_iff R2 hR2l hR2r).mpr hclR2
  have hC1sat : SatCl C1 := by
    refine (satCl_cut rfl Q' R2').mpr ⟨?_, hQ'sat, hR2'sat⟩
    intro b hb
    have hbA : b ∈ sub a := sub_subset_of_mem_sub a y hyA b hb
    exact ⟨(noCopy_mono_iff (a := b) Q hQl hQr).mpr (hcloseQ b hbA),
      (noCopy_mono_iff (a := b) R2 hR2l hR2r).mpr (hcloseR2 b hbA)⟩
  have hEsat : SatCl E := by
    refine (satCl_cut rfl R1' C1).mpr ⟨?_, hR1'sat, hC1sat⟩
    intro b hb
    have hbA : b ∈ sub a := sub_subset_of_mem_sub a x hxA b hb
    exact ⟨(noCopy_mono_iff (a := b) R1 hΓ₁ hR1r).mpr (hcloseR1 b hbA),
      (noCopy_sCut_iff rfl Q' R2').mpr
        ⟨(noCopy_mono_iff (a := b) Q hQl hQr).mpr (hcloseQ b hbA),
          (noCopy_mono_iff (a := b) R2 hR2l hR2r).mpr (hcloseR2 b hbA)⟩⟩
  have hnQ' : NoCopyAll S Q' := (noCopyAll_mono_iff Q hQl hQr).mpr hnQ
  have hnR1' : NoCopyAll S R1' := (noCopyAll_mono_iff R1 hΓ₁ hR1r).mpr hnR1
  have hnR2' : NoCopyAll S R2' := (noCopyAll_mono_iff R2 hR2l hR2r).mpr hnR2
  have hnC1 : NoCopyAll S C1 := (noCopyAll_cut_iff rfl Q' R2').mpr ⟨hnQ', hnR2'⟩
  have hnE : NoCopyAll S E := (noCopyAll_cut_iff rfl R1' C1).mpr ⟨hnR1', hnC1⟩
  refine ⟨Δ₁ ++ Δ', E, ?_, ?_, hEk, hEsat, hnE⟩
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hΔ₁Δ v h
    · exact hsub' v h
  · intro v hv hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hav v hv h
    · exact ((noCopyAll_sImpR_iff).mp hnR).1 v hv h

/-- **The `→R`-root-use shape of the escape branch is a theorem at the row's
rank.**  If the escape principal's consequent *is* the cut formula (`w = a`),
the fold's target `z :: Γ ⊢ w :: (Δ₁ ++ Δ')` is the `→R` node at `a` over the
weakened `Q` — no cut and no rank step.  The transport of the conclusion from
`a` to `w` is a `SDer.congr` of the conclusion context, which keeps the cut rank
and every tail obligation (`scrk_congr`, `satCl_congr_iff`,
`noCopyAll_congr_iff`). -/
theorem impRFold_of_escape_eq_consequent {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (ha : a = Formula.imp x y) (hw : a = w) :
    ImpRFold S k Γ Δ z w := by
  obtain ⟨hclQ, -, hnQ, hnR, hav, -, hnaR, hnaΔ₁⟩ := rootImpR_invariants hS
  have hav' : ∀ v ∈ S, v ∉ Δ' := ((noCopyAll_sImpR_iff).mp hnR).1
  have hQk : scrk Q ≤ k := by simpa using hL
  have hΔ₁Δ : ∀ v ∈ Δ₁, v ∈ Δ := mem_of_sub_cons_of_not_mem hsub hnaΔ₁
  have hQl : ∀ v ∈ x :: Γ, v ∈ x :: z :: Γ := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem z hv)
  have hQr : ∀ v ∈ y :: Δ₁, v ∈ y :: (Δ₁ ++ Δ') := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_append_left Δ' hv)
  let Q' : SDer true (x :: z :: Γ) (y :: (Δ₁ ++ Δ')) := SDer.mono Q hQl hQr
  have hE : ∃ U : SDer true (z :: Γ) (w :: (Δ₁ ++ Δ')),
      scrk U ≤ k ∧ SatCl U ∧ NoCopyAll S U := by
    have hmE : Formula.imp x y ∈ a :: (Δ₁ ++ Δ') := by
      rw [← ha]
      exact List.mem_cons_self
    have hsubE : ∀ v ∈ Δ₁ ++ Δ', v ∈ a :: (Δ₁ ++ Δ') :=
      fun v hv => List.mem_cons_of_mem a hv
    let E : SDer true (z :: Γ) (a :: (Δ₁ ++ Δ')) :=
      SDer.sImpR (Γ := z :: Γ) (Δ := a :: (Δ₁ ++ Δ')) (Δ₁ := Δ₁ ++ Δ')
        hmE hsubE Q'
    have hER : ∀ v, v ∈ (a :: (Δ₁ ++ Δ')) ↔ v ∈ (w :: (Δ₁ ++ Δ')) := by
      intro v
      rw [hw]
    let E' : SDer true (z :: Γ) (w :: (Δ₁ ++ Δ')) :=
      SDer.congr E (fun v => Iff.rfl) hER
    have hEscrk : scrk E ≤ k := by
      have h : scrk E = scrk Q := by simp only [E, scrk_sImpR, Q', scrk_mono]
      omega
    have hEsat : SatCl E := (satCl_sImpR).mpr ((satCl_mono_iff Q hQl hQr).mpr hclQ)
    have hnE : NoCopyAll S E :=
      (noCopyAll_sImpR_iff).mpr ⟨fun v hv hmem => by
          rcases List.mem_append.mp hmem with h | h
          · exact hav v hv h
          · exact hav' v hv h, (noCopyAll_mono_iff Q hQl hQr).mpr hnQ⟩
    refine ⟨E', ?_, ?_, ?_⟩
    · rw [scrk_congr E (fun v => Iff.rfl) hER]
      exact hEscrk
    · exact (satCl_congr_iff E (fun v => Iff.rfl) hER).mpr hEsat
    · exact (noCopyAll_congr_iff E (fun v => Iff.rfl) hER).mpr hnE
  obtain ⟨U, hU1, hU2, hU3⟩ := hE
  refine ⟨Δ₁ ++ Δ', U, ?_, ?_, hU1, hU2, hU3⟩
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hΔ₁Δ v h
    · exact hsub' v h
  · intro v hv hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hav v hv h
    · exact hav' v hv h

/-- **The `→R`-root-use shape of the escape branch is a theorem at the row's
rank.**  Here the branch roots at `→R` at `a = x → y` over `Rp`; since `a ∉ Δ`
and `Δ' ⊆ Δ`, the branch's own tail cannot contain `a`, so `hm₀ : x → y ∈ w :: Δ'`
forces `w = a`, and `impRFold_of_escape_eq_consequent` applies. -/
theorem impRFold_of_sImpR_root {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' Δ'' : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (hm₀ : Formula.imp x y ∈ w :: Δ')
    (hsub₀ : ∀ v ∈ Δ'', v ∈ w :: Δ')
    (Rp : SDer true (x :: z :: a :: Γ) (y :: Δ''))
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub'
        (SDer.sImpR (Γ := z :: a :: Γ) (Δ := w :: Δ') (Δ₁ := Δ'') hm₀ hsub₀ Rp))))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (hΔ : a ∉ Δ) :
    ImpRFold S k Γ Δ z w := by
  have hnaR : NoCopy a (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub'
      (SDer.sImpR (Γ := z :: a :: Γ) (Δ := w :: Δ') (Δ₁ := Δ'') hm₀ hsub₀ Rp)) :=
    (rootImpR_invariants hS).2.2.2.2.2.2.1
  have hnaΔ' : a ∉ Δ' := ((noCopy_sImpR_iff (a := a)).mp hnaR).1
  have hmem : a ∈ w :: Δ' := ha.symm ▸ hm₀
  rcases List.mem_cons.mp hmem with heq | hin
  · exact impRFold_of_escape_eq_consequent (R' := _) hS hL ha heq
  · exact absurd hin hnaΔ'

/-- **Every root-use shape of the escape branch is a theorem at the row's rank.**
The case matrix on the branch `R'`: an implication `a = x → y` can be used at the
root only as the principal of a `→L` node (`impRFold_of_sImpL_root`) or of a `→R`
node (`impRFold_of_sImpR_root`); the leaf rules would force `a` to be an atom or
`⊥`, the box/modal rules a box or `ob`, and a cut node carries no root use. -/
theorem impRFold_of_usesRoot {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ'))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k)
    (hrank : rank a = k + 1)
    (hU : UsesRoot a R') (hΔ : a ∉ Δ) :
    ImpRFold S k Γ Δ z w := by
  cases R' with
  | ax hp hq =>
      simp only [UsesRoot] at hU
      rw [ha] at hU
      cases hU
  | botL hb =>
      simp only [UsesRoot] at hU
      rw [ha] at hU
      cases hU
  | sImpL hm₀ hsub₀ R1 R2 =>
      simp only [UsesRoot] at hU
      rw [ha] at hU
      obtain ⟨hx, hy⟩ := Formula.imp.inj hU
      cases hx
      cases hy
      exact impRFold_of_sImpL_root ha hm hsub Q hm' hsub' hm₀ hsub₀ R1 R2 hL hS hR hrank
  | sImpR hm₀ hsub₀ Rp =>
      simp only [UsesRoot] at hU
      rw [ha] at hU
      obtain ⟨hx, hy⟩ := Formula.imp.inj hU
      cases hx
      cases hy
      exact impRFold_of_sImpR_root ha hm hsub Q hm' hsub' hm₀ hsub₀ Rp hS hL hΔ
  | sFour hm₀ hsub₀ Rp =>
      simp only [UsesRoot] at hU
      rw [ha] at hU
      cases hU
  | sT hm₀ hsub₀ Rp =>
      simp only [UsesRoot] at hU
      rw [ha] at hU
      cases hU
  | sMon h1 h2 hsub₀ R1 R2 R3 =>
      simp only [UsesRoot] at hU
      rcases hU with h | h <;> (rw [ha] at h; cases h)
  | sD1 h1 hsub₀ Rp =>
      simp only [UsesRoot] at hU
      rw [ha] at hU
      cases hU
  | sD2 h1 h2 hsub₀ R1 R2 R3 =>
      simp only [UsesRoot] at hU
      rcases hU with h | h <;> (rw [ha] at h; cases h)
  | sCut hc Rp Rq =>
      simp only [UsesRoot] at hU

/-! ## 3. The deep-use residual is exactly its strictly-deep part -/

/-- The deep-use fold at **strictly deep** uses (`DeepUse a R'`, i.e.
`Uses a R' ∧ ¬ UsesRoot a R'`), carrying the row's own data: the `→R` premise's
rank bound, the row's `SatClS`, and the rank equation `rank a = k + 1` that
bounds the component cuts of §2. -/
def RankedStrictDeepFoldResidual : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ Δ' : List Formula}
    {a x y z w : Formula} (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ')),
    scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k →
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
    scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
    rank a = k + 1 →
    DeepUse a R' → a ∉ Γ → a ∉ Δ → ImpRFold S k Γ Δ z w

/-- The deep-use residual at row data, with the rank equation adjoined: the
unranked `DeepUseFoldResidual` plus `rank a = k + 1` and the rank bound on the
left premise. -/
def RankedDeepUseFoldResidual : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ Δ' : List Formula}
    {a x y z w : Formula} (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ')),
    scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k →
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
    scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
    rank a = k + 1 →
    Uses a R' → a ∉ Γ → a ∉ Δ → ImpRFold S k Γ Δ z w

/-- **The unranked residual carries the ranked one** (the row's data are
discarded). -/
theorem rankedDeepUseFoldResidual_of_deepUseFoldResidual (H : DeepUseFoldResidual) :
    RankedDeepUseFoldResidual := by
  intro S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hL hS hR hrank hU hΓ hΔ
  exact H S k ha hm hsub Q hm' hsub' R' hS hR hU hΓ hΔ

/-- **The exact reduction of the `→R` root**: the ranked deep-use residual is
*exactly* its strictly-deep part.  The passive case is
`GbMDLEscapeFold.impRFold_of_notUses`; the root-use case is §2's
`impRFold_of_usesRoot`; what remains is `DeepUse a R'` — the use of `a` strictly
below the branch's root, where neither the erasure nor the root decomposition
applies. -/
theorem rankedDeepUseFoldResidual_iff_rankedStrict :
    RankedDeepUseFoldResidual ↔ RankedStrictDeepFoldResidual := by
  constructor
  · intro H S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hL hS hR hrank hdeep hΓ hΔ
    exact H S k ha hm hsub Q hm' hsub' R' hL hS hR hrank hdeep.1 hΓ hΔ
  · intro H S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hL hS hR hrank hU hΓ hΔ
    by_cases hroot : UsesRoot a R'
    · exact impRFold_of_usesRoot ha hm hsub Q hm' hsub' R' hL hS hR hrank hroot hΔ
    · exact H S k ha hm hsub Q hm' hsub' R' hL hS hR hrank ⟨hU, hroot⟩ hΓ hΔ

/-- **The row follows from the strictly-deep ranked residual and the `Cut`-root
obligation.**  This is the roadmap row: the `→R` root rests on deep use only, the
`→L`-at-the-cut-formula root is `GbMDLCutFold.rowReduct_R_sImpL_root`, and every
other root is `GbMDLResidualRoot`'s matrix. -/
theorem rootImpRRow_of_cutFold_rankedStrict
    (Hdeep : RankedStrictDeepFoldResidual) (Hcut : CutFoldObligation) :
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
          · by_cases hroot : UsesRoot a R'
            · exact rowReduct_of_impRFold (hm' := hm')
                (impRFold_of_usesRoot ha hm hsub Q hm' hsub' R' hL hS hR hrank
                  hroot hmemΔ)
            · exact rowReduct_of_impRFold (hm' := hm')
                (Hdeep S k ha hm hsub Q hm' hsub' R' hL hS hR hrank
                  ⟨hU, hroot⟩ hmemΓ hmemΔ)
        · exact rowReduct_of_impRFold (hm' := hm') (impRFold_of_notUses hS hR hU)
    | sFour hm' hsub' R' => exact rowReduct_R_sFour (ha := ha) hS hR
    | sT hm' hsub' R' => exact rowReduct_R_sT (ha := ha) hS hR
    | sMon h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sMon (ha := ha) hS hR
    | sD1 h1 hsub' R' => exact rowReduct_R_sD1 (ha := ha) hS hR
    | sD2 h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sD2 (ha := ha) hS hR
    | sCut hc' R1 R2 =>
        exact rowReduct_of_cutFold (rank_le_of_scrk_sCut hR)
          (Hcut S k ha hm hsub Q R1 R2 hS hR)

/-- **The unranked residual implies the strictly-deep ranked one.** -/
theorem strictDeep_of_deepUseFoldResidual (H : DeepUseFoldResidual) :
    RankedStrictDeepFoldResidual :=
  rankedDeepUseFoldResidual_iff_rankedStrict.mp
    (rankedDeepUseFoldResidual_of_deepUseFoldResidual H)

/-- **The rank-zero target transfer on inhabited shapes implies the
strictly-deep ranked residual**: at rank zero the transfer *is* the fold, and
the rank index is an upper bound.  So §3's residual follows from the
`GbMDLTargetRank` rank-zero object, without the rank drop. -/
theorem rankedStrictDeep_of_rankZeroOnInhabited (H : RankZeroOnInhabited) :
    RankedStrictDeepFoldResidual := by
  intro S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hL hS hR hrank hdeep hΓ hΔ
  have hinh : ResidualInhabited S k Γ Δ z w :=
    ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, hR, hdeep.1, hΓ, hΔ⟩
  exact impRFold_mono (Nat.zero_le k) ((foldTargetTransfer_iff_impRFold).mp (H S k hinh))

/-! ## 4. The `GbMDLTargetRank` unconditional fragment, dualized into the residual -/

/-- **The avoid-universe fragment of the `→R` root is a theorem.**  If the
component avoids the fold target's subformula universe
`univ (z :: Γ) (w :: (Δ₁ ++ Δ'))`, the rank-zero target transfer exists: the
escape fold's sequent is valid (`GbMDLDeepUseFold.sValid_escapeFold`) and
completeness plus cut-free preservation
(`GbMDLTargetRank.foldTargetTransfer_zero_of_avoid_univ`), with
`GbMDLTargetRank.noCopyAll_of_cutfree_over_univ`, makes the witness `S`-avoiding.
Hence the fold holds at every rank — unconditionally in the row data beyond
`SatClS` (only `a ∉ Δ₁` and `Δ' ⊆ Δ` are read off it). -/
theorem impRFold_of_avoid_univ {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y)
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hav : ∀ b ∈ S, b ∉ univ (z :: Γ) (w :: (Δ₁ ++ Δ'))) :
    ImpRFold S k Γ Δ z w := by
  obtain ⟨-, -, -, hnR, hav₁, -, -, hnaΔ₁⟩ := rootImpR_invariants hS
  have hav' : ∀ b ∈ S, b ∉ Δ' := ((noCopyAll_sImpR_iff).mp hnR).1
  have hΔ₁Δ : ∀ v ∈ Δ₁, v ∈ Δ := mem_of_sub_cons_of_not_mem hsub hnaΔ₁
  have hsubTail : ∀ v ∈ Δ₁ ++ Δ', v ∈ Δ := by
    intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hΔ₁Δ v h
    · exact hsub' v h
  have hvalid : SValid (z :: Γ) (w :: (Δ₁ ++ Δ')) :=
    sValid_escapeFold (Q := Q) (R' := R') ha hsub'
  exact impRFold_mono (Nat.zero_le k)
    ((foldTargetTransfer_iff_impRFold).mp
      (foldTargetTransfer_zero_of_avoid_univ hvalid hsubTail hav))

/-- **Every failure of the fold at a row instance meets the target universe.**
This is the residual's exact necessary condition in component terms: if the
component avoids `univ (z :: Γ) (w :: (Δ₁ ++ Δ'))`, §4's theorem closes the
shape; hence a failure forces `S ∩ univ (z :: Γ) (w :: (Δ₁ ++ Δ')) ≠ ∅`. -/
theorem exists_mem_univ_of_not_impRFold {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y)
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hnot : ¬ ImpRFold S k Γ Δ z w) :
    ∃ b, b ∈ S ∧ b ∈ univ (z :: Γ) (w :: (Δ₁ ++ Δ')) := by
  apply Classical.byContradiction
  intro h
  exact hnot (impRFold_of_avoid_univ ha hS
    (fun b hb hmem => h ⟨b, hb, hmem⟩))

/-! ## 5. Non-vacuity: the root-use theorem at the inhabited instance -/

/-- **The `→L`-root-use theorem fires at `GbMDLEscapeFold`'s §6 instance**, at
the nonempty component `[atom 0]`.  The instance's `→R` premise is
`instR' = →L` at the cut formula, so `impRFold_of_sImpL_root` re-derives the
fold from the branch data `instQ`, `instP1`, `instP2` — independently of
`GbMDLDeepUseFold.inst_impRFold_atom0`, which is the direct witness. -/
theorem inst_impRFold_via_sImpL_root :
    ImpRFold [Formula.atom 0] 0 GbMDLEscapeFold.instΓ GbMDLEscapeFold.instΔ
      (Formula.atom 0) (Formula.atom 2) :=
  impRFold_of_sImpL_root
    (S := [Formula.atom 0]) (k := 0)
    (Γ := GbMDLEscapeFold.instΓ) (Δ₁ := ([] : List Formula))
    (Q := GbMDLEscapeFold.instQ)
    (hL := by simp [GbMDLEscapeFold.instL])
    (hS := GbMDLDeepUseFold.inst_satClS_atom0)
    (hR := GbMDLEscapeFold.inst_scrk_R)
    (hrank := GbMDLEscapeFold.inst_rank)
    (ha := rfl)

/-! ## 6. The roadmap composition -/

/-- **The row follows from the rank-zero target transfer and the `Cut`-root
obligation**: the branch data of §1 and the root-use theorems of §2 turn
`GbMDLTargetRank`'s rank-zero transfer into the strictly-deep ranked residual,
which §3 feeds to the row. -/
theorem rootImpRRow_of_rankZeroOnInhabited
    (H : RankZeroOnInhabited) (Hcut : CutFoldObligation) : RootImpRRow :=
  rootImpRRow_of_cutFold_rankedStrict (rankedStrictDeep_of_rankZeroOnInhabited H) Hcut

/-- **The row follows from the two named open inputs and the `Cut`-root
obligation.**  `GbMDLTargetRank.deepUseFoldResidual_of_satClSStep_of_inputSatCl`
closes `DeepUseFoldResidual` from the component-carrying cut-elimination step and
the carried input closure; §3 restricts it to strictly-deep use and then feeds
the row.  So the program's remaining content at the `→R` root is *strictly deep*
use, and its remaining inputs are exactly `SatClSStep`, `InputSatClUniform`, and
the `Cut`-root obligation. -/
theorem rootImpRRow_of_satClSStep_of_inputSatCl
    (HS : ∀ k, SatClSStep k) (HI : InputSatClUniform) (Hcut : CutFoldObligation) :
    RootImpRRow :=
  rootImpRRow_of_cutFold_rankedStrict
    (strictDeep_of_deepUseFoldResidual
      (deepUseFoldResidual_of_satClSStep_of_inputSatCl HS HI))
    Hcut

end Scripture.Vedic.GbMDLDeepBranch
