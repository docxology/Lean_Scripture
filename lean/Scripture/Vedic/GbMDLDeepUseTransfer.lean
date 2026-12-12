import Scripture.Vedic.GbMDLDeepUseFold
import Scripture.Vedic.GbMDLInput
import Scripture.Vedic.GbMDLInputSat

/-!
# Layer 3 — GbMDL: the deep-use residual *is* the input-side tail discipline at
the fold's target

`GbMDLDeepUseFold` reduced the root-use `→R` row of the residual to
`DeepUseFoldResidual` and located its content in the component discipline
`NoCopyAll S`.  This module pins that content to the `GbMDLInput`/`GbMDLInputSat`
input-side refutations, and finds that the bridge premise
`GbMDLDeepUseFold.deepUseFoldResidual_of_foldTransfer` actually uses is **false**;
the correct form is the *data-carrying* transfer, and its remaining content is
exactly a rank drop.

## What is proved

### §1. The fold's target shape is a transfer predicate

* `FoldTargetTransfer` — the body of `ImpRFold` restated as a transfer: a
  saturated, component-avoiding derivation of `z :: Γ ⊢ w :: Δ₁'` with
  `Δ₁' ⊆ Δ`, cut rank `≤ k`.
* `foldTargetTransfer_iff_impRFold` — the two are definitionally the same
  predicate (this is the sense in which the fold is a transfer).
* `foldTargetTransfer_zero_iff_foldTransfer` — at rank zero the target transfer
  is exactly `GbMDLDeepUseFold.FoldTransfer` (`NoCopyDerivable`).
* `foldTargetTransfer_mono` — the rank index is an upper bound.
* `sValid_weaken_right` — right-context weakening of `SValid`.
* `foldTargetTransfer_nil_iff_sValid` — **at the empty component the target
  transfer is exactly validity**, the fold-target analogue of
  `GbMDLDeepUseFold.noCopyDerivable_nil`.  The whole content of a nonempty
  component is the tail discipline.
* `gderiv_of_foldTargetTransfer`, `gderiv_of_foldTransfer` — a target transfer
  always *yields* cut-free derivability of the target (`gderiv_of_satCl`), which
  is the direction in which the transfer is strictly stronger than derivability
  (§3).

### §2. The exact equivalence with the residual

`ResidualInhabited S k Γ Δ z w` records that residual data inhabit the target
shape: there are `Δ₁, Δ'`, `a = x → y`, `Q`, `R'` with `SatClS S` at the row's
cut, `scrk R' ≤ k`, `Uses a R'`, `a ∉ Γ`, `a ∉ Δ`.

* `deepUseFoldResidual_iff_targetTransfer` — **the exact equivalence**:
  `DeepUseFoldResidual` holds iff the target transfer holds at rank `k` on every
  inhabited shape;
* `FoldTransferAtAllTargets` — the data-free premise of
  `GbMDLDeepUseFold.deepUseFoldResidual_of_foldTransfer`;
  `deepUseFoldResidual_of_foldTransferAtAllTargets` is that bridge.
* `RankZeroOnInhabited` — the transfer at the fold's targets in the exact
  `FoldTransfer` (rank-zero) form, on inhabited shapes;
  `deepUseFoldResidual_of_rankZeroOnInhabited` — it implies the residual.
* `TargetRankDrop` — the missing direction: a rank-`k` target transfer on an
  inhabited shape yields the rank-zero one.
  `targetRankDrop_iff_rankZeroOnInhabited_of_deepUseFoldResidual` — **given the
  residual, the rank drop and the rank-zero target transfer are the same
  statement**; so the residual is equivalent to the target transfer exactly up to
  this drop.
* `foldTransfer_of_deepUseFoldResidual_zeroRank` — at a residual instance with
  `scrk R' ≤ 0` the residual already gives `FoldTransfer` (no drop needed).

### §3. The transfer is not derivability — and the data-free premise is false

At the escape principal `(p → q) → q` with `p = atom 0`, `q = atom 1`, and the
component `S = [(p → q) → q, p]`:

* `foldTransfer_refutedSegment_iff` — the component contains the escape principal
  itself, so the witness tail is *forced* to be `[]`: the transfer is exactly
  `NoCopyDerivable S ((p → q) :: [p]) [q]`, the distinguished segment of
  `GbMDLDeepUseFold.not_noCopyDerivable_distinguished`;
* `foldTransfer_nilDelta_iff`, `not_foldTransfer_nilDelta` — the direct
  extension of `not_noCopyDerivable_distinguished` to the fold's target shape:
  with `Δ = []`, `Γ = [p]`, `z = p → q`, `w = q` and the *distinguished*
  component `[atom 0]` the target transfer is exactly the rank-zero avoidance of
  the distinguished segment, which is refuted;
* `derivable_refutedSegment`, `gderiv_refutedSegment`, `sValid_refutedSegment` —
  the target `(p → q), p ⊢ q` is derivable, cut-free derivable and valid;
* `not_noCopyDerivable_refutedSegment`, `not_foldTransfer_refutedSegment`,
  `not_foldTargetTransfer_zero_refutedSegment` — yet it has no rank-zero
  `S`-avoiding derivation: the transfer fails at a valid, derivable target of the
  fold's own shape;
* `not_foldTransferAtAllTargets` — **the data-free bridge premise is false**,
  already at the distinguished component and the distinguished segment;
* `not_deepUseFoldResidual_of_refutedZeroInstance` — **the conditional**: any
  residual instance at the refuted target whose `→R` premise has cut rank zero
  refutes `DeepUseFoldResidual`;
* `scrk_pos_of_refutedTarget_instance` — its constructive contrapositive:
  every residual instance at the refuted target has a `→R` premise of
  *positive* cut rank.  The rank index is doing real work exactly where the
  input-side tail discipline fails.

## What remains, exactly

1. `TargetRankDrop` is open; by
   `targetRankDrop_iff_rankZeroOnInhabited_of_deepUseFoldResidual` it is
   equivalent, given the residual, to the rank-zero target transfer
   `RankZeroOnInhabited`, and by
   `deepUseFoldResidual_iff_targetTransfer` the residual *is* the rank-`k`
   target transfer.  So `DeepUseFoldResidual` is exactly "target transfer at
   every inhabited shape, up to the rank drop".
2. Whether a residual instance exists at the refuted target (`R'` over
   `(p → q) :: a :: [p] ⊢ q`, with `NoCopy p`, `NoCopy a`, `SatCl`, `Uses a`)
   is not decided here; `not_deepUseFoldResidual_of_refutedZeroInstance` shows
   that no such instance can have `scrk R' = 0` if the residual is to hold.
3. No counterexample to `DeepUseFoldResidual` is constructed: at the refuted
   target the *rank-zero* transfer is refuted, not the residual.

**Frontier sentence.**  The deep-use residual is exactly the rank-parameterized
target transfer on inhabited `→R` row shapes
(`deepUseFoldResidual_iff_targetTransfer`), the rank-zero form
(`RankZeroOnInhabited`, i.e. `FoldTransfer` at the fold's target) implies it
(`deepUseFoldResidual_of_rankZeroOnInhabited`), and the missing converse is
exactly the rank drop `TargetRankDrop`; the data-free transfer premise of
`GbMDLDeepUseFold.deepUseFoldResidual_of_foldTransfer` is *refuted*
(`not_foldTransferAtAllTargets`) at the fold's own target
`(atom 0 → atom 1) :: [atom 0] ⊢ [atom 1]`, which is valid and cut-free
derivable (`sValid_refutedSegment`, `gderiv_refutedSegment`) but carries no
rank-zero `[atom 0]`-avoiding derivation
(`not_noCopyDerivable_refutedSegment`), so the residual's remaining content is
the input-side rank-preserving tail discipline and not derivability.

## Build order

1. §1's `FoldTargetTransfer`, its two equivalences and monotonicity, then the
   `SValid` bridge and the cut-free-derivability consequences.
2. §2's `ResidualInhabited`, the exact equivalence, the data-free bridge, and
   the rank-drop interface.
3. §3's abbreviations, the derivability/validity of the refuted target, the
   forced-tail equivalences (`foldTransfer_refutedSegment_iff`,
   `foldTransfer_nilDelta_iff`), the refutations, and the positive rank
   corollary `scrk_pos_of_refutedTarget_instance`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLDeepUseTransfer

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLEscapeFold
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLDeepUseFold
open Scripture.Vedic.GbMDLInput
open Scripture.Vedic.GbMDLInputSat

/-! ## 1. The fold's target shape as a transfer -/

/-- The fold's own target, at rank `k`, stated as a transfer predicate: a
same-conclusion derivation of `z :: Γ ⊢ w :: Δ₁'` with `Δ₁' ⊆ Δ` avoiding the
component `S`, cut rank `≤ k`, saturated and `S`-avoiding in every explicit
tail.

The body is the body of `ImpRFold` (`GbMDLResidualRoot`), restated under its own
name so that the transfer reading and the fold reading can be compared. -/
def FoldTargetTransfer (S : List Formula) (k : Nat) (Γ Δ : List Formula)
    (z w : Formula) : Prop :=
  ∃ (Δ₁' : List Formula) (U' : SDer true (z :: Γ) (w :: Δ₁')),
    (∀ v ∈ Δ₁', v ∈ Δ) ∧ (∀ v ∈ S, v ∉ Δ₁') ∧ scrk U' ≤ k ∧ SatCl U' ∧ NoCopyAll S U'

/-- **The fold is its target transfer.**  `ImpRFold` and `FoldTargetTransfer`
are the same predicate, by definition. -/
theorem foldTargetTransfer_iff_impRFold {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {z w : Formula} : FoldTargetTransfer S k Γ Δ z w ↔ ImpRFold S k Γ Δ z w :=
  Iff.rfl

/-- **At rank zero the target transfer is `FoldTransfer`**, i.e. a cut-free
saturated `S`-avoiding derivation of the target. -/
theorem foldTargetTransfer_zero_iff_foldTransfer {S : List Formula} {Γ Δ : List Formula}
    {z w : Formula} : FoldTargetTransfer S 0 Γ Δ z w ↔ FoldTransfer S Γ Δ z w := by
  constructor
  · rintro ⟨Δ₁', U', hsub, hav, hscrk, hsat, hn⟩
    exact ⟨Δ₁', hsub, hav, U', by omega, hsat, hn⟩
  · rintro ⟨Δ₁', hsub, hav, U', hscrk, hsat, hn⟩
    exact ⟨Δ₁', U', hsub, hav, by omega, hsat, hn⟩

/-- The rank index of the target transfer is an upper bound. -/
theorem foldTargetTransfer_mono {S : List Formula} {k k' : Nat} {Γ Δ : List Formula}
    {z w : Formula} (hkk : k ≤ k') (H : FoldTargetTransfer S k Γ Δ z w) :
    FoldTargetTransfer S k' Γ Δ z w := by
  obtain ⟨Δ₁', U', hsub, hav, hscrk, hsat, hn⟩ := H
  exact ⟨Δ₁', U', hsub, hav, Nat.le_trans hscrk hkk, hsat, hn⟩

/-- Right-context weakening of `SValid`. -/
theorem sValid_weaken_right {Γ Δ Δ' : List Formula} (h : SValid Γ Δ)
    (hsub : ∀ v ∈ Δ, v ∈ Δ') : SValid Γ Δ' := by
  intro n F hF val w hΓ
  obtain ⟨δ, hδ, hδt⟩ := h n F hF val w hΓ
  exact ⟨δ, hsub δ hδ, hδt⟩

/-- **At the empty component the target transfer is exactly validity.**  This is
the fold-target form of `GbMDLDeepUseFold.noCopyDerivable_nil`: with no formula
to avoid, a semantic witness is cut-free and carries the empty component, and
conversely a transfer is sound.  Every nonempty component is therefore pure tail
discipline. -/
theorem foldTargetTransfer_nil_iff_sValid {k : Nat} {Γ Δ : List Formula} {z w : Formula} :
    FoldTargetTransfer [] k Γ Δ z w ↔ SValid (z :: Γ) (w :: Δ) := by
  constructor
  · rintro ⟨Δ₁', U', hsub, -, -, hsat, -⟩
    exact sValid_weaken_right (SDer.sound U') (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem w (hsub v hv))
  · intro h
    obtain ⟨U, hscrk, hsat⟩ := sder_cutfree_of_sValid h
    exact ⟨Δ, U, fun _ hv => hv, fun _ hv => by simp at hv, by omega, hsat,
      fun _ hv => by simp at hv⟩

/-- **A target transfer yields cut-free derivability of the target**
(`GbMDLSatStep.gderiv_of_satCl` applied to the saturated witness).  This is the
direction in which the transfer is *stronger* than derivability: it implies it,
and §3 shows the converse fails. -/
theorem gderiv_of_foldTargetTransfer {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {z w : Formula} (H : FoldTargetTransfer S k Γ Δ z w) :
    ∃ Δ₁' : List Formula, (∀ v ∈ Δ₁', v ∈ Δ) ∧ GDeriv (z :: Γ) (w :: Δ₁') := by
  obtain ⟨Δ₁', U', hsub, -, -, hsat, -⟩ := H
  exact ⟨Δ₁', hsub, gderiv_of_satCl U' hsat⟩

/-- The rank-zero form of `gderiv_of_foldTargetTransfer`. -/
theorem gderiv_of_foldTransfer {S : List Formula} {Γ Δ : List Formula} {z w : Formula}
    (H : FoldTransfer S Γ Δ z w) :
    ∃ Δ₁' : List Formula, (∀ v ∈ Δ₁', v ∈ Δ) ∧ GDeriv (z :: Γ) (w :: Δ₁') := by
  obtain ⟨Δ₁', hsub, -, u, -, hsat, -⟩ := H
  exact ⟨Δ₁', hsub, gderiv_of_satCl u hsat⟩

/-! ## 2. The residual is the target transfer on inhabited shapes -/

/-- The residual's row data *inhabits* the target shape `S, k, Γ, Δ, z, w`: there
are a trimmed tail `Δ₁`, a premise tail `Δ'`, an implication `a = x → y` and
derivations `Q`, `R'` carrying `SatClS S` at the row's cut, with `scrk R' ≤ k`,
`Uses a R'` and `a` in neither conclusion context. -/
def ResidualInhabited (S : List Formula) (k : Nat) (Γ Δ : List Formula)
    (z w : Formula) : Prop :=
  ∃ (Δ₁ Δ' : List Formula) (a x y : Formula) (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ')),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) ∧
    scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k ∧
    Uses a R' ∧ a ∉ Γ ∧ a ∉ Δ

/-- **The exact equivalence.**  `DeepUseFoldResidual` holds exactly when the
fold's own target carries the `S`-avoiding saturated transfer at rank `k` on
every shape inhabited by residual row data.  Nothing else is consumed: the
residual *is* this transfer, parameterized by the row's rank bound. -/
theorem deepUseFoldResidual_iff_targetTransfer :
    DeepUseFoldResidual ↔
      ∀ (S : List Formula) (k : Nat) {Γ Δ : List Formula} {z w : Formula},
        ResidualInhabited S k Γ Δ z w → FoldTargetTransfer S k Γ Δ z w := by
  constructor
  · intro H S k Γ Δ z w hinh
    obtain ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, hR, hU, hΓ, hΔ⟩ := hinh
    exact (foldTargetTransfer_iff_impRFold).mpr
      (H S k ha hm hsub Q hm' hsub' R' hS hR hU hΓ hΔ)
  · intro H S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hS hR hU hΓ hΔ
    exact (foldTargetTransfer_iff_impRFold).mp
      (H S k ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, hR, hU, hΓ, hΔ⟩)

/-- The data-free transfer premise used by
`GbMDLDeepUseFold.deepUseFoldResidual_of_foldTransfer`: the transfer at *every*
target shape, whether or not row data inhabits it.  §3 refutes it. -/
def FoldTransferAtAllTargets : Prop :=
  ∀ (S : List Formula) {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    (ha : a = Formula.imp x y) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (hsub' : ∀ v ∈ Δ', v ∈ Δ),
    FoldTransfer S Γ Δ z w

/-- The bridge of `GbMDLDeepUseFold`, restated at the named premise. -/
theorem deepUseFoldResidual_of_foldTransferAtAllTargets (H : FoldTransferAtAllTargets) :
    DeepUseFoldResidual :=
  deepUseFoldResidual_of_foldTransfer H

/-- The rank-zero target transfer on inhabited shapes: this is the *fold's own
target* form of the input-side discipline, at rank zero (`FoldTransfer`), on every
shape the residual's data inhabits. -/
def RankZeroOnInhabited : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ : List Formula} {z w : Formula},
    ResidualInhabited S k Γ Δ z w → FoldTargetTransfer S 0 Γ Δ z w

/-- The missing direction, isolated: a target transfer at the row's rank bound
gives the rank-zero one.  Restricted to inhabited shapes, this is exactly the
rank drop the residual would need to become the input-side transfer. -/
def TargetRankDrop : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ : List Formula} {z w : Formula},
    ResidualInhabited S k Γ Δ z w →
      FoldTargetTransfer S k Γ Δ z w → FoldTargetTransfer S 0 Γ Δ z w

/-- **The rank-zero target transfer implies the residual**: a rank-zero witness
is a witness at every rank bound (`0 ≤ k`). -/
theorem deepUseFoldResidual_of_rankZeroOnInhabited (H : RankZeroOnInhabited) :
    DeepUseFoldResidual := by
  rw [deepUseFoldResidual_iff_targetTransfer]
  intro S k Γ Δ z w hinh
  exact foldTargetTransfer_mono (Nat.zero_le k) (H S k hinh)

/-- The rank-zero transfer trivially supplies the rank drop. -/
theorem targetRankDrop_of_rankZeroOnInhabited (H : RankZeroOnInhabited) : TargetRankDrop :=
  fun S k Γ Δ z w hinh _ => H S k hinh

/-- **Given the residual, the rank drop is the rank-zero target transfer.**  The
residual supplies the rank-`k` transfer at every inhabited shape, so dropping it
to rank zero is the same as producing the transfer at rank zero there. -/
theorem targetRankDrop_iff_rankZeroOnInhabited_of_deepUseFoldResidual
    (H : DeepUseFoldResidual) : TargetRankDrop ↔ RankZeroOnInhabited := by
  constructor
  · intro D S k Γ Δ z w hinh
    exact D S k hinh ((deepUseFoldResidual_iff_targetTransfer.mp H S k hinh))
  · exact targetRankDrop_of_rankZeroOnInhabited

/-- **At a rank-zero residual instance the residual already gives the jump's
transfer**, with the premise's own conclusion tail: `scrk R' ≤ 0` makes the
fold's witness rank zero, and a cut-free `S`-avoiding derivation of the target is
`FoldTransfer`. -/
theorem foldTransfer_of_deepUseFoldResidual_zeroRank
    (H : DeepUseFoldResidual) {S : List Formula} {Γ Δ Δ₁ Δ' : List Formula}
    {a x y z w : Formula} (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ'))
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ 0)
    (hU : Uses a R') (hΓ : a ∉ Γ) (hΔ : a ∉ Δ) :
    FoldTransfer S Γ Δ z w :=
  (foldTargetTransfer_zero_iff_foldTransfer).mp
    ((foldTargetTransfer_iff_impRFold).mpr
      (H S 0 ha hm hsub Q hm' hsub' R' hS hR hU hΓ hΔ))

/-! ## 3. The transfer is not derivability: the refuted fold target -/

/-- The distinguished atom `p = atom 0`. -/
abbrev p : Formula := Formula.atom 0

/-- The distinguished atom `q = atom 1`. -/
abbrev q : Formula := Formula.atom 1

/-- The escape antecedent `p → q`. -/
abbrev esc : Formula := Formula.imp p q

/-- The escape principal `(p → q) → q`. -/
abbrev escPrin : Formula := Formula.imp esc q

/-- The component list: the escape principal (which forces the fold's witness
tail to be empty) together with the copied atom `p`. -/
abbrev Sref : List Formula := [escPrin, p]

/-- The fold's left context `Γ`. -/
abbrev Γref : List Formula := [p]

/-- The fold's right context `Δ`, whose only member is the escape principal. -/
abbrev Δref : List Formula := [escPrin]

/-- The refuted segment is derivable: `→L` at `p → q` over two initial
sequents, with the explicit tail `[p]` — the same derivation as
`GbMDLDeepUseFold.derivable_distinguished`, at the target of the fold with
`z = p → q`, `Γ = [p]`, `w = q`. -/
theorem derivable_refutedSegment : Nonempty (SDer true (esc :: Γref) [q]) :=
  derivable_distinguished

/-- The refuted segment is cut-free derivable (`GDeriv`), by the same derivation
read at `c = false`. -/
theorem gderiv_refutedSegment : GDeriv (esc :: Γref) [q] := by
  have h : Nonempty (SDer false (esc :: Γref) [q]) :=
    ⟨SDer.sImpL (x := p) (y := q) (Γ := esc :: Γref) (Δ := [q]) (Γ₁ := [p])
      (by simp [esc, escPrin, Γref]) (by simp [esc, escPrin, Γref])
      (SDer.ax (p := 0) (Γ := [p]) (Δ := p :: [q]) (by simp) (by simp))
      (SDer.ax (p := 1) (Γ := q :: [p]) (Δ := [q]) (by simp) (by simp))⟩
  exact (deriv_iff (c := false)).mpr h

/-- The refuted segment is valid.  Validity is therefore *not* the obstruction
to the fold's target transfer. -/
theorem sValid_refutedSegment : SValid (esc :: Γref) [q] := by
  obtain ⟨u⟩ := derivable_refutedSegment
  exact SDer.sound u

/-- **The component contains the escape principal, so the fold's witness tail is
forced to be empty**: any `Sref`-avoiding transfer at this target is exactly a
rank-zero `Sref`-avoiding derivation of the distinguished segment
`(p → q) :: [p] ⊢ [q]`. -/
theorem foldTransfer_refutedSegment_iff :
    FoldTransfer Sref Γref Δref esc q ↔ NoCopyDerivable Sref (esc :: Γref) [q] := by
  constructor
  · rintro ⟨Δ₁', hsub, hav, hD⟩
    have hI : escPrin ∈ Sref := by simp [Sref]
    have hnil : Δ₁' = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro v hv
      have hvI : v = escPrin := by
        have hmem : v ∈ Δref := hsub v hv
        simpa [Δref] using hmem
      exact hav escPrin hI (hvI ▸ hv)
    rw [hnil] at hD
    exact hD
  · rintro hD
    exact ⟨[], by simp, by simp, hD⟩

/-- **The transfer fails at the distinguished segment.**  The segment is
derivable, cut-free derivable and valid, but no rank-zero derivation avoids
`atom 0` in every explicit tail: the `→L` step that introduces `atom 1`
necessarily copies the antecedent `atom 0`.  This is
`GbMDLDeepUseFold.noCopy_atom0_of_atom1_mem` applied at the fold's own target. -/
theorem not_foldTransfer_refutedSegment : ¬ FoldTransfer Sref Γref Δref esc q := by
  intro H
  obtain ⟨u, hscrk, -, hnc⟩ := foldTransfer_refutedSegment_iff.mp H
  have hΓ : ∀ z ∈ (esc :: Γref),
      z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr rfl
    · rw [Γref, List.mem_singleton] at hz
      subst hz
      exact Or.inl rfl
  have hΔ : ∀ z ∈ ([q] : List Formula), (∃ p', z = Formula.atom p') ∨ z = Formula.bot := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact Or.inl ⟨1, rfl⟩
  exact noCopy_atom0_of_atom1_mem u hΓ hΔ hscrk (by simp [q]) (by simp [p, q])
    (hnc p (by simp [Sref]))

/-- The same failure in derivation form: no rank-zero `[atom 0]`-avoiding
derivation of `(p → q) :: [p] ⊢ [q]` exists, even though the component contains
one formula more than `GbMDLDeepUseFold.not_noCopyDerivable_distinguished`. -/
theorem not_noCopyDerivable_refutedSegment :
    ¬ NoCopyDerivable Sref (esc :: Γref) [q] :=
  fun hD => not_foldTransfer_refutedSegment (foldTransfer_refutedSegment_iff.mpr hD)

/-- **The direct extension of `not_noCopyDerivable_distinguished` to the fold's
target shape.**  With `Δ = []` the witness tail is forced to be empty by the
subset condition alone, so the target transfer at `Γ = [p]`, `Δ = []`,
`z = p → q`, `w = q` with the *distinguished* component `[atom 0]` is exactly the
rank-zero avoidance of the distinguished segment — which
`GbMDLDeepUseFold.not_noCopyDerivable_distinguished` refutes. -/
theorem foldTransfer_nilDelta_iff :
    FoldTransfer [p] [p] ([] : List Formula) esc q ↔
      NoCopyDerivable [p] (esc :: Γref) [q] := by
  constructor
  · rintro ⟨Δ₁', hsub, -, hD⟩
    have hnil : Δ₁' = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro v hv
      exact absurd (hsub v hv) (by simp)
    rw [hnil] at hD
    exact hD
  · rintro hD
    exact ⟨[], by simp, by simp, hD⟩

/-- **The distinguished target transfer fails with the distinguished
component**, at the exact segment of
`GbMDLDeepUseFold.not_noCopyDerivable_distinguished`. -/
theorem not_foldTransfer_nilDelta : ¬ FoldTransfer [p] [p] ([] : List Formula) esc q :=
  fun H => not_noCopyDerivable_distinguished (foldTransfer_nilDelta_iff.mp H)

/-- The rank-zero target transfer fails at the refuted segment. -/
theorem not_foldTargetTransfer_zero_refutedSegment :
    ¬ FoldTargetTransfer Sref 0 Γref Δref esc q :=
  fun H => not_foldTransfer_refutedSegment ((foldTargetTransfer_zero_iff_foldTransfer).mp H)

/-- **The data-free bridge premise is false.**  `FoldTransferAtAllTargets` — the
hypothesis of `GbMDLDeepUseFold.deepUseFoldResidual_of_foldTransfer` — quantifies
over targets no row data inhabits, and the distinguished segment is such a
target: with `S = [atom 0]`, `Γ = [atom 0]`, `Δ = []`, `z = atom 0 → atom 1`,
`w = atom 1` the target `(atom 0 → atom 1) :: [atom 0] ⊢ [atom 1]` is valid and
derivable, yet its rank-zero `[atom 0]`-avoiding transfer does not exist
(`not_foldTransfer_nilDelta`). -/
theorem not_foldTransferAtAllTargets : ¬ FoldTransferAtAllTargets := by
  intro H
  have h := H (S := [p]) (Γ := [p]) (Δ := ([] : List Formula)) (Δ₁ := []) (Δ' := [])
    (a := Formula.imp (Formula.atom 2) (Formula.atom 3))
    (x := Formula.atom 2) (y := Formula.atom 3) (z := esc) (w := q)
    rfl (by simp) (by simp)
  exact not_foldTransfer_nilDelta h

/-- **The conditional: a rank-zero residual instance at the refuted target
refutes the residual.**  All residual hypotheses are the row data below; since
the conclusion at rank zero is `FoldTransfer` at `(Sref, Γref, Δref, esc, q)` and
that transfer is refuted, `DeepUseFoldResidual` cannot hold at any such
instance.  Equivalently: every residual instance whose fold target is the
distinguished segment has `0 < scrk R'`. -/
theorem not_deepUseFoldResidual_of_refutedZeroInstance
    {Δ₁ Δ' : List Formula} {a x y : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δref)
    (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δref)
    (Q : SDer true (x :: Γref) (y :: Δ₁))
    (hm' : Formula.imp esc q ∈ Δref)
    (hsub' : ∀ v ∈ Δ', v ∈ Δref)
    (R' : SDer true (esc :: a :: Γref) (q :: Δ'))
    (hS : SatClS Sref (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δref) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R') ≤ 0)
    (hU : Uses a R') (hΓ : a ∉ Γref) (hΔ : a ∉ Δref) :
    ¬ DeepUseFoldResidual :=
  fun H => not_foldTransfer_refutedSegment
    (foldTransfer_of_deepUseFoldResidual_zeroRank H ha hm hsub Q hm' hsub' R'
      hS hR hU hΓ hΔ)

/-- **The rank index is doing real work at the refuted target.**  Any residual
instance whose fold target is the distinguished segment has a `→R` premise of
*positive* cut rank: at `scrk R' = 0` the residual's conclusion would be
`FoldTransfer` at `(Sref, Γref, Δref, esc, q)`, which is refuted.  This is the
constructive contrapositive of
`not_deepUseFoldResidual_of_refutedZeroInstance`. -/
theorem scrk_pos_of_refutedTarget_instance
    (H : DeepUseFoldResidual)
    {Δ₁ Δ' : List Formula} {a x y : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δref)
    (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δref)
    (Q : SDer true (x :: Γref) (y :: Δ₁))
    (hm' : Formula.imp esc q ∈ Δref)
    (hsub' : ∀ v ∈ Δ', v ∈ Δref)
    (R' : SDer true (esc :: a :: Γref) (q :: Δ'))
    (hS : SatClS Sref (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δref) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')))
    (hU : Uses a R') (hΓ : a ∉ Γref) (hΔ : a ∉ Δref) :
    0 < scrk (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R') :=
  Nat.pos_of_ne_zero (fun h0 =>
    not_deepUseFoldResidual_of_refutedZeroInstance ha hm hsub Q hm'
      hsub' R' hS (by omega) hU hΓ hΔ H)

/-! ## 4. The input-side reading of the refuted target

The remaining section records the exact relationship with the input-side
refutations of `GbMDLInput`/`GbMDLInputSat`:

* at `S = []` the fold's target transfer is validity
  (`foldTargetTransfer_nil_iff_sValid`), matching `GbMDLInput`'s semantic
  instances;
* the identity-tail translation of `GbMDLInput` fails `SatCl`
  (`fullTail_satCl_false`), and correspondingly a nonempty component forces the
  fold's witness *off* the wholesale tail: at the refuted data it forces the
  empty tail (`foldTransfer_refutedSegment_iff`), which is exactly a right-tail
  trim at the escape principal — the shape `right_tail_trim_false` refutes at the
  `Der` level;
* the fold's target lives at `z :: Γ`, i.e. the premise's `z :: a :: Γ` with the
  cut formula removed — a left trim across the cut formula, the shape
  `left_tail_trim_false` refutes at the `Der` level; the passive case closes it
  by erasure (`impRFold_of_notUses`), the essential case is the residual;
* `GbMDLInputSat`'s input closure `InputSatClS S` supplies a same-conclusion
  `S`-avoiding saturated derivation but no rank control, hence a target transfer
  at *some* rank only (`exists_foldTargetTransfer_of_inputSatClS`), and
  `SingleCut`/`InputTransfer` give cut-free derivability but not component
  avoidance; neither gives the rank-zero transfer the residual needs. -/

/-- **The input closure gives the fold's target transfer only at some rank.**
From any derivation of the target and `InputSatClS S` one obtains a saturated,
`S`-avoiding same-conclusion derivation, hence a `FoldTargetTransfer` at its own
cut rank — never at a prescribed one.  The conclusion-tail avoidance
(`∀ v ∈ S, v ∉ Δ'`) is a separate datum, supplied at a row instance by
`SatClS`'s `→R` component (`rootImpR_invariants`). -/
theorem exists_foldTargetTransfer_of_inputSatClS {S : List Formula} (H : InputSatClS S)
    {Γ Δ Δ' : List Formula} {z w : Formula}
    (h : Nonempty (SDer true (z :: Γ) (w :: Δ'))) (hsub : ∀ v ∈ Δ', v ∈ Δ)
    (hav : ∀ v ∈ S, v ∉ Δ') :
    ∃ k, FoldTargetTransfer S k Γ Δ z w := by
  obtain ⟨t⟩ := h
  obtain ⟨s, hsat, hnc⟩ := H t
  exact ⟨scrk s, Δ', s, hsub, hav, Nat.le_refl _, hsat, hnc⟩

end Scripture.Vedic.GbMDLDeepUseTransfer
