import Scripture.Vedic.GbMDLCutEssential

/-!
# Layer 3 — GbMDL: the `→L`-root essential shape, its branch content, and the
root-use census

`GbMDLCutEssential` reduced the `Cut`-root obligation to the essential shape
(`cutFoldObligation_iff_essential`) and closed it on the contraction side, in the
`→L`-root shape under the `→R`-premise tail closure `∀ b ∈ sub c, NoCopy b Q`
(`foldLeft_of_sImpL_root` / `foldRight_of_sImpL_root`), and unconditionally in
the `→L`-root shape when `c ∈ sub a`.  It left open the `→L`-root shape with
`c ∉ sub a` and failing `Q`-tail closure, the non-`→L` root shapes, and the deep
essential uses.  This module pins that shape to its exact content.

## What is proved

### §1. The row already supplies the closure on `sub a`

* `noCopy_Q_of_mem_sub_a` — from the row's outer closure (`NoCopy b L` for
  `b ∈ sub a`, where `L` is the `→R` node over `Q`), the `→R` premise avoids
  **every** `b ∈ sub a` in all its explicit tails.  So the `Q`-tail closure can
  fail only off `sub a`.

* `foldLeft_of_sImpL_root_of_off_sub` / `foldRight_of_sImpL_root_of_off_sub` —
  the two principal reductions of `GbMDLCutEssential` §2 at rank `k` from the
  **off-`sub a`** closure `∀ b ∈ sub c, b ∉ sub a → NoCopy b Q` alone; the
  on-`sub a` part is the row's own closure.
* `cutFold_of_both_sImpL_roots_of_off_sub` — the fold at rank `k` from the same
  off-`sub a` closure.
* `q_closure_of_sub_subset` — if every subformula of `c` is a subformula of `a`,
  the whole `Q`-tail closure holds; `cutFold_of_both_sImpL_roots_of_sub_subset` —
  the fold at rank `k` whenever `sub c ⊆ sub a`.  This strictly generalises the
  closed case `c ∈ sub a` (`GbMDLCutEssential.q_closure_of_mem_sub`), which is
  its instance by `sub_subset_of_mem_sub`.

### §2. The exact content of the open shape is a pair of branch obligations

The `→L`-root principal reduction at rank `k` consumes one derivation per fold
premise, and nothing else:

* `LeftBranch S k Γ Δ a c x y` — a derivation `x :: Γ ⊢ y :: c :: Δ` of cut rank
  `≤ k`, saturated, avoiding `sub c`, `sub a` (the retained cuts on `x` and `y`
  need it, as `sub x, sub y ⊆ sub a`) and the component `S` in every tail.
* `RightBranch S k Γ Δ a c x y` — dually `x :: c :: Γ ⊢ y :: Δ`.

* `foldLeft_of_leftBranch` — the left branch **is** the fold's first premise: cut
  `A` (widened to `Γ`) with the cut of the branch against `B` (widened to
  `y :: x :: Γ`).  The result carries the fold's `sub c` closure **and** the
  row's `sub a` closure.  No `Q`-tail closure enters.
* `foldRight_of_rightBranch` — the dual for the second premise.
* `foldLeft_of_leftBranch_premise` / `foldRight_of_rightBranch_premise` — the
  premise obligations alone (the exact `CutFold` content).
* `leftBranch_of_foldLeft_closed` / `rightBranch_of_foldRight_closed` — the
  converse direction is *weakening* (`SDer.mono`, `noCopy_mono_iff`): a fold
  premise carrying the row's `sub a` closure is a branch.
* `foldLeft_of_leftBranch_closed` / `foldRight_of_rightBranch_closed` — so on the
  row's data the fold's premise *with the row's own `sub a` closure* is
  **exactly** the corresponding branch.
* `leftTail_of_premise` / `rightTail_of_premise` — the shape-independent half:
  the fold's premises *always* yield tail-disciplined derivations of the two
  branch sequents, so `leftTail_of_cutFold` / `rightTail_of_cutFold`: in **every**
  root shape the fold contains the two tail-disciplined branch sequents.  The
  `→L`-at-`a` shape is the one where the converse construction is available.
* `cutFold_of_sImpL_root_of_branch` — both inner premises rooted at `→L` at `a`:
  the fold at rank `k` from the two branches.
* `cutFold_of_leftBranch_of_notUses_right` /
  `cutFold_of_rightBranch_of_notUses_left` — one premise rooted at `→L` at `a`
  (branch), the other passive (`foldLeft_of_passive` / `foldRight_of_passive` at
  the same rank).
* `leftBranch_of_off_sub` / `rightBranch_of_off_sub` — the off-`sub a` closure
  gives both branches (`Q` widened to `c :: Δ`), so §1's theorems are the
  closure-side instances of §2's:
  `cutFold_of_sImpL_root_of_off_sub`,
  `cutFold_of_left_sImpL_root_of_off_sub_of_notUses_right`,
  `cutFold_of_right_sImpL_root_of_off_sub_of_notUses_left`.

### §3. The root-use census: only `→L` and `→R` at `a`

* `usesRoot_sImpL_mem` / `usesRoot_sImpR_mem` — a root use of `a = x → y` at
  `→L` puts `x → y` in the conclusion's left context, at `→R` in its right
  context (in the row's shape: `a ∈ c :: Δ`).
* `not_usesRoot_sCut` — the cut root carries no root use.
* `not_uses_ax_imp` / `not_uses_botL_imp` — no use of an implication at a leaf.
* `usesBelow_of_uses_sFour_imp`, `..._sT_imp`, `..._sMon_imp`, `..._sD1_imp`,
  `..._sD2_imp`, `uses_of_sCut_imp` — at a box, modal or internal-cut root the
  use of an implication is necessarily **below** the root.  Hence every
  non-`→L`, non-`→R` root shape of the essential case is a `UsesBelow` shape;
  the only root-use shapes are `→L` at `a` (§1–§2) and `→R` at `a` (where
  `a ∈ c :: Δ`).

### §4. The frontier instance is a branch instance

`es_leftBranch` / `es_rightBranch`: `GbMDLCutEssential`'s inhabited instance
satisfies both branches at rank `≤ 1` — even though its `Q`-tail closure fails
there (`es_no_q_closure`).  So the branch route is **not** the closure route: it
is non-vacuous at the open shape, and the instance's fold is re-derived from the
branches (`es_cutFold_via_branch`) rather than from ad-hoc closed premises.  The
packaged statement is `es_frontier`.

## What remains, exactly

1. **The branch obligations are not decided.**  `LeftBranch`/`RightBranch` are
   derivational existence statements at the two fixed sequents
   `x :: Γ ⊢ y :: c :: Δ` and `x :: c :: Γ ⊢ y :: Δ`; the rank axis is not the
   obstruction there (a cut-free derivation exists at rank `0` whenever the
   sequent is derivable, and `leftTail_of_cutFold` shows the fold already
   contains those sequents), so the remaining content is exactly the **tail
   discipline** `NoCopy` over `sub c ∪ sub a ∪ S` in those derivations.  Whether
   the row's data imply the discipline is not decided here: no counterexample is
   constructed and no uniform construction is known.
2. **The `→R`-at-`a` root shape.**  There `a ∈ c :: Δ`; `c = a` is the closed
   case (`GbMDLCutRoot.cutFold_of_inner_eq`), while `a ∈ Δ` (with `a ≠ c`) is
   undecided: the branch obligations are a necessary condition, but the branch
   *construction* consumes the `→L` decomposition of `R1`, so no sufficiency
   theorem is available for this shape.
3. **Deep uses (`UsesBelow`).**  §3 proves every box/modal/leaf/internal-cut
   root of `R1` puts the use of `a` strictly below the root, so the erasure route
   (`foldLeft_of_passive`) is unavailable and the fold premise is a genuinely new
   derivation obligation.  Whether the deep-use shape reduces to the root-use
   shape (by descending to the first node whose principal is `a`) is not decided;
   the rank axis is not the obstruction (`foldPremises_rank_zero`), only the tail
   discipline is.

**Frontier sentence.**  The `→L`-root shape's fold at rank `k` is, on the row's
data, exactly its two branch obligations — derivations `x :: Γ ⊢ y :: c :: Δ` and
`x :: c :: Γ ⊢ y :: Δ` at rank `k` avoiding `sub c ∪ sub a ∪ S`
(`foldLeft_of_leftBranch` / `foldRight_of_rightBranch` with
`leftBranch_of_foldLeft_closed` / `rightBranch_of_foldRight_closed`), the two
branch sequents are a necessary condition of the fold in **every** root shape
(`leftTail_of_cutFold`, `rightTail_of_cutFold`), the row
itself supplies the `Q`-tail closure on `sub a` so the off-`sub a` closure
suffices (`noCopy_Q_of_mem_sub_a`,
`cutFold_of_both_sImpL_roots_of_off_sub`), the closure is needed only for
`sub c \ sub a` and follows from `sub c ⊆ sub a` (`q_closure_of_sub_subset`,
`cutFold_of_both_sImpL_roots_of_sub_subset`), a root use of an implication occurs
only at `→L` or `→R` (`usesRoot_sImpL_mem`, `usesRoot_sImpR_mem`,
`not_usesRoot_sCut`, and the `usesBelow_of_uses_…` census), and the frontier
instance satisfies both branches while failing the `Q`-tail closure
(`es_leftBranch`, `es_rightBranch`, `es_cutFold_via_branch`), so the open shape
is exactly the tail discipline on the two branch sequents, with no
counterexample and no uniform construction known.

## Build order

1. §1's `noCopy_Q_of_mem_sub_a`, the two off-`sub a` principal reductions, their
   combined fold, and the `sub c ⊆ sub a` corollaries.
2. §2's branch definitions, the two constructions (with the `sub a` closure), the
   premise corollaries, the widening converses and the exact-content equivalences
   `foldLeft_of_leftBranch_closed` / `foldRight_of_rightBranch_closed`, the
   combined and mixed branch folds, and the off-`sub a` instances.
3. §3's census.
4. §4's instance: `esX`, `esY`, `esW1`, `esW2`, their closures,
   `es_leftBranch`, `es_rightBranch`, `es_cutFold_via_branch`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLEssentialRoot

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutEssential

/-! ## 1. The row's own tail closure on `sub a`, and its off-`sub a` remainder -/

/-- **The `→R` premise avoids `sub a` in all its explicit tails.**  The row's
outer closure gives `NoCopy b L` for every `b ∈ sub a`, and `L` is the `→R` node
over `Q`; `noCopy_sImpR_iff` unfolds this to `b ∉ Δ₁ ∧ NoCopy b Q`.  So the
`Q`-tail closure of `GbMDLCutEssential` §2 can fail only for
`b ∈ sub c \ sub a`. -/
theorem noCopy_Q_of_mem_sub_a {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2))) :
    ∀ b ∈ sub a, NoCopy b Q := by
  obtain ⟨-, -, -, -, -, -, hsubA, -⟩ := cutRoot_invariants hS
  intro b hb
  exact ((noCopy_sImpR_iff (a := b)).mp (hsubA b hb).1).2

/-- **The fold's first premise at rank `k` from the off-`sub a` closure.**  This
is `GbMDLCutEssential.foldLeft_of_sImpL_root` with the whole `Q`-tail closure
replaced by its off-`sub a` part: for `b ∈ sub c ∩ sub a` the row supplies
`NoCopy b Q` by `noCopy_Q_of_mem_sub_a`. -/
theorem foldLeft_of_sImpL_root_of_off_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1 :=
  foldLeft_of_sImpL_root ha hm hsub Q hm₁ hsub₁ A B R2 hS hL hR hrank
    (fun b hb => by
      by_cases hba : b ∈ sub a
      · exact noCopy_Q_of_mem_sub_a Q
          (R1 := SDer.sImpL hm₁ hsub₁ A B) (R2 := R2) hS b hba
      · exact hq b hb hba)

/-- **The fold's second premise at rank `k` from the off-`sub a` closure.**  Dual
to `foldLeft_of_sImpL_root_of_off_sub`. -/
theorem foldRight_of_sImpL_root_of_off_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2 :=
  foldRight_of_sImpL_root ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hL hR hrank
    (fun b hb => by
      by_cases hba : b ∈ sub a
      · exact noCopy_Q_of_mem_sub_a Q (R1 := R1)
          (R2 := SDer.sImpL hm₂ hsub₂ A2 B2) hS b hba
      · exact hq b hb hba)

/-- **The fold at rank `k` in the `→L`-root shape from the off-`sub a` closure.**
`GbMDLCutEssential.cutFold_of_both_sImpL_roots` with the closure weakened to its
off-`sub a` part. -/
theorem cutFold_of_both_sImpL_roots_of_off_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B)
      (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    CutFold S k Γ Δ c :=
  cutFold_of_both_sImpL_roots ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hL hR hrank
    (fun b hb => by
      by_cases hba : b ∈ sub a
      · exact noCopy_Q_of_mem_sub_a Q
          (R1 := SDer.sImpL hm₁ hsub₁ A B)
          (R2 := SDer.sImpL hm₂ hsub₂ A2 B2) hS b hba
      · exact hq b hb hba)

/-- **The `Q`-tail closure holds whenever `sub c ⊆ sub a`.**  Every subformula
of `c` is then a subformula of `a`, and the row closes the closure there.  This
generalises `GbMDLCutEssential.q_closure_of_mem_sub`, whose hypothesis `c ∈ sub a`
implies the inclusion by `sub_subset_of_mem_sub`. -/
theorem q_closure_of_sub_subset {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2)))
    (hsc : ∀ b ∈ sub c, b ∈ sub a) : ∀ b ∈ sub c, NoCopy b Q :=
  fun b hb => noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b (hsc b hb)

/-- **The fold at rank `k` in the `→L`-root shape whenever `sub c ⊆ sub a`.**
The closure hypothesis of `GbMDLCutEssential.cutFold_of_both_sImpL_roots` is
discharged by the inclusion. -/
theorem cutFold_of_both_sImpL_roots_of_sub_subset {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B)
      (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hsc : ∀ b ∈ sub c, b ∈ sub a) :
    CutFold S k Γ Δ c :=
  cutFold_of_both_sImpL_roots ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hL hR hrank
    (q_closure_of_sub_subset Q
      (R1 := SDer.sImpL hm₁ hsub₁ A B)
      (R2 := SDer.sImpL hm₂ hsub₂ A2 B2) hS hsc)

/-! ## 2. The branch obligations and their exact content -/

/-- The **left branch** of the `→L`-root principal reduction: a derivation
`x :: Γ ⊢ y :: c :: Δ` at cut rank `≤ k` avoiding `sub c`, `sub a` and the
component `S` in every explicit tail.  The `sub a` part is what the cuts on `x`
and `y` retained by the construction need (`sub x, sub y ⊆ sub a`). -/
def LeftBranch (S : List Formula) (k : Nat) (Γ Δ : List Formula) (a c : Formula)
    (x y : Formula) : Prop :=
  ∃ W : SDer true (x :: Γ) (y :: c :: Δ),
    scrk W ≤ k ∧ SatCl W ∧ (∀ b ∈ sub c, NoCopy b W) ∧
      (∀ b ∈ sub a, NoCopy b W) ∧ NoCopyAll S W

/-- The **right branch**: a derivation `x :: c :: Γ ⊢ y :: Δ` at cut rank `≤ k`
avoiding `sub c`, `sub a` and `S` in every explicit tail. -/
def RightBranch (S : List Formula) (k : Nat) (Γ Δ : List Formula) (a c : Formula)
    (x y : Formula) : Prop :=
  ∃ W : SDer true (x :: c :: Γ) (y :: Δ),
    scrk W ≤ k ∧ SatCl W ∧ (∀ b ∈ sub c, NoCopy b W) ∧
      (∀ b ∈ sub a, NoCopy b W) ∧ NoCopyAll S W

/-- **The left branch is the fold's first premise at rank `k`.**  The branch `W`
is spliced between `A` and `B`:
`U1 = cut (A widened to Γ) (cut W (B widened to y :: x :: Γ))`.  The cuts on `x`
and on `y` have ranks `≤ k` (`rank x, rank y ≤ k` from `rank a = k + 1`), the
closure over `sub x, sub y ⊆ sub a` is the branch's `sub a` part together with
the row's closure at `A`, `B`, and the fold's `sub c` closure is the inner
closure at `A`, `B` together with the branch's `sub c` part.  The constructed
premise moreover carries the row's `sub a` closure. -/
theorem foldLeft_of_leftBranch {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1)
    (hbr : LeftBranch S k Γ Δ a c x y) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ (∀ b ∈ sub a, NoCopy b U1) ∧
      NoCopyAll S U1 := by
  subst ha
  obtain ⟨-, hclR1, -, -, hnR1, -, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hR1k : scrk (SDer.sImpL hm₁ hsub₁ A B) ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  have hAk : scrk A ≤ k := by
    have h := hR1k
    rw [scrk_sImpL] at h
    omega
  have hBk : scrk B ≤ k := by
    have h := hR1k
    rw [scrk_sImpL] at h
    omega
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ rfl hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ rfl hrank
  have hncR1a : NoCopy (Formula.imp x y) (SDer.sImpL hm₁ hsub₁ A B) :=
    (hsubA _ (self_mem_sub _)).2.1
  obtain ⟨hnaΓ₁, -, -⟩ := (noCopy_sImpL_iff (a := Formula.imp x y)).mp hncR1a
  have hsubΓ : ∀ z ∈ Γ₁, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub₁ hnaΓ₁
  obtain ⟨W, hWk, hWsat, hWnc, hWna, hWnS⟩ := hbr
  have hBΓ : ∀ z ∈ y :: Γ₁, z ∈ y :: x :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_cons_of_mem x (hsubΓ z hz))
  let A'' : SDer true Γ (x :: c :: Δ) := SDer.mono A hsubΓ (fun v hv => hv)
  let B' : SDer true (y :: x :: Γ) (c :: Δ) := SDer.mono B hBΓ (fun v hv => hv)
  let V : SDer true (x :: Γ) (c :: Δ) := SDer.sCut rfl W B'
  let U1 : SDer true Γ (c :: Δ) := SDer.sCut rfl A'' V
  have hVk : scrk V ≤ k := by
    have h : scrk V = max (max (scrk W) (scrk B)) (rank y) := by
      simp only [V, B', scrk_sCut, scrk_mono]
    omega
  have hU1k : scrk U1 ≤ k := by
    have h : scrk U1 = max (max (scrk A) (scrk V)) (rank x) := by
      simp only [U1, A'', scrk_sCut, scrk_mono]
    omega
  refine ⟨U1, hU1k, ?_, ?_, ?_, ?_⟩
  · refine (satCl_cut rfl A'' V).mpr ⟨?_, ?_, ?_⟩
    · intro b hb
      have hbA : b ∈ sub (Formula.imp x y) := sub_imp_left hb
      have hncR1b : NoCopy b (SDer.sImpL hm₁ hsub₁ A B) := (hsubA b hbA).2.1
      obtain ⟨-, hncA, hncB⟩ := (noCopy_sImpL_iff (a := b)).mp hncR1b
      exact ⟨(noCopy_mono_iff (a := b) A hsubΓ (fun v hv => hv)).mpr hncA,
        (noCopy_sCut_iff rfl W B').mpr
          ⟨hWna b hbA,
            (noCopy_mono_iff (a := b) B hBΓ (fun v hv => hv)).mpr hncB⟩⟩
    · exact (satCl_mono_iff A hsubΓ (fun v hv => hv)).mpr
        ((satCl_sImpL).mp hclR1).1
    · refine (satCl_cut rfl W B').mpr ⟨?_, hWsat, ?_⟩
      · intro b hb
        have hbA : b ∈ sub (Formula.imp x y) := sub_imp_right hb
        have hncR1b : NoCopy b (SDer.sImpL hm₁ hsub₁ A B) := (hsubA b hbA).2.1
        have hncB : NoCopy b B := (noCopy_sImpL_iff (a := b)).mp hncR1b |>.2.2
        exact ⟨hWna b hbA,
          (noCopy_mono_iff (a := b) B hBΓ (fun v hv => hv)).mpr hncB⟩
      · exact (satCl_mono_iff B hBΓ (fun v hv => hv)).mpr
          ((satCl_sImpL).mp hclR1).2
  · intro b hb
    have hncR1b : NoCopy b (SDer.sImpL hm₁ hsub₁ A B) := (hsubC b hb).1
    obtain ⟨-, hncA, hncB⟩ := (noCopy_sImpL_iff (a := b)).mp hncR1b
    exact (noCopy_sCut_iff rfl A'' V).mpr
      ⟨(noCopy_mono_iff (a := b) A hsubΓ (fun v hv => hv)).mpr hncA,
        (noCopy_sCut_iff rfl W B').mpr
          ⟨hWnc b hb,
            (noCopy_mono_iff (a := b) B hBΓ (fun v hv => hv)).mpr hncB⟩⟩
  · intro b hb
    have hncR1b : NoCopy b (SDer.sImpL hm₁ hsub₁ A B) := (hsubA b hb).2.1
    obtain ⟨-, hncA, hncB⟩ := (noCopy_sImpL_iff (a := b)).mp hncR1b
    exact (noCopy_sCut_iff rfl A'' V).mpr
      ⟨(noCopy_mono_iff (a := b) A hsubΓ (fun v hv => hv)).mpr hncA,
        (noCopy_sCut_iff rfl W B').mpr
          ⟨hWna b hb,
            (noCopy_mono_iff (a := b) B hBΓ (fun v hv => hv)).mpr hncB⟩⟩
  · refine (noCopyAll_cut_iff rfl A'' V).mpr ⟨?_, ?_⟩
    · intro z hz
      exact (noCopy_mono_iff (a := z) A hsubΓ (fun v hv => hv)).mpr
        (((noCopy_sImpL_iff (a := z)).mp (hnR1 z hz)).2.1)
    · refine (noCopyAll_cut_iff rfl W B').mpr ⟨hWnS, ?_⟩
      intro z hz
      exact (noCopy_mono_iff (a := z) B hBΓ (fun v hv => hv)).mpr
        (((noCopy_sImpL_iff (a := z)).mp (hnR1 z hz)).2.2)

/-- **The right branch is the fold's second premise at rank `k`.**  Dual to
`foldLeft_of_leftBranch`: `U2 = cut (A2 widened to c :: Γ) (cut W (B2 widened to
y :: x :: c :: Γ))`, where `W : x :: c :: Γ ⊢ y :: Δ`. -/
theorem foldRight_of_rightBranch {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hbr : RightBranch S k Γ Δ a c x y) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ (∀ b ∈ sub a, NoCopy b U2) ∧
      NoCopyAll S U2 := by
  subst ha
  obtain ⟨-, -, hclR2, -, -, hnR2, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hR2k : scrk (SDer.sImpL hm₂ hsub₂ A2 B2) ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  have hA2k : scrk A2 ≤ k := by
    have h := hR2k
    rw [scrk_sImpL] at h
    omega
  have hB2k : scrk B2 ≤ k := by
    have h := hR2k
    rw [scrk_sImpL] at h
    omega
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ rfl hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ rfl hrank
  have hncR2a : NoCopy (Formula.imp x y) (SDer.sImpL hm₂ hsub₂ A2 B2) :=
    (hsubA _ (self_mem_sub _)).2.2
  obtain ⟨hnaΓ₂, -, -⟩ := (noCopy_sImpL_iff (a := Formula.imp x y)).mp hncR2a
  have hsubΓ₂ : ∀ z ∈ Γ₂, z ∈ c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp (hsub₂ z hz) with heq | hz'
    · exact heq.symm ▸ List.mem_cons_self
    · rcases List.mem_cons.mp hz' with heq | hz''
      · exact absurd (heq.symm ▸ hz) hnaΓ₂
      · exact List.mem_cons_of_mem c hz''
  obtain ⟨W, hWk, hWsat, hWnc, hWna, hWnS⟩ := hbr
  have hBΓ : ∀ z ∈ y :: Γ₂, z ∈ y :: x :: c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_cons_of_mem x (hsubΓ₂ z hz))
  let A2' : SDer true (c :: Γ) (x :: Δ) := SDer.mono A2 hsubΓ₂ (fun v hv => hv)
  let B2' : SDer true (y :: x :: c :: Γ) Δ := SDer.mono B2 hBΓ (fun v hv => hv)
  let V : SDer true (x :: c :: Γ) Δ := SDer.sCut rfl W B2'
  let U2 : SDer true (c :: Γ) Δ := SDer.sCut rfl A2' V
  have hVk : scrk V ≤ k := by
    have h : scrk V = max (max (scrk W) (scrk B2)) (rank y) := by
      simp only [V, B2', scrk_sCut, scrk_mono]
    omega
  have hU2k : scrk U2 ≤ k := by
    have h : scrk U2 = max (max (scrk A2) (scrk V)) (rank x) := by
      simp only [U2, A2', scrk_sCut, scrk_mono]
    omega
  refine ⟨U2, hU2k, ?_, ?_, ?_, ?_⟩
  · refine (satCl_cut rfl A2' V).mpr ⟨?_, ?_, ?_⟩
    · intro b hb
      have hbA : b ∈ sub (Formula.imp x y) := sub_imp_left hb
      have hncR2b : NoCopy b (SDer.sImpL hm₂ hsub₂ A2 B2) := (hsubA b hbA).2.2
      obtain ⟨-, hncA2, hncB2⟩ := (noCopy_sImpL_iff (a := b)).mp hncR2b
      exact ⟨(noCopy_mono_iff (a := b) A2 hsubΓ₂ (fun v hv => hv)).mpr hncA2,
        (noCopy_sCut_iff rfl W B2').mpr
          ⟨hWna b hbA,
            (noCopy_mono_iff (a := b) B2 hBΓ (fun v hv => hv)).mpr hncB2⟩⟩
    · exact (satCl_mono_iff A2 hsubΓ₂ (fun v hv => hv)).mpr
        ((satCl_sImpL).mp hclR2).1
    · refine (satCl_cut rfl W B2').mpr ⟨?_, hWsat, ?_⟩
      · intro b hb
        have hbA : b ∈ sub (Formula.imp x y) := sub_imp_right hb
        have hncR2b : NoCopy b (SDer.sImpL hm₂ hsub₂ A2 B2) := (hsubA b hbA).2.2
        have hncB2 : NoCopy b B2 := (noCopy_sImpL_iff (a := b)).mp hncR2b |>.2.2
        exact ⟨hWna b hbA,
          (noCopy_mono_iff (a := b) B2 hBΓ (fun v hv => hv)).mpr hncB2⟩
      · exact (satCl_mono_iff B2 hBΓ (fun v hv => hv)).mpr
          ((satCl_sImpL).mp hclR2).2
  · intro b hb
    have hncR2b : NoCopy b (SDer.sImpL hm₂ hsub₂ A2 B2) := (hsubC b hb).2
    obtain ⟨-, hncA2, hncB2⟩ := (noCopy_sImpL_iff (a := b)).mp hncR2b
    exact (noCopy_sCut_iff rfl A2' V).mpr
      ⟨(noCopy_mono_iff (a := b) A2 hsubΓ₂ (fun v hv => hv)).mpr hncA2,
        (noCopy_sCut_iff rfl W B2').mpr
          ⟨hWnc b hb,
            (noCopy_mono_iff (a := b) B2 hBΓ (fun v hv => hv)).mpr hncB2⟩⟩
  · intro b hb
    have hncR2b : NoCopy b (SDer.sImpL hm₂ hsub₂ A2 B2) := (hsubA b hb).2.2
    obtain ⟨-, hncA2, hncB2⟩ := (noCopy_sImpL_iff (a := b)).mp hncR2b
    exact (noCopy_sCut_iff rfl A2' V).mpr
      ⟨(noCopy_mono_iff (a := b) A2 hsubΓ₂ (fun v hv => hv)).mpr hncA2,
        (noCopy_sCut_iff rfl W B2').mpr
          ⟨hWna b hb,
            (noCopy_mono_iff (a := b) B2 hBΓ (fun v hv => hv)).mpr hncB2⟩⟩
  · refine (noCopyAll_cut_iff rfl A2' V).mpr ⟨?_, ?_⟩
    · intro z hz
      exact (noCopy_mono_iff (a := z) A2 hsubΓ₂ (fun v hv => hv)).mpr
        (((noCopy_sImpL_iff (a := z)).mp (hnR2 z hz)).2.1)
    · refine (noCopyAll_cut_iff rfl W B2').mpr ⟨hWnS, ?_⟩
      intro z hz
      exact (noCopy_mono_iff (a := z) B2 hBΓ (fun v hv => hv)).mpr
        (((noCopy_sImpL_iff (a := z)).mp (hnR2 z hz)).2.2)

/-- **The left branch gives the fold's first premise at rank `k`** (the exact
`CutFold` content, without the extra `sub a` closure). -/
theorem foldLeft_of_leftBranch_premise {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1)
    (hbr : LeftBranch S k Γ Δ a c x y) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1 := by
  obtain ⟨U1, h1, h2, h3, -, h5⟩ :=
    foldLeft_of_leftBranch ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank hbr
  exact ⟨U1, h1, h2, h3, h5⟩

/-- **The right branch gives the fold's second premise at rank `k`.** -/
theorem foldRight_of_rightBranch_premise {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hbr : RightBranch S k Γ Δ a c x y) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2 := by
  obtain ⟨U2, h1, h2, h3, -, h5⟩ :=
    foldRight_of_rightBranch ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hR hrank hbr
  exact ⟨U2, h1, h2, h3, h5⟩

/-- **The converse by weakening**: a fold premise carrying the row's `sub a`
closure is a left branch — weaken it to `x :: Γ ⊢ y :: c :: Δ`; `mono` keeps
every explicit tail, so both closure groups are inherited. -/
theorem leftBranch_of_foldLeft_closed {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {U1 : SDer true Γ (c :: Δ)}
    (h1 : scrk U1 ≤ k) (hcl : SatCl U1)
    (hnc : ∀ b ∈ sub c, NoCopy b U1) (hna : ∀ b ∈ sub a, NoCopy b U1)
    (hnS : NoCopyAll S U1) :
    LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.mono U1 (fun z hz => List.mem_cons_of_mem x hz)
    (fun z hz => List.mem_cons_of_mem y hz), ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact h1
  · exact (satCl_mono_iff U1 (fun z hz => List.mem_cons_of_mem x hz)
      (fun z hz => List.mem_cons_of_mem y hz)).mpr hcl
  · intro b hb
    exact (noCopy_mono_iff (a := b) U1 (fun z hz => List.mem_cons_of_mem x hz)
      (fun z hz => List.mem_cons_of_mem y hz)).mpr (hnc b hb)
  · intro b hb
    exact (noCopy_mono_iff (a := b) U1 (fun z hz => List.mem_cons_of_mem x hz)
      (fun z hz => List.mem_cons_of_mem y hz)).mpr (hna b hb)
  · exact (noCopyAll_mono_iff U1 (fun z hz => List.mem_cons_of_mem x hz)
      (fun z hz => List.mem_cons_of_mem y hz)).mpr hnS

/-- **The dual converse**: a fold second premise carrying the `sub a` closure is
a right branch. -/
theorem rightBranch_of_foldRight_closed {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {U2 : SDer true (c :: Γ) Δ}
    (h1 : scrk U2 ≤ k) (hcl : SatCl U2)
    (hnc : ∀ b ∈ sub c, NoCopy b U2) (hna : ∀ b ∈ sub a, NoCopy b U2)
    (hnS : NoCopyAll S U2) :
    RightBranch S k Γ Δ a c x y := by
  have hΓx : ∀ z ∈ c :: Γ, z ∈ x :: c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_of_mem x List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)
  have hΔy : ∀ z ∈ Δ, z ∈ y :: Δ := fun z hz => List.mem_cons_of_mem y hz
  refine ⟨SDer.mono U2 hΓx hΔy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact h1
  · exact (satCl_mono_iff U2 hΓx hΔy).mpr hcl
  · intro b hb
    exact (noCopy_mono_iff (a := b) U2 hΓx hΔy).mpr (hnc b hb)
  · intro b hb
    exact (noCopy_mono_iff (a := b) U2 hΓx hΔy).mpr (hna b hb)
  · exact (noCopyAll_mono_iff U2 hΓx hΔy).mpr hnS

/-- **The fold's first premise is, in *every* root shape, a tail-disciplined
derivation of the branch sequent.**  Weakening `U1 : Γ ⊢ c :: Δ` to
`x :: Γ ⊢ y :: c :: Δ` keeps every explicit tail (`noCopy_mono_iff`), so the
fold's `sub c` closure and the component are inherited.  This is the
shape-independent half of §2's exact content; the `→L`-root shape is exactly
where the converse (`foldLeft_of_leftBranch`) holds. -/
theorem leftTail_of_premise {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {c x y : Formula} {U1 : SDer true Γ (c :: Δ)}
    (h1 : scrk U1 ≤ k) (hcl : SatCl U1)
    (hnc : ∀ b ∈ sub c, NoCopy b U1) (hnS : NoCopyAll S U1) :
    ∃ W : SDer true (x :: Γ) (y :: c :: Δ), scrk W ≤ k ∧ SatCl W ∧
      (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W := by
  have hΓ : ∀ z ∈ Γ, z ∈ x :: Γ := fun z hz => List.mem_cons_of_mem x hz
  have hΔ : ∀ z ∈ c :: Δ, z ∈ y :: c :: Δ := fun z hz => List.mem_cons_of_mem y hz
  refine ⟨SDer.mono U1 hΓ hΔ, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact h1
  · exact (satCl_mono_iff U1 hΓ hΔ).mpr hcl
  · intro b hb
    exact (noCopy_mono_iff (a := b) U1 hΓ hΔ).mpr (hnc b hb)
  · exact (noCopyAll_mono_iff U1 hΓ hΔ).mpr hnS

/-- The dual: the fold's second premise yields `x :: c :: Γ ⊢ y :: Δ`. -/
theorem rightTail_of_premise {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {c x y : Formula} {U2 : SDer true (c :: Γ) Δ}
    (h1 : scrk U2 ≤ k) (hcl : SatCl U2)
    (hnc : ∀ b ∈ sub c, NoCopy b U2) (hnS : NoCopyAll S U2) :
    ∃ W : SDer true (x :: c :: Γ) (y :: Δ), scrk W ≤ k ∧ SatCl W ∧
      (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W := by
  have hΓ : ∀ z ∈ c :: Γ, z ∈ x :: c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_of_mem x List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)
  have hΔ : ∀ z ∈ Δ, z ∈ y :: Δ := fun z hz => List.mem_cons_of_mem y hz
  refine ⟨SDer.mono U2 hΓ hΔ, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact h1
  · exact (satCl_mono_iff U2 hΓ hΔ).mpr hcl
  · intro b hb
    exact (noCopy_mono_iff (a := b) U2 hΓ hΔ).mpr (hnc b hb)
  · exact (noCopyAll_mono_iff U2 hΓ hΔ).mpr hnS

/-- **In every root shape the `Cut`-root fold contains the left branch
sequent.** -/
theorem leftTail_of_cutFold {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {c x y : Formula} (H : CutFold S k Γ Δ c) :
    ∃ W : SDer true (x :: Γ) (y :: c :: Δ), scrk W ≤ k ∧ SatCl W ∧
      (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W := by
  obtain ⟨U1, U2, h1, h2, hc1, hc2, hclos, hn1, hn2⟩ := H
  exact leftTail_of_premise h1 hc1 (fun b hb => (hclos b hb).1) hn1

/-- **In every root shape the `Cut`-root fold contains the right branch
sequent.** -/
theorem rightTail_of_cutFold {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {c x y : Formula} (H : CutFold S k Γ Δ c) :
    ∃ W : SDer true (x :: c :: Γ) (y :: Δ), scrk W ≤ k ∧ SatCl W ∧
      (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W := by
  obtain ⟨U1, U2, h1, h2, hc1, hc2, hclos, hn1, hn2⟩ := H
  exact rightTail_of_premise h2 hc2 (fun b hb => (hclos b hb).2) hn2

/-- **The fold's first premise with the row's `sub a` closure is exactly the
left branch.** -/
theorem foldLeft_of_leftBranch_closed {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1) :
    (LeftBranch S k Γ Δ a c x y ↔
      ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
        (∀ b ∈ sub c, NoCopy b U1) ∧ (∀ b ∈ sub a, NoCopy b U1) ∧
        NoCopyAll S U1) := by
  constructor
  · intro hbr
    exact foldLeft_of_leftBranch ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank hbr
  · rintro ⟨U1, h1, hcl, hnc, hna, hnS⟩
    exact leftBranch_of_foldLeft_closed h1 hcl hnc hna hnS

/-- **The fold's second premise with the row's `sub a` closure is exactly the
right branch.** -/
theorem foldRight_of_rightBranch_closed {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1) :
    (RightBranch S k Γ Δ a c x y ↔
      ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
        (∀ b ∈ sub c, NoCopy b U2) ∧ (∀ b ∈ sub a, NoCopy b U2) ∧
        NoCopyAll S U2) := by
  constructor
  · intro hbr
    exact foldRight_of_rightBranch ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hR hrank hbr
  · rintro ⟨U2, h1, hcl, hnc, hna, hnS⟩
    exact rightBranch_of_foldRight_closed h1 hcl hnc hna hnS

/-- **The fold at rank `k` when both inner premises are rooted at `→L` at `a`,
from the two branches.**  No `Q`-tail closure and no rank step. -/
theorem cutFold_of_sImpL_root_of_branch {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B)
      (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hbrL : LeftBranch S k Γ Δ a c x y) (hbrR : RightBranch S k Γ Δ a c x y) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, hna1⟩ :=
    foldLeft_of_leftBranch_premise ha hm hsub Q hm₁ hsub₁ A B
      (SDer.sImpL hm₂ hsub₂ A2 B2) hS hR hrank hbrL
  obtain ⟨U2, h2, hc2, hn2, hna2⟩ :=
    foldRight_of_rightBranch_premise ha hm hsub Q (SDer.sImpL hm₁ hsub₁ A B)
      hm₂ hsub₂ A2 B2 hS hR hrank hbrR
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, hna1, hna2⟩

/-- **The fold at rank `k` from the left branch when the inner right premise is
passive.** -/
theorem cutFold_of_leftBranch_of_notUses_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1)
    (hbrL : LeftBranch S k Γ Δ a c x y)
    (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, hna1⟩ :=
    foldLeft_of_leftBranch_premise ha hm hsub Q hm₁ hsub₁ A B R2
      hS hR hrank hbrL
  obtain ⟨U2, h2, hc2, hn2, hna2⟩ := foldRight_of_passive hS hR hnot
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, hna1, hna2⟩

/-- **The dual fold at rank `k` from the right branch with a passive inner left
premise.** -/
theorem cutFold_of_rightBranch_of_notUses_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hbrR : RightBranch S k Γ Δ a c x y)
    (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c := by
  obtain ⟨U2, h2, hc2, hn2, hna2⟩ :=
    foldRight_of_rightBranch_premise ha hm hsub Q R1 hm₂ hsub₂ A2 B2
      hS hR hrank hbrR
  obtain ⟨U1, h1, hc1, hn1, hna1⟩ := foldLeft_of_passive hS hR hnot
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, hna1, hna2⟩

/-- **The left branch of the off-`sub a` closure**: `Q` widened to the landing
context `x :: Γ ⊢ y :: c :: Δ` is a left branch.  The widening needs
`Δ₁ ⊆ c :: Δ`, which the row supplies (`a ∉ Δ₁` on `sub a`). -/
theorem leftBranch_of_off_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    LeftBranch S k Γ Δ a c x y := by
  obtain ⟨hclL, -, -, hnL, -, -, hsubA, -⟩ := cutRoot_invariants hS
  have hQk : scrk Q ≤ k := by simpa using hL
  have hQsat : SatCl Q := (satCl_sImpR).mp hclL
  have hQns : NoCopyAll S Q := fun b hb =>
    ((noCopy_sImpR_iff (a := b)).mp (hnL b hb)).2
  have hnaΔ₁ : a ∉ Δ₁ :=
    ((noCopy_sImpR_iff (a := a)).mp (hsubA a (self_mem_sub a)).1).1
  have hsubΔ : ∀ z ∈ Δ₁, z ∈ c :: Δ := by
    intro z hz
    rcases List.mem_cons.mp (hsub z hz) with heq | hz'
    · exact absurd (heq ▸ hz) hnaΔ₁
    · exact List.mem_cons_of_mem c hz'
  have hΔy : ∀ z ∈ y :: Δ₁, z ∈ y :: c :: Δ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (hsubΔ z hz)
  have hΓx : ∀ z ∈ x :: Γ, z ∈ x :: Γ := fun _ hz => hz
  refine ⟨SDer.mono Q hΓx hΔy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact hQk
  · exact (satCl_mono_iff Q hΓx hΔy).mpr hQsat
  · intro b hb
    by_cases hba : b ∈ sub a
    · exact (noCopy_mono_iff (a := b) Q hΓx hΔy).mpr
        (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hba)
    · exact (noCopy_mono_iff (a := b) Q hΓx hΔy).mpr (hq b hb hba)
  · intro b hb
    exact (noCopy_mono_iff (a := b) Q hΓx hΔy).mpr
      (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hb)
  · exact (noCopyAll_mono_iff Q hΓx hΔy).mpr hQns

/-- **The right branch of the off-`sub a` closure**: `Q` widened to
`x :: c :: Γ ⊢ y :: Δ` is a right branch. -/
theorem rightBranch_of_off_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    RightBranch S k Γ Δ a c x y := by
  obtain ⟨hclL, -, -, hnL, -, -, hsubA, -⟩ := cutRoot_invariants hS
  have hQk : scrk Q ≤ k := by simpa using hL
  have hQsat : SatCl Q := (satCl_sImpR).mp hclL
  have hQns : NoCopyAll S Q := fun b hb =>
    ((noCopy_sImpR_iff (a := b)).mp (hnL b hb)).2
  have hnaΔ₁ : a ∉ Δ₁ :=
    ((noCopy_sImpR_iff (a := a)).mp (hsubA a (self_mem_sub a)).1).1
  have hsubΔ : ∀ z ∈ Δ₁, z ∈ Δ := by
    intro z hz
    rcases List.mem_cons.mp (hsub z hz) with heq | hz'
    · exact absurd (heq ▸ hz) hnaΔ₁
    · exact hz'
  have hΓx : ∀ z ∈ x :: Γ, z ∈ x :: c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)
  have hΔy : ∀ z ∈ y :: Δ₁, z ∈ y :: Δ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (hsubΔ z hz)
  refine ⟨SDer.mono Q hΓx hΔy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact hQk
  · exact (satCl_mono_iff Q hΓx hΔy).mpr hQsat
  · intro b hb
    by_cases hba : b ∈ sub a
    · exact (noCopy_mono_iff (a := b) Q hΓx hΔy).mpr
        (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hba)
    · exact (noCopy_mono_iff (a := b) Q hΓx hΔy).mpr (hq b hb hba)
  · intro b hb
    exact (noCopy_mono_iff (a := b) Q hΓx hΔy).mpr
      (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hb)
  · exact (noCopyAll_mono_iff Q hΓx hΔy).mpr hQns

/-- **The fold at rank `k` in the `→L`-root shape from the off-`sub a` closure,
via the branches.** -/
theorem cutFold_of_sImpL_root_of_off_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B)
      (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_off_sub hm hsub Q hS hL hq)
    (rightBranch_of_off_sub hm hsub Q hS hL hq)

/-- **The mixed fold from the off-`sub a` closure**: inner left premise at `→L`
at `a`, inner right premise passive. -/
theorem cutFold_of_left_sImpL_root_of_off_sub_of_notUses_right {S : List Formula}
    {k : Nat} {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q)
    (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2
    hS hR hrank (leftBranch_of_off_sub hm hsub Q hS hL hq) hnot

/-- **The dual mixed fold from the off-`sub a` closure**: inner right premise at
`→L` at `a`, inner left premise passive. -/
theorem cutFold_of_right_sImpL_root_of_off_sub_of_notUses_left {S : List Formula}
    {k : Nat} {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q)
    (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_off_sub hm hsub Q hS hL hq) hnot

/-! ## 3. The root-use census -/

/-- A root use of `a = x → y` at a `→L` node puts `x → y` in the conclusion's
left context. -/
theorem usesRoot_sImpL_mem {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ Γ₁ : List Formula} {x' y' : Formula}
    {hm : Formula.imp x' y' ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {A : SDer true Γ₁ (x' :: Δ)} {B : SDer true (y' :: Γ₁) Δ}
    (hu : UsesRoot a (SDer.sImpL hm hsub A B)) : Formula.imp x y ∈ Γ := by
  have h : a = Formula.imp x' y' := by simpa only [UsesRoot] using hu
  have h' : Formula.imp x y = Formula.imp x' y' := ha.symm.trans h
  obtain ⟨rfl, rfl⟩ := Formula.imp.inj h'
  exact hm

/-- A root use of `a = x → y` at a `→R` node puts `x → y` in the conclusion's
right context; in the row's shape that is `a ∈ c :: Δ`. -/
theorem usesRoot_sImpR_mem {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ Δ₁ : List Formula} {x' y' : Formula}
    {hm : Formula.imp x' y' ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {R : SDer true (x' :: Γ) (y' :: Δ₁)}
    (hu : UsesRoot a (SDer.sImpR hm hsub R)) : Formula.imp x y ∈ Δ := by
  have h : a = Formula.imp x' y' := by simpa only [UsesRoot] using hu
  have h' : Formula.imp x y = Formula.imp x' y' := ha.symm.trans h
  obtain ⟨rfl, rfl⟩ := Formula.imp.inj h'
  exact hm

/-- The inner cut's root carries no root use at all. -/
theorem not_usesRoot_sCut {a : Formula} {Γ Δ : List Formula} {a' : Formula}
    {u : SDer true Γ (a' :: Δ)} {v : SDer true (a' :: Γ) Δ}
    (hc : (true : Bool) = true) : ¬ UsesRoot a (SDer.sCut hc u v) := by
  intro h
  simp only [UsesRoot] at h

/-- No use of an implication at an initial sequent. -/
theorem not_uses_ax_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ : List Formula} {p : Nat} {hp : Formula.atom p ∈ Γ}
    {hq : Formula.atom p ∈ Δ} :
    ¬ Uses a (SDer.ax hp hq : SDer true Γ Δ) := by
  intro h
  simp only [Uses] at h
  rw [ha] at h
  cases h

/-- No use of an implication at a `⊥`-left node. -/
theorem not_uses_botL_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} :
    ¬ Uses a (SDer.botL hb : SDer true Γ Δ) := by
  intro h
  simp only [Uses] at h
  rw [ha] at h
  cases h

/-- At a `4`-node the use of an implication is strictly below the root. -/
theorem usesBelow_of_uses_sFour_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ Γ₁ : List Formula} {b : Formula} {hm : Formula.box b ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ} {s : SDer true Γ₁ [b]}
    (hu : Uses a (SDer.sFour hm hsub s)) :
    UsesBelow a (SDer.sFour hm hsub s) := by
  simp only [Uses] at hu
  rcases hu with h | h
  · rw [ha] at h
    cases h
  · exact h

/-- At a `T`-node the use of an implication is strictly below the root. -/
theorem usesBelow_of_uses_sT_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ Γ₁ : List Formula} {b : Formula} {hm : Formula.box b ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ Γ} {s : SDer true (b :: Γ₁) Δ}
    (hu : Uses a (SDer.sT hm hsub s)) :
    UsesBelow a (SDer.sT hm hsub s) := by
  simp only [Uses] at hu
  rcases hu with h | h
  · rw [ha] at h
    cases h
  · exact h

/-- At a `Mon`-node the use of an implication is strictly below the root. -/
theorem usesBelow_of_uses_sMon_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: Γ₁) [θ]} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]}
    (hu : Uses a (SDer.sMon h1 h2 hsub s1 s2 s3)) :
    UsesBelow a (SDer.sMon h1 h2 hsub s1 s2 s3) := by
  simp only [Uses] at hu
  rcases hu with h | h | h | h | h
  · rw [ha] at h
    cases h
  · rw [ha] at h
    cases h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- At a `D₁`-node the use of an implication is strictly below the root. -/
theorem usesBelow_of_uses_sD1_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ Γ₁ : List Formula} {φ ψ : Formula} {h1 : Formula.ob φ ψ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ} {s : SDer true (φ :: Γ₁) []}
    (hu : Uses a (SDer.sD1 (Δ := Δ) h1 hsub s)) :
    UsesBelow a (SDer.sD1 (Δ := Δ) h1 hsub s) := by
  simp only [Uses] at hu
  rcases hu with h | h
  · rw [ha] at h
    cases h
  · exact h

/-- At a `D₂`-node the use of an implication is strictly below the root. -/
theorem usesBelow_of_uses_sD2_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: θ :: Γ₁) []} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]}
    (hu : Uses a (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3)) :
    UsesBelow a (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) := by
  simp only [Uses] at hu
  rcases hu with h | h | h | h | h
  · rw [ha] at h
    cases h
  · rw [ha] at h
    cases h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- At an internal cut node the use of an implication is strictly below the
root on at least one side. -/
theorem uses_of_sCut_imp {a x y : Formula} (ha : a = Formula.imp x y)
    {Γ Δ : List Formula} {a' : Formula} {hc : (true : Bool) = true}
    {u : SDer true Γ (a' :: Δ)} {v : SDer true (a' :: Γ) Δ}
    (hu : Uses a (SDer.sCut hc u v)) : Uses a u ∨ Uses a v := by
  simpa only [Uses] using hu

/-! ## 4. The frontier instance is a branch instance -/

/-- The instance's `→L`-principal argument `x = atom 2 → atom 3`. -/
abbrev esX : Formula := Formula.imp (Formula.atom 2) (Formula.atom 3)

/-- The instance's `→L`-principal argument `y = atom 0`. -/
abbrev esY : Formula := Formula.atom 0

/-- The left branch of the frontier instance: `→R` at the reflexivity principal
`esP ∈ esΔ` over an initial sequent, with the empty explicit tail. -/
abbrev esW1 : SDer true (esX :: esΓ) (esY :: esC :: esΔ) :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2) (Γ := esX :: esΓ)
    (Δ := esY :: esC :: esΔ) (Δ₁ := [])
    (by simp [esP, esY, esC, esΔ])
    (by simp)
    (SDer.ax (p := 2) (by simp) (by simp))

/-- The right branch of the frontier instance: the initial sequent on
`atom 5 = esC`. -/
abbrev esW2 : SDer true (esX :: esC :: esΓ) (esY :: esΔ) :=
  SDer.ax (p := 5) (by simp [esX, esC]) (by simp [esY, esΔ])

theorem esW1_scrk : scrk esW1 = 0 := by
  simp [esW1]

theorem esW2_scrk : scrk esW2 = 0 := by
  simp [esW2]

theorem esW1_satCl : SatCl esW1 := by
  simp [SatCl, esW1]

theorem esW2_satCl : SatCl esW2 := by
  simp [SatCl, esW2]

theorem esW1_noCopy (b : Formula) : NoCopy b esW1 := by
  simp [NoCopy, esW1]

theorem esW2_noCopy (b : Formula) : NoCopy b esW2 := by
  simp [NoCopy, esW2]

/-- **The frontier instance satisfies the left branch at rank `≤ 1`** — while its
`Q`-tail closure fails (`GbMDLCutEssential.es_no_q_closure`). -/
theorem es_leftBranch : LeftBranch [] 1 esΓ esΔ esA esC esX esY := by
  refine ⟨esW1, ?_, esW1_satCl, ?_, ?_, ?_⟩
  · rw [esW1_scrk]; omega
  · intro b hb; exact esW1_noCopy b
  · intro b hb; exact esW1_noCopy b
  · intro b hb; simp at hb

/-- **The frontier instance satisfies the right branch at rank `≤ 1`.** -/
theorem es_rightBranch : RightBranch [] 1 esΓ esΔ esA esC esX esY := by
  refine ⟨esW2, ?_, esW2_satCl, ?_, ?_, ?_⟩
  · rw [esW2_scrk]; omega
  · intro b hb; exact esW2_noCopy b
  · intro b hb; exact esW2_noCopy b
  · intro b hb; simp at hb

/-- **The frontier instance's fold, re-derived from the branch route.**  The
`Q`-tail closure fails at this instance, so `foldLeft_of_sImpL_root` does not
apply; the left branch does, and the inner right premise is passive. -/
theorem es_cutFold_via_branch : CutFold [] 1 esΓ esΔ esC :=
  cutFold_of_leftBranch_of_notUses_right
    (ha := rfl)
    (hm := by simp [esA, esΔ])
    (hsub := by simp [esA, esΔ, esΔ₁, esP])
    (Q := esQ)
    (hm₁ := by simp [esA])
    (hsub₁ := by simp)
    (A := esR1Q1) (B := esR1Q2) (R2 := esR2)
    (hS := es_satClS)
    (hR := by show scrk esR ≤ 1; rw [es_scrk_R]; omega)
    (hrank := es_rank)
    (hbrL := es_leftBranch)
    (hnot := es_notUses_R2)

/-- **The frontier instance, packaged.**  The `Q`-tail closure fails there
(`GbMDLCutEssential.es_no_q_closure`), yet both branches hold at rank `≤ 1` and
the fold holds: the branch route decides the open shape at an inhabited instance
*exactly where the closure route does not*. -/
theorem es_frontier :
    ¬ (∀ b ∈ sub esC, NoCopy b esQ) ∧
      LeftBranch [] 1 esΓ esΔ esA esC esX esY ∧
      RightBranch [] 1 esΓ esΔ esA esC esX esY ∧
      CutFold [] 1 esΓ esΔ esC :=
  ⟨es_no_q_closure, es_leftBranch, es_rightBranch, es_cutFold_via_branch⟩

end Scripture.Vedic.GbMDLEssentialRoot
