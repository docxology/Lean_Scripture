import Scripture.Vedic.GbMDLEssCompound
import Scripture.Vedic.GbMDLCbB

/-!
# Layer 3 — GbMDL: the essential `→L`-root compound shape with no route data

`GbMDLEssCompound` left the last compound census cell open: the essential
`→L`-root shape with **both** inner premises rooted at `→L` at `a = x → y`,
`c ∉ sub a`, `a ∉ Γ`, no `Q`-tail closure and no branch pair exhibited.  This
module pins that shape to its exact content, transports everything the row's
premises do supply, and exhibits the first inhabited instance of the cell with
the closure route blocked.

## What is proved

### §1. The shape

* `EssLeftRootRow` — the full residual data: both inner premises decomposed at
  `→L` at `a = x → y`, the outer premise `→R` at `a` over `Q : x :: Γ ⊢ y :: Δ₁`,
  the component `SatClS`, both rank bounds, `NonAtom c`, essential use of `a`,
  the rank identity `rank a = k + 1`, `c ∉ sub a` and `a ∉ Γ`.  It refines
  `GbMDLEssCompound.EssCompoundRow` / `EssCompoundShape` / `EssCompoundResidual`
  (`essLeftRoot_essCompoundRow`, `essLeftRoot_shape`, `essLeftRoot_residual`).
* The projections `essLeftRoot_satClS`, `essLeftRoot_scrk_left`,
  `essLeftRoot_scrk_inner`, `essLeftRoot_nonAtom`, `essLeftRoot_uses`,
  `essLeftRoot_rank`, `essLeftRoot_c_not_sub_a`, `essLeftRoot_a_not_mem_left`.
* `essLeftRoot_branchSequent_valid` — the row's own cut node is a derivation of
  `Γ ⊢ Δ`, so by soundness and weakening **both branch sequents are `SValid`**:
  the residual is purely the tail discipline, never validity.

### §2. The exact content of the residual is the two branch obligations

* `leftBranch_iff_strongPremise` / `rightBranch_iff_strongPremise` — on the
  row's data the left branch is **exactly** a fold premise carrying the row's
  own `sub a` closure, and dually (`GbMDLEssentialRoot`'s exact-content
  equivalences at the shape).
* `branchPair_iff_strongPremises` — the pair of branches is the pair of
  `sub a`-closed fold premises, in one statement.
* `cutFold_of_branchPair` — the branch pair gives `CutFold` at rank `k`;
  `cutFold_of_branchClosed` — the same from the two `BranchClosed` forms over
  `branchForbidden S a c`; `cutFold_of_qClosure` — the `Q`-tail closure route;
  `cutFold_of_routes` — since `c ∉ sub a`, these are the only two closed route
  data at the shape, and each gives the fold.

### §3. The transport the row does supply: erasing `x`/`y` from the premises

The merges through `Q` (`leftBranch_of_qClosure`, `rightBranch_of_qClosure`;
`GbMDLBranchBuild.leftBranch_of_q_closure` / `rightBranch_of_q_closure`) build
the branches but consume exactly `NoCopy b Q` over `sub c`, which the row does
not determine (§4).  A second, `Q`-free transport exists on the *context*
formulas:

* `foldLeftPremise_of_passive_y` / `foldRightPremise_of_passive_y` — **new
  construction**: erasing the consequent `y` (passive in `B`, resp. `B2`; it
  never occurs in an explicit tail because `y ∈ sub a`) narrows `y :: Γ₁` to
  `Γ₁ ⊆ Γ`, so the two fold premises exist at rank `≤ k` with the full
  `sub c`/`S` closure.
* `foldLeftPremise_of_passive_x` / `foldRightPremise_of_passive_x` — the dual
  new construction, erasing the antecedent `x` from the right context of `A`,
  resp. `A2`, through `erase_right`.
* `foldLeftPremise_of_mem_y` / `foldRightPremise_of_mem_y` — the weakening
  route: when `y ∈ Γ` the fold premises are weakenings of `B`, resp. `B2`
  (no atomicity and no passivity; generalises `cutFold_of_atom_mem`).
* `cutFold_of_passive_y`, `cutFold_of_passive_x`, `cutFold_of_mem_y`,
  `cutFold_of_passive_mixed` — the composed folds at rank `k`.

### §4. An inhabited residual instance whose `Q`-closure fails

`rl` — `Γ = [atom 0, □⊥, atom 5, atom 5 → atom 0]`,
`Δ = [atom 5, atom 5 → atom 5]`, `a = (atom 2 → atom 3) → atom 0`,
`c = □(atom 5)`, `k = 1`.  **Both** inner premises are rooted at `→L` at `a`
(`rlR1`, `rlR2`, pinned by `rl_root_left`, `rl_root_right`; the outer node by
`rl_root_outer`), `c ∉ sub a`, `a ∉ Γ`, the off-`sub a` closure of `Q`
**fails** (`rl_offSub_fails`: `atom 5 ∈ sub c \ sub a` sits in `Q`'s explicit
`→L` tail), and the fold holds at rank `k` (both branches are initial sequents,
`rl_branchClosed_left`, `rl_branchClosed_right`, `rl_cutFold`).  This inhabits
the `→L`/`→L` residual cell — the earlier `lr` has its right premise passive and
`es` an atomic `c`, so neither is in this compound cell — and it inhabits
`GbMDLEssCompound.EssCompoundResidual` with both roots at `→L` (`rl_residual`),
the full `Q`-tail closure fails too (`rl_qClosure_fails`), and it satisfies
**both** new passivity routes (`rl_passive_B_y`, `rl_passive_B2_y`,
`rl_passive_A_x`, `rl_passive_A2_x`), so neither is vacuous
(`rl_cutFold_via_passive`, `rl_cutFold_via_passive_x`).

The packaged statements are `rl_instance` (row data, failing closure, an erased
fold premise, the fold) and `essLeftRoot_status`.

## What remains, exactly

1. **The branch obligations in the residual shape.**  The row's data imply the
   *validity* of both branch sequents (`essLeftRoot_branchSequent_valid`), and
   the branch pair is exactly the pair of `sub a`-closed fold premises, but no
   construction of those premises from the row's data is known: the
   `Q`-widenings and the merges consume `NoCopy b Q` over `sub c \ sub a`, and
   that datum is not determined by the row (`rl` fails it with the fold still
   true; its branch pair is supplied by
   the shared atom of the two branch contexts, not by `Q`).  No congruence or
   compression of the premises `A`, `B`, `A2`, `B2` alone is known to close the
   gap: they erase to *fold premises* (§3), not to branch derivations.
2. **The `sub a` closure at the fold premises.**  `CutFold` demands only the
   `sub c`/`S` groups; the branches demand `sub a` on top, and the new routes
   produce it only by erasing `x`/`y` from the premises.  No argument is known
   that removes the `sub a` group in general.
3. **The conditional hypotheses are not free.**  The new routes need
   `¬ Uses y B`, `¬ Uses y B2`, resp. `¬ Uses x A`, `¬ Uses x A2`, resp.
   `y ∈ Γ`; the residual shape with none of them is untouched, and no
   counterexample to it (a failing branch, or a failing fold) is known.
4. **The deep essential uses.**  Uses strictly below the root
   (`GbMDLDeepUseFold`/`GbMDLDeepBranch`) are outside this module; the census
   here is the root-use shape only.

**Frontier sentence.**  In the essential `→L`-root compound shape
(`a = x → y` principal in both inner premises, `c ∉ sub a`, `a ∉ Γ`,
`rank a = k + 1`) the fold at rank `k` is exactly the two `sub a`-closed fold
premises (`leftBranch_iff_strongPremise`, `rightBranch_iff_strongPremise`), it
holds from the `Q`-tail closure (`cutFold_of_qClosure`), from the branch pair
(`cutFold_of_branchPair`) and from the new erasure/weakening routes
(`cutFold_of_passive_y`, `cutFold_of_passive_x`, `cutFold_of_mem_y`), while the
`→L`/`→L` cell is inhabited with the `Q`-closure failing and the fold true
(`rl_offSub_fails`, `rl_cutFold`, `rl_residual`), so the closure is not
necessary even with both roots at `→L`; the residual is the shape with `Q`'s
`sub c` tails live, no fresh branch principal and no erased `x`/`y`, with no
counterexample and no uniform construction known.  The transport through `Q`
fails at exactly one obligation — `NoCopy b Q` for `b ∈ sub c \ sub a` — and no
congruence or compression of the premises repairs it.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]` (here `[propext,
Quot.sound]` only).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLEssLeftRoot

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLCutEssential
open Scripture.Vedic.GbMDLEssentialRoot
open Scripture.Vedic.GbMDLQFree
open Scripture.Vedic.GbMDLBranchBuild
open Scripture.Vedic.GbMDLGenShape
open Scripture.Vedic.GbMDLBranchGeneral
open Scripture.Vedic.GbMDLEssCompound
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLResidualRoot

/-! ## 1. The shape -/

/-- **The essential `→L`-root compound row with no route data.**  Both inner
premises of the inner cut are rooted at `→L` at the cut formula
`a = x → y` of the outer cut; the outer premise is `→R` at `a` over
`Q : x :: Γ ⊢ y :: Δ₁`; the row carries the component `SatClS`, both rank
bounds, a non-atomic inner cut formula, the essential use of `a`, the rank
identity `rank a = k + 1` (the parent cut's rank step), `c ∉ sub a` and
`a ∉ Γ`.  No `Q`-tail closure, no branch pair, no fresh `c`-principal shape is
assumed. -/
def EssLeftRootRow (S : List Formula) (k : Nat) (Γ Δ Δ₁ Γ₁ Γ₂ : List Formula)
    (x y c : Formula)
    (hm : Formula.imp x y ∈ Formula.imp x y :: Δ)
    (hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ)
    (hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ)
    (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ) : Prop :=
  SatClS S (SDer.sCut rfl
      (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
        (Δ₁ := Δ₁) hm hsub Q)
      (SDer.sCut rfl
        (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
          (Γ₁ := Γ₁) hm₁ hsub₁ A B)
        (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
          (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2))) ∧
    scrk (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
      (Δ₁ := Δ₁) hm hsub Q) ≤ k ∧
    scrk (SDer.sCut rfl
      (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
        (Γ₁ := Γ₁) hm₁ hsub₁ A B)
      (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
        (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2)) ≤ k ∧
    GbMDLGenShape.NonAtom c ∧
    (Uses (Formula.imp x y)
        (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
          (Γ₁ := Γ₁) hm₁ hsub₁ A B) ∨
      Uses (Formula.imp x y)
        (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
          (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2)) ∧
    rank (Formula.imp x y) = k + 1 ∧
    c ∉ sub (Formula.imp x y) ∧
    Formula.imp x y ∉ Γ

/-- The row's saturation. -/
theorem essLeftRoot_satClS {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    SatClS S (SDer.sCut rfl
      (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
        (Δ₁ := Δ₁) hm hsub Q)
      (SDer.sCut rfl
        (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
          (Γ₁ := Γ₁) hm₁ hsub₁ A B)
        (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
          (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2))) :=
  h.1

/-- The outer premise's rank bound. -/
theorem essLeftRoot_scrk_left {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    scrk (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
      (Δ₁ := Δ₁) hm hsub Q) ≤ k :=
  h.2.1

/-- The inner cut's rank bound. -/
theorem essLeftRoot_scrk_inner {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    scrk (SDer.sCut rfl
      (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
        (Γ₁ := Γ₁) hm₁ hsub₁ A B)
      (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
        (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2)) ≤ k :=
  h.2.2.1

/-- The inner cut formula is compound. -/
theorem essLeftRoot_nonAtom {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) : GbMDLGenShape.NonAtom c :=
  h.2.2.2.1

/-- The essential use of `a = x → y`. -/
theorem essLeftRoot_uses {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    Uses (Formula.imp x y)
        (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
          (Γ₁ := Γ₁) hm₁ hsub₁ A B) ∨
      Uses (Formula.imp x y)
        (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
          (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) :=
  h.2.2.2.2.1

/-- The rank identity `rank a = k + 1`. -/
theorem essLeftRoot_rank {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) : rank (Formula.imp x y) = k + 1 :=
  h.2.2.2.2.2.1

/-- The compound cut formula lies outside `sub a`. -/
theorem essLeftRoot_c_not_sub_a {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) : c ∉ sub (Formula.imp x y) :=
  h.2.2.2.2.2.2.1

/-- The cut formula `a` is absent from the shared left context. -/
theorem essLeftRoot_a_not_mem_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) : Formula.imp x y ∉ Γ :=
  h.2.2.2.2.2.2.2

/-- The shape refines the project's essential compound row. -/
theorem essLeftRoot_essCompoundRow {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    EssCompoundRow S k Γ Δ (Formula.imp x y) c
      (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
        (Δ₁ := Δ₁) hm hsub Q)
      (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
        (Γ₁ := Γ₁) hm₁ hsub₁ A B)
      (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
        (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

/-- The shape refines the project's essential compound shape. -/
theorem essLeftRoot_shape {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    EssCompoundShape S k Γ Δ (Formula.imp x y) c
      (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
        (Δ₁ := Δ₁) hm hsub Q)
      (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
        (Γ₁ := Γ₁) hm₁ hsub₁ A B)
      (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
        (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) :=
  ⟨essLeftRoot_essCompoundRow h, essLeftRoot_c_not_sub_a h⟩

/-- The shape refines the project's essential compound residual. -/
theorem essLeftRoot_residual {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula}
    {x y c : Formula} {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    EssCompoundResidual S k Γ Δ (Formula.imp x y) c
      (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
        (Δ₁ := Δ₁) hm hsub Q)
      (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
        (Γ₁ := Γ₁) hm₁ hsub₁ A B)
      (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
        (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) :=
  ⟨essLeftRoot_shape h, essLeftRoot_a_not_mem_left h⟩


/-! ## 2. The exact content of the residual: the `sub a`-closed fold premises -/

/-- **The left branch is exactly the `sub a`-closed first fold premise.**  On the
row's data (`GbMDLEssentialRoot.foldLeft_of_leftBranch_closed` at the shape): a
left branch `x :: Γ ⊢ y :: c :: Δ` is the same datum as a derivation
`Γ ⊢ c :: Δ` at rank `≤ k` avoiding `sub c`, `sub a` and the component `S`. -/
theorem leftBranch_iff_strongPremise {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    (LeftBranch S k Γ Δ (Formula.imp x y) c x y ↔
      ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
        (∀ b ∈ sub c, NoCopy b U1) ∧
          (∀ b ∈ sub (Formula.imp x y), NoCopy b U1) ∧ NoCopyAll S U1) :=
  GbMDLEssentialRoot.foldLeft_of_leftBranch_closed (ha := rfl) hm hsub Q hm₁ hsub₁ A B
    (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
      (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) h.1 h.2.2.1 h.2.2.2.2.2.1

/-- **The right branch is exactly the `sub a`-closed second fold premise.** -/
theorem rightBranch_iff_strongPremise {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    (RightBranch S k Γ Δ (Formula.imp x y) c x y ↔
      ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
        (∀ b ∈ sub c, NoCopy b U2) ∧
          (∀ b ∈ sub (Formula.imp x y), NoCopy b U2) ∧ NoCopyAll S U2) :=
  GbMDLEssentialRoot.foldRight_of_rightBranch_closed (ha := rfl) hm hsub Q
    (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
      (Γ₁ := Γ₁) hm₁ hsub₁ A B) hm₂ hsub₂ A2 B2 h.1 h.2.2.1 h.2.2.2.2.2.1

/-- **The branch pair is exactly the pair of `sub a`-closed fold premises**, in
one statement. -/
theorem branchPair_iff_strongPremises {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    ((LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
        RightBranch S k Γ Δ (Formula.imp x y) c x y) ↔
      ((∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
          (∀ b ∈ sub c, NoCopy b U1) ∧
            (∀ b ∈ sub (Formula.imp x y), NoCopy b U1) ∧ NoCopyAll S U1) ∧
        (∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
          (∀ b ∈ sub c, NoCopy b U2) ∧
            (∀ b ∈ sub (Formula.imp x y), NoCopy b U2) ∧ NoCopyAll S U2))) :=
  ⟨fun hp => ⟨(leftBranch_iff_strongPremise h).mp hp.1,
      (rightBranch_iff_strongPremise h).mp hp.2⟩,
    fun hp => ⟨(leftBranch_iff_strongPremise h).mpr hp.1,
      (rightBranch_iff_strongPremise h).mpr hp.2⟩⟩

/-- **The branch pair gives the fold at rank `k`** (`cutFold_of_sImpL_root_of_branch`
at the shape): no `Q`-tail closure, no branch closed form. -/
theorem cutFold_of_branchPair {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hbrL : LeftBranch S k Γ Δ (Formula.imp x y) c x y)
    (hbrR : RightBranch S k Γ Δ (Formula.imp x y) c x y) :
    CutFold S k Γ Δ c :=
  GbMDLEssentialRoot.cutFold_of_sImpL_root_of_branch (ha := rfl) hm hsub Q hm₁ hsub₁
    A B hm₂ hsub₂ A2 B2 h.1 h.2.2.1 h.2.2.2.2.2.1 hbrL hbrR

/-- **The two branch closed forms give the fold at rank `k`**
(`GbMDLBranchGeneral.cutFold_of_branchClosed` at the shape). -/
theorem cutFold_of_branchClosed {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hbrL : BranchClosed (branchForbidden S (Formula.imp x y) c) k (x :: Γ) (y :: c :: Δ))
    (hbrR : BranchClosed (branchForbidden S (Formula.imp x y) c) k (x :: c :: Γ) (y :: Δ)) :
    CutFold S k Γ Δ c :=
  GbMDLBranchGeneral.cutFold_of_branchClosed (ha := rfl) hm hsub Q hm₁ hsub₁ A B hm₂
    hsub₂ A2 B2 h.1 h.2.2.1 h.2.2.2.2.2.1 hbrL hbrR

/-- **The `Q`-tail closure gives the fold at rank `k`**
(`GbMDLEssCompound.cutFold_of_essCompound_sImpL_roots_of_qClosure` at the shape):
the closure route through the whole `→R` premise. -/
theorem cutFold_of_qClosure {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    CutFold S k Γ Δ c :=
  GbMDLEssCompound.cutFold_of_essCompound_sImpL_roots_of_qClosure (ha := rfl) hm hsub Q
    hm₁ hsub₁ A B hm₂ hsub₂ A2 B2 (essLeftRoot_essCompoundRow h) h.2.2.2.2.2.1 hq

/-! ## 3. The transport the row does supply: erasing `x`/`y` from the premises -/

/-- **The first fold premise from `B`, when the consequent `y` is passive in
`B`.**  `y ∈ sub a` (so the row gives `NoCopy y B`, which never occurs in an
explicit tail), and the erasure lemma narrows `y :: Γ₁` to `Γ₁ ⊆ Γ`.  The
narrowed derivation keeps the cut rank, `SatCl` and every `NoCopy` obligation,
so the premise carries the full `sub c`/`S` closure.  No `Q`-tail closure is
consumed. -/
theorem foldLeftPremise_of_passive_y {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hnot : ¬ Uses y B) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1 := by
  obtain ⟨-, hclR1, -, -, hnR1, -, hsubA, hsubC⟩ := cutRoot_invariants h.1
  have hnaΓ₁ : Formula.imp x y ∉ Γ₁ :=
    ((noCopy_sImpL_iff (a := Formula.imp x y)).mp
      ((hsubA _ (self_mem_sub _)).2.1)).1
  have hΓ₁Γ : ∀ z ∈ Γ₁, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub₁ hnaΓ₁
  have hR1k : scrk (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ)
      (Δ := c :: Δ) (Γ₁ := Γ₁) hm₁ hsub₁ A B) ≤ k := by
    have hh := h.2.2.1
    rw [scrk_sCut] at hh
    omega
  have hBk : scrk B ≤ k := by
    have hh := hR1k
    rw [scrk_sImpL] at hh
    omega
  have hySub : y ∈ sub (Formula.imp x y) := sub_imp_right (self_mem_sub y)
  have hncB : NoCopy y B :=
    ((noCopy_sImpL_iff (a := y)).mp ((hsubA y hySub).2.1)).2.2
  have hBcl : SatCl B := ((satCl_sImpL).mp hclR1).2
  obtain ⟨B', hB'k, hB'sat, hB'nc⟩ := GbMDLCbB.erase_left B hnot hncB hBcl
  refine ⟨SDer.mono B' hΓ₁Γ (fun z hz => hz), ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B' hΓ₁Γ (fun z hz => hz)).mpr hB'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) B' hΓ₁Γ (fun z hz => hz)).mpr
      (hB'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).1).2.2))
  · refine (noCopyAll_mono_iff B' hΓ₁Γ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hB'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR1 d hd)).2.2)

/-- **The second fold premise from `B2`, when the consequent `y` is passive in
`B2`.**  Dual to `foldLeftPremise_of_passive_y`: erase `y` from
`y :: Γ₂ ⊢ Δ`, then `Γ₂ ⊆ c :: Γ` by the row. -/
theorem foldRightPremise_of_passive_y {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hnot : ¬ Uses y B2) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2 := by
  obtain ⟨-, -, hclR2, -, -, hnR2, hsubA, hsubC⟩ := cutRoot_invariants h.1
  have hnaΓ₂ : Formula.imp x y ∉ Γ₂ :=
    ((noCopy_sImpL_iff (a := Formula.imp x y)).mp
      ((hsubA _ (self_mem_sub _)).2.2)).1
  have hΓ₂cΓ : ∀ z ∈ Γ₂, z ∈ c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp (hsub₂ z hz) with heq | hz'
    · exact heq.symm ▸ List.mem_cons_self
    · rcases List.mem_cons.mp hz' with heq | hz''
      · exact absurd (heq ▸ hz) hnaΓ₂
      · exact List.mem_cons_of_mem c hz''
  have hR2k : scrk (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ)
      (Δ := Δ) (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) ≤ k := by
    have hh := h.2.2.1
    rw [scrk_sCut] at hh
    omega
  have hB2k : scrk B2 ≤ k := by
    have hh := hR2k
    rw [scrk_sImpL] at hh
    omega
  have hySub : y ∈ sub (Formula.imp x y) := sub_imp_right (self_mem_sub y)
  have hncB2 : NoCopy y B2 :=
    ((noCopy_sImpL_iff (a := y)).mp ((hsubA y hySub).2.2)).2.2
  have hB2cl : SatCl B2 := ((satCl_sImpL).mp hclR2).2
  obtain ⟨B2', hB2'k, hB2'sat, hB2'nc⟩ := GbMDLCbB.erase_left B2 hnot hncB2 hB2cl
  refine ⟨SDer.mono B2' hΓ₂cΓ (fun z hz => hz), ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B2' hΓ₂cΓ (fun z hz => hz)).mpr hB2'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) B2' hΓ₂cΓ (fun z hz => hz)).mpr
      (hB2'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).2).2.2))
  · refine (noCopyAll_mono_iff B2' hΓ₂cΓ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hB2'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR2 d hd)).2.2)

/-- **The first fold premise from `A`, when the antecedent `x` is passive in
`A`.**  `x ∈ sub a` gives `NoCopy x A`; erasing `x` from the right context of
`A : Γ₁ ⊢ x :: c :: Δ` (`erase_right`) yields `Γ₁ ⊢ c :: Δ`, widened to `Γ`.
This is the dual erasure axis: the *antecedent* is trimmed from a right
context instead of a left one. -/
theorem foldLeftPremise_of_passive_x {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hnot : ¬ Uses x A) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1 := by
  obtain ⟨-, hclR1, -, -, hnR1, -, hsubA, hsubC⟩ := cutRoot_invariants h.1
  have hnaΓ₁ : Formula.imp x y ∉ Γ₁ :=
    ((noCopy_sImpL_iff (a := Formula.imp x y)).mp
      ((hsubA _ (self_mem_sub _)).2.1)).1
  have hΓ₁Γ : ∀ z ∈ Γ₁, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub₁ hnaΓ₁
  have hR1k : scrk (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ)
      (Δ := c :: Δ) (Γ₁ := Γ₁) hm₁ hsub₁ A B) ≤ k := by
    have hh := h.2.2.1
    rw [scrk_sCut] at hh
    omega
  have hAk : scrk A ≤ k := by
    have hh := hR1k
    rw [scrk_sImpL] at hh
    omega
  have hxSub : x ∈ sub (Formula.imp x y) := sub_imp_left (self_mem_sub x)
  have hncA : NoCopy x A :=
    ((noCopy_sImpL_iff (a := x)).mp ((hsubA x hxSub).2.1)).2.1
  have hAcl : SatCl A := ((satCl_sImpL).mp hclR1).1
  obtain ⟨A', hA'k, hA'sat, hA'nc⟩ := GbMDLCbB.erase_right A hnot hncA hAcl
  refine ⟨SDer.mono A' hΓ₁Γ (fun z hz => hz), ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff A' hΓ₁Γ (fun z hz => hz)).mpr hA'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) A' hΓ₁Γ (fun z hz => hz)).mpr
      (hA'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).1).2.1))
  · refine (noCopyAll_mono_iff A' hΓ₁Γ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hA'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR1 d hd)).2.1)

/-- **The second fold premise from `A2`, when the antecedent `x` is passive in
`A2`.**  Dual: `erase_right` trims `x` from `A2 : Γ₂ ⊢ x :: Δ` to
`Γ₂ ⊢ Δ`, and `Γ₂ ⊆ c :: Γ` by the row. -/
theorem foldRightPremise_of_passive_x {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hnot : ¬ Uses x A2) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2 := by
  obtain ⟨-, -, hclR2, -, -, hnR2, hsubA, hsubC⟩ := cutRoot_invariants h.1
  have hnaΓ₂ : Formula.imp x y ∉ Γ₂ :=
    ((noCopy_sImpL_iff (a := Formula.imp x y)).mp
      ((hsubA _ (self_mem_sub _)).2.2)).1
  have hΓ₂cΓ : ∀ z ∈ Γ₂, z ∈ c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp (hsub₂ z hz) with heq | hz'
    · exact heq.symm ▸ List.mem_cons_self
    · rcases List.mem_cons.mp hz' with heq | hz''
      · exact absurd (heq ▸ hz) hnaΓ₂
      · exact List.mem_cons_of_mem c hz''
  have hR2k : scrk (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ)
      (Δ := Δ) (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) ≤ k := by
    have hh := h.2.2.1
    rw [scrk_sCut] at hh
    omega
  have hA2k : scrk A2 ≤ k := by
    have hh := hR2k
    rw [scrk_sImpL] at hh
    omega
  have hxSub : x ∈ sub (Formula.imp x y) := sub_imp_left (self_mem_sub x)
  have hncA2 : NoCopy x A2 :=
    ((noCopy_sImpL_iff (a := x)).mp ((hsubA x hxSub).2.2)).2.1
  have hA2cl : SatCl A2 := ((satCl_sImpL).mp hclR2).1
  obtain ⟨A2', hA2'k, hA2'sat, hA2'nc⟩ := GbMDLCbB.erase_right A2 hnot hncA2 hA2cl
  refine ⟨SDer.mono A2' hΓ₂cΓ (fun z hz => hz), ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff A2' hΓ₂cΓ (fun z hz => hz)).mpr hA2'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) A2' hΓ₂cΓ (fun z hz => hz)).mpr
      (hA2'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).2).2.1))
  · refine (noCopyAll_mono_iff A2' hΓ₂cΓ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hA2'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR2 d hd)).2.1)

/-- **The first fold premise from `B` when the consequent lies in the shared
left context.**  If `y ∈ Γ` then `y :: Γ₁ ⊆ Γ`, so `B` itself is the premise:
no erasure and no passivity hypothesis.  This generalises
`GbMDLBranchBuild.cutFold_of_atom_mem` from `y = atom q` to arbitrary `y`. -/
theorem foldLeftPremise_of_mem_y {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hy : y ∈ Γ) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1 := by
  obtain ⟨-, hclR1, -, -, hnR1, -, hsubA, hsubC⟩ := cutRoot_invariants h.1
  have hnaΓ₁ : Formula.imp x y ∉ Γ₁ :=
    ((noCopy_sImpL_iff (a := Formula.imp x y)).mp
      ((hsubA _ (self_mem_sub _)).2.1)).1
  have hΓ₁Γ : ∀ z ∈ Γ₁, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub₁ hnaΓ₁
  have hR1k : scrk (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ)
      (Δ := c :: Δ) (Γ₁ := Γ₁) hm₁ hsub₁ A B) ≤ k := by
    have hh := h.2.2.1
    rw [scrk_sCut] at hh
    omega
  have hBk : scrk B ≤ k := by
    have hh := hR1k
    rw [scrk_sImpL] at hh
    omega
  have hΓ₁y : ∀ z ∈ y :: Γ₁, z ∈ Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hy
    · exact hΓ₁Γ z hz
  refine ⟨SDer.mono B hΓ₁y (fun z hz => hz), ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B hΓ₁y (fun z hz => hz)).mpr ((satCl_sImpL).mp hclR1).2
  · intro b hb
    exact (noCopy_mono_iff (a := b) B hΓ₁y (fun z hz => hz)).mpr
      (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).1).2.2)
  · refine (noCopyAll_mono_iff B hΓ₁y (fun z hz => hz)).mpr ?_
    intro d hd
    exact ((noCopy_sImpL_iff (a := d)).mp (hnR1 d hd)).2.2

/-- **The second fold premise from `B2` when `y ∈ Γ`.** -/
theorem foldRightPremise_of_mem_y {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hy : y ∈ Γ) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2 := by
  obtain ⟨-, -, hclR2, -, -, hnR2, hsubA, hsubC⟩ := cutRoot_invariants h.1
  have hnaΓ₂ : Formula.imp x y ∉ Γ₂ :=
    ((noCopy_sImpL_iff (a := Formula.imp x y)).mp
      ((hsubA _ (self_mem_sub _)).2.2)).1
  have hΓ₂cΓ : ∀ z ∈ Γ₂, z ∈ c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp (hsub₂ z hz) with heq | hz'
    · exact heq.symm ▸ List.mem_cons_self
    · rcases List.mem_cons.mp hz' with heq | hz''
      · exact absurd (heq ▸ hz) hnaΓ₂
      · exact List.mem_cons_of_mem c hz''
  have hR2k : scrk (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ)
      (Δ := Δ) (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) ≤ k := by
    have hh := h.2.2.1
    rw [scrk_sCut] at hh
    omega
  have hB2k : scrk B2 ≤ k := by
    have hh := hR2k
    rw [scrk_sImpL] at hh
    omega
  have hΓ₂y : ∀ z ∈ y :: Γ₂, z ∈ c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_of_mem c hy
    · exact hΓ₂cΓ z hz
  refine ⟨SDer.mono B2 hΓ₂y (fun z hz => hz), ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B2 hΓ₂y (fun z hz => hz)).mpr ((satCl_sImpL).mp hclR2).2
  · intro b hb
    exact (noCopy_mono_iff (a := b) B2 hΓ₂y (fun z hz => hz)).mpr
      (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).2).2.2)
  · refine (noCopyAll_mono_iff B2 hΓ₂y (fun z hz => hz)).mpr ?_
    intro d hd
    exact ((noCopy_sImpL_iff (a := d)).mp (hnR2 d hd)).2.2

/-! ### The composed folds -/

/-- **The fold at rank `k` when the consequent `y` is passive in both inner
premises.**  New closed route: both fold premises are the erasures of `B`/`B2`. -/
theorem cutFold_of_passive_y {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hnotB : ¬ Uses y B) (hnotB2 : ¬ Uses y B2) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, ha1⟩ := foldLeftPremise_of_passive_y h hnotB
  obtain ⟨U2, h2, hc2, hn2, ha2⟩ := foldRightPremise_of_passive_y h hnotB2
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, ha1, ha2⟩

/-- **The fold at rank `k` when the antecedent `x` is passive in both inner
premises.**  Dual new route: both fold premises are the right-erasures of
`A`/`A2`. -/
theorem cutFold_of_passive_x {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hnotA : ¬ Uses x A) (hnotA2 : ¬ Uses x A2) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, ha1⟩ := foldLeftPremise_of_passive_x h hnotA
  obtain ⟨U2, h2, hc2, hn2, ha2⟩ := foldRightPremise_of_passive_x h hnotA2
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, ha1, ha2⟩

/-- **The fold at rank `k` when the consequent lies in the shared left
context.**  Both fold premises are weakenings of `B`/`B2`; no erasure and no
passivity is needed. -/
theorem cutFold_of_mem_y {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hy : y ∈ Γ) : CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, ha1⟩ := foldLeftPremise_of_mem_y h hy
  obtain ⟨U2, h2, hc2, hn2, ha2⟩ := foldRightPremise_of_mem_y h hy
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, ha1, ha2⟩

/-- **The mixed route**: the consequent passive in `B`, the antecedent passive in
`A2`.  The two erasure axes are independent per premise. -/
theorem cutFold_of_passive_mixed {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hnotB : ¬ Uses y B) (hnotA2 : ¬ Uses x A2) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, ha1⟩ := foldLeftPremise_of_passive_y h hnotB
  obtain ⟨U2, h2, hc2, hn2, ha2⟩ := foldRightPremise_of_passive_x h hnotA2
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, ha1, ha2⟩


/-! ## 4. An inhabited residual instance with the `Q`-closure failing -/

/-- The antecedent `atom 2 → atom 3`. -/
abbrev rlX : Formula := Formula.imp (Formula.atom 2) (Formula.atom 3)

/-- The consequent `atom 0`. -/
abbrev rlY : Formula := Formula.atom 0

/-- The cut formula `(atom 2 → atom 3) → atom 0`. -/
abbrev rlA : Formula := Formula.imp rlX rlY

/-- The compound inner cut formula `□(atom 5)`. -/
abbrev rlC : Formula := Formula.box (Formula.atom 5)

/-- The branch principal `atom 5 → atom 5`. -/
abbrev rlP : Formula := Formula.imp (Formula.atom 5) (Formula.atom 5)

/-- The `Q`-tree implication `atom 5 → atom 0`. -/
abbrev rlU : Formula := Formula.imp (Formula.atom 5) (Formula.atom 0)

/-- The left context `[atom 0, □⊥, atom 5, atom 5 → atom 0]`. -/
abbrev rlΓ : List Formula :=
  [Formula.atom 0, Formula.box Formula.bot, Formula.atom 5, rlU]

/-- The right context `[atom 5, atom 5 → atom 5]`. -/
abbrev rlΔ : List Formula := [Formula.atom 5, rlP]

/-- The outer `→R` tail (the whole right context). -/
abbrev rlΔ₁ : List Formula := rlΔ

/-- The first `→L` premise's tail `[□⊥]`. -/
abbrev rlΓ₁ : List Formula := [Formula.box Formula.bot]

/-- The second `→L` premise's tail `[□⊥]`. -/
abbrev rlΓ₂ : List Formula := [Formula.box Formula.bot]

/-- The `→L` at `atom 5 → atom 0` inside `Q`: the initial sequent on `atom 5`. -/
abbrev rlQ1 : SDer true [Formula.atom 5] (Formula.atom 5 :: rlY :: rlΔ₁) :=
  SDer.ax (p := 5) (by simp) (by simp [rlY, rlΔ₁, rlΔ, rlP])

/-- The `→L`'s second premise inside `Q`: the initial sequent on `atom 0`. -/
abbrev rlQ2 : SDer true (Formula.atom 0 :: [Formula.atom 5]) (rlY :: rlΔ₁) :=
  SDer.ax (p := 0) (by simp) (by simp [rlY, rlΔ₁, rlΔ, rlP])

/-- **The outer `→R` premise** `Q : x :: Γ ⊢ y :: Δ₁`, whose explicit `→L` tail
`[atom 5]` fails the off-`sub a` closure (`atom 5 ∈ sub c \ sub a`). -/
abbrev rlQ : SDer true (rlX :: rlΓ) (rlY :: rlΔ₁) :=
  SDer.sImpL (x := Formula.atom 5) (y := Formula.atom 0)
    (Γ := rlX :: rlΓ) (Δ := rlY :: rlΔ₁) (Γ₁ := [Formula.atom 5])
    (by simp [rlX, rlΓ, rlU]) (by simp [rlX, rlΓ, rlU]) rlQ1 rlQ2

/-- The outer left premise `L : Γ ⊢ a :: Δ` (`→R` at `a` over `Q`). -/
abbrev rlL : SDer true rlΓ (rlA :: rlΔ) :=
  SDer.sImpR (x := rlX) (y := rlY) (Γ := rlΓ) (Δ := rlA :: rlΔ) (Δ₁ := rlΔ₁)
    (by simp [rlA]) (by simp [rlA, rlΔ, rlΔ₁, rlP]) rlQ

/-- The first `→L` premise `A : Γ₁ ⊢ x :: c :: Δ` (`T` at `□⊥` over `⊥`-left). -/
abbrev rlA1 : SDer true rlΓ₁ (rlX :: rlC :: rlΔ) :=
  SDer.sT (b := Formula.bot) (Γ := rlΓ₁) (Δ := rlX :: rlC :: rlΔ) (Γ₁ := [])
    (by simp [rlΓ₁]) (by simp)
    (SDer.botL (Γ := Formula.bot :: []) (Δ := rlX :: rlC :: rlΔ) (by simp))

/-- The second `→L` premise `B : y :: Γ₁ ⊢ c :: Δ` (`4` at `c` over `T` at
`□⊥` over `⊥`-left). -/
abbrev rlB1 : SDer true (rlY :: rlΓ₁) (rlC :: rlΔ) :=
  SDer.sFour (b := Formula.atom 5) (Γ := rlY :: rlΓ₁) (Δ := rlC :: rlΔ)
    (Γ₁ := [Formula.box Formula.bot])
    (by simp [rlC, rlΔ, rlP])
    (by
      intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      rw [mem_boxes]
      exact ⟨by simp [rlY, rlΓ₁], rfl⟩)
    (SDer.sT (b := Formula.bot) (Γ := [Formula.box Formula.bot])
      (Δ := [Formula.atom 5]) (Γ₁ := []) (by simp) (by simp)
      (SDer.botL (Γ := Formula.bot :: []) (Δ := [Formula.atom 5]) (by simp)))

/-- **The inner left premise** `R1 : a :: Γ ⊢ c :: Δ` (`→L` at `a`). -/
abbrev rlR1 : SDer true (rlA :: rlΓ) (rlC :: rlΔ) :=
  SDer.sImpL (x := rlX) (y := rlY) (Γ := rlA :: rlΓ) (Δ := rlC :: rlΔ)
    (Γ₁ := rlΓ₁) (by simp [rlA]) (by simp [rlΓ₁, rlΓ, rlA]) rlA1 rlB1

/-- The second `→L` premise's first half `A2 : Γ₂ ⊢ x :: Δ` (`T` at `□⊥`). -/
abbrev rlA2 : SDer true rlΓ₂ (rlX :: rlΔ) :=
  SDer.sT (b := Formula.bot) (Γ := rlΓ₂) (Δ := rlX :: rlΔ) (Γ₁ := [])
    (by simp [rlΓ₂]) (by simp)
    (SDer.botL (Γ := Formula.bot :: []) (Δ := rlX :: rlΔ) (by simp))

/-- The second `→L` premise's second half `B2 : y :: Γ₂ ⊢ Δ` (`T` at `□⊥`). -/
abbrev rlB2 : SDer true (rlY :: rlΓ₂) rlΔ :=
  SDer.sT (b := Formula.bot) (Γ := rlY :: rlΓ₂) (Δ := rlΔ) (Γ₁ := [])
    (by simp [rlY, rlΓ₂]) (by simp)
    (SDer.botL (Γ := Formula.bot :: []) (Δ := rlΔ) (by simp))

/-- **The inner right premise** `R2 : c :: a :: Γ ⊢ Δ` (`→L` at `a`). -/
abbrev rlR2 : SDer true (rlC :: rlA :: rlΓ) rlΔ :=
  SDer.sImpL (x := rlX) (y := rlY) (Γ := rlC :: rlA :: rlΓ) (Δ := rlΔ)
    (Γ₁ := rlΓ₂) (by simp [rlA, rlC, rlΓ, rlU])
    (by simp [rlΓ₂, rlC, rlA, rlΓ, rlU]) rlA2 rlB2

/-- The inner cut on `c`. -/
abbrev rlInner : SDer true (rlA :: rlΓ) rlΔ := SDer.sCut rfl rlR1 rlR2

/-- The row's cut node. -/
abbrev rlCut : SDer true rlΓ rlΔ := SDer.sCut rfl rlL rlInner

/-! ### The row's data -/

theorem rl_sub_a (b : Formula) (hb : b ∈ sub rlA) :
    b = rlA ∨ b = rlX ∨ b = Formula.atom 2 ∨ b = Formula.atom 3 ∨
      b = Formula.atom 0 := by
  simpa [rlA, rlX, sub] using hb

theorem rl_sub_c (b : Formula) (hb : b ∈ sub rlC) :
    b = rlC ∨ b = Formula.atom 5 := by
  simpa [rlC, sub] using hb

theorem rl_nc_L_of_subA : ∀ b ∈ sub rlA, NoCopy b rlL := by
  intro b hb
  rcases rl_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, rlL, rlQ, rlΔ₁, rlΔ, rlP, rlU, rlX, rlY, rlA, rlC]

theorem rl_nc_R1_of_subA : ∀ b ∈ sub rlA, NoCopy b rlR1 := by
  intro b hb
  rcases rl_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, rlR1, rlA1, rlB1, rlΓ₁, rlΓ, rlΔ, rlP, rlU, rlX, rlY, rlA, rlC]

theorem rl_nc_R2_of_subA : ∀ b ∈ sub rlA, NoCopy b rlR2 := by
  intro b hb
  rcases rl_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, rlR2, rlA2, rlB2, rlΓ₂, rlC, rlA, rlΓ, rlΔ, rlP, rlU, rlX, rlY]

theorem rl_nc_R1_of_subC : ∀ b ∈ sub rlC, NoCopy b rlR1 := by
  intro b hb
  rcases rl_sub_c b hb with rfl | rfl <;>
    simp [NoCopy, rlR1, rlA1, rlB1, rlΓ₁, rlΓ, rlΔ, rlP, rlU, rlX, rlY, rlA, rlC]

theorem rl_nc_R2_of_subC : ∀ b ∈ sub rlC, NoCopy b rlR2 := by
  intro b hb
  rcases rl_sub_c b hb with rfl | rfl <;>
    simp [NoCopy, rlR2, rlA2, rlB2, rlΓ₂, rlC, rlA, rlΓ, rlΔ, rlP, rlU, rlX, rlY]

theorem rl_satCl_Q : SatCl rlQ := by
  simp [SatCl, rlQ, rlQ1, rlQ2]

theorem rl_satCl_L : SatCl rlL := by
  simp [SatCl, rlL, rlQ, rlQ1, rlQ2]

theorem rl_satCl_R1 : SatCl rlR1 := by
  simp [SatCl, rlR1, rlA1, rlB1]

theorem rl_satCl_R2 : SatCl rlR2 := by
  simp [SatCl, rlR2, rlA2, rlB2]

theorem rl_satCl_inner : SatCl rlInner :=
  (satCl_cut rfl rlR1 rlR2).mpr
    ⟨fun b hb => ⟨rl_nc_R1_of_subC b hb, rl_nc_R2_of_subC b hb⟩,
      rl_satCl_R1, rl_satCl_R2⟩

theorem rl_satClS : SatClS [] rlCut := by
  refine ⟨?_, fun z hz => by simp at hz⟩
  exact (satCl_cut rfl rlL rlInner).mpr
    ⟨fun b hb => ⟨rl_nc_L_of_subA b hb,
      (noCopy_sCut_iff rfl rlR1 rlR2).mpr
        ⟨rl_nc_R1_of_subA b hb, rl_nc_R2_of_subA b hb⟩⟩,
      rl_satCl_L, rl_satCl_inner⟩

theorem rl_scrk_L : scrk rlL = 0 := by
  simp [rlL, rlQ, rlQ1, rlQ2]

theorem rl_scrk_inner : scrk rlInner = 1 := by
  simp [rlInner, rlR1, rlR2, rlA1, rlA2, rlB1, rlB2, rlC, rank_box, rank_atom]

theorem rl_rank : rank rlA = 1 + 1 := by
  simp [rlA, rlX, rank_imp, rank_atom]

theorem rl_uses_R1 : Uses rlA rlR1 := Or.inl rfl

theorem rl_uses_R2 : Uses rlA rlR2 := Or.inl rfl

theorem rl_c_not_sub_a : rlC ∉ sub rlA := by
  simp [rlC, rlA, rlX, sub]

theorem rl_a_not_mem_left : rlA ∉ rlΓ := by
  simp [rlA, rlX, rlY, rlΓ, rlU]

theorem rl_nonAtom : NonAtom rlC :=
  nonAtom_of_eq_box rfl

/-- **The off-`sub a` closure of `Q` fails**: `atom 5 ∈ sub c \ sub a` occurs in
`rlQ`'s explicit `→L` tail. -/
theorem rl_offSub_fails : ¬ (∀ b ∈ sub rlC, b ∉ sub rlA → NoCopy b rlQ) := by
  intro h
  have h5c : Formula.atom 5 ∈ sub rlC := by simp [rlC, sub]
  have h5a : Formula.atom 5 ∉ sub rlA := by simp [rlA, rlX, sub]
  have hnc := h (Formula.atom 5) h5c h5a
  simp [NoCopy, rlQ, rlX, rlY, rlA, rlC] at hnc

/-! ### The row and the fold -/

/-- **The residual row `rl`.**  Both inner premises are rooted at `→L` at
`rlA`, the off-`sub a` closure of `Q` fails, and the row's data hold at `k = 1`. -/
theorem rl_shape :
    EssLeftRootRow (S := []) (k := 1) (Γ := rlΓ) (Δ := rlΔ) (Δ₁ := rlΔ₁)
      (Γ₁ := rlΓ₁) (Γ₂ := rlΓ₂) (x := rlX) (y := rlY) (c := rlC)
      (hm := List.mem_cons_self) (hsub := by simp [rlΔ₁, rlΔ, rlP, rlA])
      (Q := rlQ) (hm₁ := List.mem_cons_self)
      (hsub₁ := by simp [rlΓ₁, rlΓ, rlA, rlU])
      (A := rlA1) (B := rlB1) (hm₂ := by simp [rlA, rlC, rlΓ, rlU])
      (hsub₂ := by simp [rlΓ₂, rlC, rlA, rlΓ, rlU]) (A2 := rlA2) (B2 := rlB2) :=
  ⟨rl_satClS, by rw [rl_scrk_L]; omega, by rw [rl_scrk_inner]; omega,
    rl_nonAtom, Or.inl rl_uses_R1, rl_rank, rl_c_not_sub_a, rl_a_not_mem_left⟩

/-- **Both branches at `rl` are initial sequents**: `atom 0` is shared by the
two branch contexts. -/
theorem rl_branchClosed_left :
    BranchClosed (branchForbidden [] rlA rlC) 1 (rlX :: rlΓ) (rlY :: rlC :: rlΔ) :=
  BranchClosed.ax (p := 0) (by simp [rlX, rlΓ, rlU]) (by simp [rlY, rlΔ, rlP])

theorem rl_branchClosed_right :
    BranchClosed (branchForbidden [] rlA rlC) 1 (rlX :: rlC :: rlΓ) (rlY :: rlΔ) :=
  BranchClosed.ax (p := 0) (by simp [rlX, rlC, rlΓ, rlU]) (by simp [rlY, rlΔ, rlP])

theorem rl_branchLeft : LeftBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY :=
  leftBranch_of_branchClosed rl_branchClosed_left

theorem rl_branchRight : RightBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY :=
  rightBranch_of_branchClosed rl_branchClosed_right

/-- **The fold at `rl` at the row's rank**, through the branch closed forms:
the closure route is blocked, the branch route is not. -/
theorem rl_cutFold : CutFold [] 1 rlΓ rlΔ rlC :=
  cutFold_of_branchClosed (h := rl_shape) rl_branchClosed_left rl_branchClosed_right

/-- The consequent is passive in `B`. -/
theorem rl_passive_B_y : ¬ Uses rlY rlB1 := by
  intro h
  simp [Uses, rlB1, rlY, rlC, rlP, rlU] at h

/-- The consequent is passive in `B2`. -/
theorem rl_passive_B2_y : ¬ Uses rlY rlB2 := by
  intro h
  simp [Uses, rlB2, rlY, rlC] at h

/-- **The fold at `rl` through the new passivity route** (non-vacuity of
`cutFold_of_passive_y`). -/
theorem rl_cutFold_via_passive : CutFold [] 1 rlΓ rlΔ rlC :=
  cutFold_of_passive_y (h := rl_shape) rl_passive_B_y rl_passive_B2_y

/-- **The residual instance, assembled.**  Row data at `k = 1`, both inner
premises rooted at `→L` at `a`, `c ∉ sub a`, `a ∉ Γ`, both essential uses, the
off-`sub a` closure of `Q` failing, both branches, and the fold at the row's
rank. -/
theorem rl_instance :
    SatClS [] rlCut ∧ scrk rlL ≤ 1 ∧ scrk rlInner ≤ 1 ∧ rank rlA = 1 + 1 ∧
      NonAtom rlC ∧ rlC ∉ sub rlA ∧ rlA ∉ rlΓ ∧
      Uses rlA rlR1 ∧ Uses rlA rlR2 ∧
      ¬ (∀ b ∈ sub rlC, b ∉ sub rlA → NoCopy b rlQ) ∧
      (∃ U1 : SDer true rlΓ (rlC :: rlΔ), scrk U1 ≤ 1 ∧ SatCl U1 ∧
        (∀ b ∈ sub rlC, NoCopy b U1) ∧ NoCopyAll [] U1) ∧
      CutFold [] 1 rlΓ rlΔ rlC :=
  ⟨rl_satClS, by rw [rl_scrk_L]; omega, by rw [rl_scrk_inner]; omega, rl_rank,
    rl_nonAtom, rl_c_not_sub_a, rl_a_not_mem_left, rl_uses_R1, rl_uses_R2,
    rl_offSub_fails, GbMDLEssLeftRoot.foldLeftPremise_of_passive_y rl_shape
      rl_passive_B_y, rl_cutFold⟩

/-- **The status of the `→L`-root compound shape with both roots at `→L`.**
The shape is inhabited with the `Q`-tail closure failing and the fold true, so
the closure route is not necessary in the genuinely residual root shape; the
residual frontier is the same shape with the `sub c` tails of `Q` live and no
branch principal in sight. -/
theorem essLeftRoot_status :
    (rlC ∉ sub rlA ∧ rlA ∉ rlΓ ∧
        ¬ (∀ b ∈ sub rlC, b ∉ sub rlA → NoCopy b rlQ) ∧
        CutFold [] 1 rlΓ rlΔ rlC) ∧
      CutFold [] 1 rlΓ rlΔ rlC :=
  ⟨⟨rl_c_not_sub_a, rl_a_not_mem_left, rl_offSub_fails, rl_cutFold⟩, rl_cutFold⟩


/-! ## 5. The merge construction consumes exactly the `Q`-closure, and the
route census at the shape -/

/-- **The merge construction at the shape.**  `GbMDLBranchBuild.leftBranch_of_q_closure`
merges `A`, `Q` and `B` (two retained subformula cuts, on `x` and on `y`) and
consumes exactly the `Q`-tail closure over `sub c`.  This is the obligation the
transport through `Q` needs and which the row does not determine (§4). -/
theorem leftBranch_of_qClosure {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y :=
  GbMDLBranchBuild.leftBranch_of_q_closure (ha := rfl) hm hsub Q hm₁ hsub₁ A B
    (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
      (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2) h.1 h.2.1 h.2.2.1 h.2.2.2.2.2.1 hq

/-- **The dual merge construction at the shape.** -/
theorem rightBranch_of_qClosure {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    RightBranch S k Γ Δ (Formula.imp x y) c x y :=
  GbMDLBranchBuild.rightBranch_of_q_closure (ha := rfl) hm hsub Q
    (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
      (Γ₁ := Γ₁) hm₁ hsub₁ A B) hm₂ hsub₂ A2 B2 h.1 h.2.1 h.2.2.1
    h.2.2.2.2.2.1 hq

/-- **The route census at the shape**: since `c ∉ sub a`, the only two closed
route data are the `Q`-tail closure over `sub c` and the branch pair, and each
gives the fold at rank `k`. -/
theorem cutFold_of_routes {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hroute : (∀ b ∈ sub c, NoCopy b Q) ∨
      (LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
        RightBranch S k Γ Δ (Formula.imp x y) c x y)) :
    CutFold S k Γ Δ c := by
  rcases hroute with hq | hbr
  · exact cutFold_of_qClosure h hq
  · exact cutFold_of_branchPair h hbr.1 hbr.2

/-- **`rl` inhabits the project's residual**: the `EssCompoundResidual` of
`GbMDLEssCompound` is inhabited with **both** inner premises rooted at `→L` at
`a`, `c ∉ sub a`, and the off-`sub a` closure failing. -/
theorem rl_residual : EssCompoundResidual [] 1 rlΓ rlΔ rlA rlC rlL rlR1 rlR2 :=
  essLeftRoot_residual rl_shape


/-! ### The root shapes, explicitly -/

/-- `rlR1` **is** the `→L` node at `a`: the first residual root. -/
theorem rl_root_left : rlR1 =
    SDer.sImpL (x := rlX) (y := rlY) (Γ := rlA :: rlΓ) (Δ := rlC :: rlΔ)
      (Γ₁ := rlΓ₁) (by simp [rlA]) (by simp [rlΓ₁, rlΓ, rlA]) rlA1 rlB1 := rfl

/-- `rlR2` **is** the `→L` node at `a`: the second residual root. -/
theorem rl_root_right : rlR2 =
    SDer.sImpL (x := rlX) (y := rlY) (Γ := rlC :: rlA :: rlΓ) (Δ := rlΔ)
      (Γ₁ := rlΓ₂) (by simp [rlA, rlC, rlΓ, rlU])
      (by simp [rlΓ₂, rlC, rlA, rlΓ, rlU]) rlA2 rlB2 := rfl

/-- `rlL` **is** the `→R` node at `a`. -/
theorem rl_root_outer : rlL =
    SDer.sImpR (x := rlX) (y := rlY) (Γ := rlΓ) (Δ := rlA :: rlΔ) (Δ₁ := rlΔ₁)
      (by simp [rlA]) (by simp [rlA, rlΔ, rlΔ₁, rlP]) rlQ := rfl


/-- **The branches' semantic half is a theorem.**  The row's own cut node is a
derivation of `Γ ⊢ Δ`, so by soundness and weakening both branch sequents are
valid.  The residual is therefore purely the tail discipline; validity is never
the obstruction. -/
theorem essLeftRoot_branchSequent_valid {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
    {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
    {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
    {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
    {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
    {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
    {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    SValid (x :: Γ) (y :: c :: Δ) ∧ SValid (x :: c :: Γ) (y :: Δ) := by
  have hcut : SValid Γ Δ :=
    SDer.sound (SDer.sCut rfl
      (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
        (Δ₁ := Δ₁) hm hsub Q)
      (SDer.sCut rfl
        (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
          (Γ₁ := Γ₁) hm₁ hsub₁ A B)
        (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
          (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2)))
  exact ⟨sValid_mono hcut (fun z hz => List.mem_cons_of_mem x hz)
      (fun z hz => List.mem_cons_of_mem y (List.mem_cons_of_mem c hz)),
    sValid_mono hcut (fun z hz => List.mem_cons_of_mem x (List.mem_cons_of_mem c hz))
      (fun z hz => List.mem_cons_of_mem y hz)⟩


/-- **The full `Q`-tail closure fails at `rl`** (not only its off-`sub a` part),
so the closure route `cutFold_of_qClosure` / `leftBranch_of_qClosure` is blocked
at the instance. -/
theorem rl_qClosure_fails : ¬ (∀ b ∈ sub rlC, NoCopy b rlQ) :=
  fun h => rl_offSub_fails (fun b hb hnot => h b hb)

/-- The antecedent is passive in `A`. -/
theorem rl_passive_A_x : ¬ Uses rlX rlA1 := by
  intro h
  simp [Uses, rlA1, rlX, rlΓ₁] at h

/-- The antecedent is passive in `A2`. -/
theorem rl_passive_A2_x : ¬ Uses rlX rlA2 := by
  intro h
  simp [Uses, rlA2, rlX, rlΓ₂] at h

/-- **The fold at `rl` through the dual passivity route**
(non-vacuity of `cutFold_of_passive_x`). -/
theorem rl_cutFold_via_passive_x : CutFold [] 1 rlΓ rlΔ rlC :=
  cutFold_of_passive_x (h := rl_shape) rl_passive_A_x rl_passive_A2_x

end Scripture.Vedic.GbMDLEssLeftRoot
