import Scripture.Vedic.GbMDLGenShape
import Scripture.Vedic.GbMDLBranchGeneral

/-!
# Layer 3 — GbMDL: the essential compound shape of the `Cut`-root fold

`GbMDLGenShape` closed the compound-`c` census on seventeen fresh c-principal
shapes, composed the coverage folds with the essential dichotomy, and exhibited a
compound frontier instance in the **passive** box-atom shape.  It left open the
**essential** compound shape with no fresh principal: `Uses a R1 ∨ Uses a R2` at a
compound `c` with `c ∉ sub a`, where none of the fresh c-principal branch shapes
applies and no fresh atom is available for the branch tails.  This module
censuses that shape.

## What is proved

### §1. The shape, and its immediate consequences

* `EssCompoundRow` — the row of the `Cut` root with `NonAtom c` and essential use
  of `a` by the inner cut; it does **not** constrain `c` against `sub a`, so the
  `c ∈ sub a` routes are stated over it and are not vacuous.  `EssCompoundShape`
  adds `c ∉ sub a` (the open census shape), and `EssCompoundResidual` adds
  `a ∉ Γ` (the complement of the contraction side).
* `essCompound_c_ne_a`, `essCompound_a_mem_sub`, and the projections
  (`essCompoundRow_satClS`, `essCompoundRow_scrk_left`,
  `essCompoundRow_scrk_inner`, `essCompoundRow_nonAtom`,
  `essCompoundRow_essential` for the row; `essCompound_satClS`,
  `essCompound_scrk_left`, `essCompound_scrk_inner`, `essCompound_nonAtom`,
  `essCompound_not_mem_sub`, `essCompound_essential` for the shape).

### §2. The closed routes, composed

Each theorem composes one inherited route with the essential compound row (or
shape, where `c ∉ sub a` is needed), at the row's own rank `k` unless stated:

* `cutFold_of_essCompound_of_mem_left` — the contraction side `a ∈ Γ`
  (`GbMDLCutEssential.cutFold_of_mem_left`), with no hypothesis on `c` or on the
  root shape.
* `cutFold_of_essCompound_succ_of_mem_sub` — `c ∈ sub a` at rank `k + 1`
  (`GbMDLCutRoot.cutFold_succ_of_sub`); no root-shape hypothesis.
* `cutFold_of_essCompound_sImpL_roots_of_mem_sub`,
  `..._of_offSub`, `..._of_qClosure`, `..._of_branchPair`,
  `..._of_branchClosed` — the `→L`-root shape (both inner premises rooted at
  `→L` at `a`) under, respectively, `c ∈ sub a`, the off-`sub a` tail closure of
  `Q`, the full `Q`-tail closure, an explicit branch pair, and the two branch
  closed forms.  These re-export `GbMDLCutEssential`/`GbMDLEssentialRoot`/
  `GbMDLBranchBuild`/`GbMDLQFree`/`GbMDLBranchGeneral` at the shape.
* `cutFold_of_essCompound_sImpL_roots_of_routes` — one statement: in the
  `→L`-root shape, the fold holds if **any** of the three closed-route data
  holds (`c ∈ sub a`, the off-`sub a` closure, or the branch pair).

### §2b. The `→R`-root route: `a ∈ c :: Δ`

The compound census's earlier routes all inspect the **left** premise's root
(`→L` at `a`) or its contraction.  The essential `→R`-root shape has `a` in the
*right* context, `a ∈ c :: Δ`; when `a ≠ c` this forces `a ∈ Δ`, and the *outer*
`→R` node at `a` can be re-fired with the inner cut formula `c` in its conclusion
context:

* `cutFold_of_mem_right_of_offSub` — **new construction**: if `a ∈ c :: Δ` and
  `a ≠ c`, then the two fold premises are `→R` at `a` over `Q` (unchanged) and
  over `Q` widened to `c :: Γ`; both are disciplined as soon as `L`'s
  off-`sub a` left closure `∀ b ∈ sub c, b ∉ sub a → NoCopy b L` holds.  The row
  itself supplies `NoCopy b L` on `sub a`, so only the off-`sub a` part is a
  hypothesis.  No `→L` decomposition, no branch, and no rank step is consumed.
* `cutFold_of_essCompound_mem_right_of_offSub` — the same at the essential
  compound shape.
* `cutFold_of_mem_right_of_sub_subset` /
  `cutFold_of_essCompound_mem_right_of_sub_subset` — `sub c ⊆ sub a` discharges
  the closure, so the `→R`-root shape is closed at rank `k` with no closure
  hypothesis.
* `cutFold_of_mem_right_of_mem_sub` /
  `cutFold_of_essCompound_mem_right_of_mem_sub` — in the `→R`-root shape with
  `c ∈ sub a`: the inner-equal closure if `c = a`, the re-firing construction
  otherwise; unconditional at rank `k` (over the row, so not vacuous).
* `cutFold_of_essCompound_mem_right_of_routes` — one statement: in the `→R`-root
  shape, the fold holds if either `sub c ⊆ sub a` or the off-`sub a` closure
  holds.

### §3. The `→R`-root essential compound shape is inhabited and fold-positive

`mr` — `Γ = [atom 0, □⊥]`, `Δ = [a]`, `a = (atom 2 → atom 3) → atom 0`,
`c = □(atom 5)`, `k = 1`.  Both inner premises are `→R` at `a` over the same
initial sequent, so **both** are essential at their root and the passive route is
unavailable; there is no `→L` root, so no `c`-principal branch shape applies;
`c ∉ sub a`; and every atom in the branch contexts lies in `sub c ∪ sub a`, so no
fresh atom exists.  The row data and the fold are kernel-checked
(`mr_instance`); the fold is produced by the §2b construction, not by any
earlier route.

### §4. The `→L`-root shape with failing closure is inhabited and fold-positive

`lr` — `Γ = [atom 0, □⊥]`, `Δ = [atom 5, P, atom 0 → atom 0]` with
`P = atom 5 → atom 5`, `a = (atom 2 → atom 3) → atom 0`, `c = □(atom 5)`,
`k = 1`.  The inner left premise is `→L` at `a` (essential at its root), the
inner right premise is passive, `c ∉ sub a`, `c` is the box-atom shape outside
all seventeen fresh c-principal forms, no fresh atom occurs in the branch
contexts, and the off-`sub a` closure of `Q` **fails** (`lr_offSub_fails`):
`atom 5 ∈ sub c \ sub a` occurs in `Q`'s explicit `→R` tail.  Both branches are
nevertheless closed by the canonical `BranchClosed` forms (`lr_branchClosed_left`,
`lr_branchClosed_right`), so the fold holds at rank `k`
(`lr_cutFold_via_branchClosed`).  This is the compound analogue of
`es_offSub_boundary`: the closure route is sufficient but not necessary at a
compound cut formula, and the transplant criterion covers the shape the concrete
census misses.

### §5. The status of the residual

`essCompound_inhabited` states both inhabited shapes explicitly, and
`essentialCompound_status` packages the two, the non-vacuity facts (the passive
route is unavailable at `mr`; the off-`sub a` closure fails at `lr`), and the new
route's non-vacuity.  So the essential
compound shape with no fresh principal is **inhabited**, and inhabited
fold-positively in both of its root shapes — it cannot be excluded from the
census, and the remaining question is a uniform construction (or a countermodel)
in the shapes the routes do not reach.

## What remains, exactly

1. **The `→L`-root shape outside all route data.**  With both inner premises
   rooted at `→L` at `a`, `c ∉ sub a`, failing off-`sub a` closure and no branch
   pair, the fold is open.  `lr` inhabits this shape with the branches closed
   (so the fold holds), which shows the branch pair is not forbidden there; no
   uniform construction of the branch pair and no failing instance is known.
2. **The non-`→L`, non-`→R` essential roots.**  If the essential use is deep
   (`UsesBelow`) or the row's `a` is in neither `c :: Δ` nor an exposed `→L`
   root, `§2b`'s re-firing does not apply (`a` is not a principal of the outer
   commit), and no construction of the fold is available; the deep-use residual
   of `GbMDLDeepUseFold`/`GbMDLDeepBranch` is the neighbouring open obligation.
3. **No uninhabitability.**  The essential compound shape with no fresh
   principal is inhabited in both root shapes with the fold true, so the
   compound stripe cannot be closed by excluding the shape; a closure must go
   through a construction or a genuine negative instance.

**Frontier sentence.**  In the essential compound shape (`c` non-atomic,
`c ∉ sub a`, `Uses a R1 ∨ Uses a R2`) the fold at rank `k` is a theorem on the
contraction side (`cutFold_of_essCompound_of_mem_left`), at rank `k + 1` when
`c ∈ sub a`, at rank `k` in the `→L`-root shape under `c ∈ sub a`, the
off-`sub a` closure of `Q`, or an explicit/closed branch pair, and — by the new
re-firing of the outer `→R` at `a` — at rank `k` in the `→R`-root shape
(`a ∈ c :: Δ`) under `c ∈ sub a` or the off-`sub a` closure; the shape is
inhabited in both root shapes with the fold true (`mr_instance`,
`lr_cutFold_via_branchClosed`, `essCompound_inhabited`),
one of them with the off-`sub a` closure failing (`lr_offSub_fails`), so no
closed route is necessary and no uninhabitability holds; the residual is the
`→L`-root shape with no route data and the deep essential uses, with no
counterexample and no uniform construction known.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLEssCompound

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLCutEssential
open Scripture.Vedic.GbMDLEssentialRoot
open Scripture.Vedic.GbMDLDeepUseFold
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLStripeFour
open Scripture.Vedic.GbMDLStripeFive
open Scripture.Vedic.GbMDLStripeSix
open Scripture.Vedic.GbMDLQFree
open Scripture.Vedic.GbMDLBranchBuild
open Scripture.Vedic.GbMDLGenShape
open Scripture.Vedic.GbMDLBranchGeneral

/-! ## 1. The essential compound shape -/

/-- **The essential compound row of the `Cut` root.**  The row's `SatClS` data,
both rank bounds, a non-atomic inner cut formula, and essential use of `a` by the
inner cut.  It carries no hypothesis on `c` against `sub a`, on the root of the
inner premises, or on `a ∉ Γ`; the `c ∈ sub a` routes are stated here so that
they are not vacuous. -/
def EssCompoundRow (S : List Formula) (k : Nat) (Γ Δ : List Formula)
    (a c : Formula) (L : SDer true Γ (a :: Δ))
    (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ) : Prop :=
  SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)) ∧
    scrk L ≤ k ∧ scrk (SDer.sCut rfl R1 R2) ≤ k ∧
      GbMDLGenShape.NonAtom c ∧ (Uses a R1 ∨ Uses a R2)

/-- **The essential compound shape of the open census**: the row together with
`c ∉ sub a`. -/
def EssCompoundShape (S : List Formula) (k : Nat) (Γ Δ : List Formula)
    (a c : Formula) (L : SDer true Γ (a :: Δ))
    (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ) : Prop :=
  EssCompoundRow S k Γ Δ a c L R1 R2 ∧ c ∉ sub a

/-- The **residual**: the essential compound shape with `a` absent from the
shared left context — the complement of the contraction side. -/
def EssCompoundResidual (S : List Formula) (k : Nat) (Γ Δ : List Formula)
    (a c : Formula) (L : SDer true Γ (a :: Δ))
    (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ) : Prop :=
  EssCompoundShape S k Γ Δ a c L R1 R2 ∧ a ∉ Γ

theorem essCompoundResidual_shape {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundResidual S k Γ Δ a c L R1 R2) :
    EssCompoundShape S k Γ Δ a c L R1 R2 :=
  h.1

theorem essCompoundResidual_not_mem_left {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundResidual S k Γ Δ a c L R1 R2) : a ∉ Γ :=
  h.2

theorem essCompoundRow_satClS {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c L R1 R2) :
    SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)) :=
  h.1

theorem essCompoundRow_scrk_left {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c L R1 R2) : scrk L ≤ k :=
  h.2.1

theorem essCompoundRow_scrk_inner {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c L R1 R2) :
    scrk (SDer.sCut rfl R1 R2) ≤ k :=
  h.2.2.1

theorem essCompoundRow_nonAtom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c L R1 R2) : GbMDLGenShape.NonAtom c :=
  h.2.2.2.1

theorem essCompoundRow_essential {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c L R1 R2) : Uses a R1 ∨ Uses a R2 :=
  h.2.2.2.2

theorem essCompound_satClS {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c L R1 R2) :
    SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)) :=
  h.1.1

theorem essCompound_scrk_left {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c L R1 R2) : scrk L ≤ k :=
  h.1.2.1

theorem essCompound_scrk_inner {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c L R1 R2) :
    scrk (SDer.sCut rfl R1 R2) ≤ k :=
  h.1.2.2.1

theorem essCompound_nonAtom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c L R1 R2) : GbMDLGenShape.NonAtom c :=
  h.1.2.2.2.1

theorem essCompound_not_mem_sub {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c L R1 R2) : c ∉ sub a :=
  h.2

theorem essCompound_essential {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c L R1 R2) : Uses a R1 ∨ Uses a R2 :=
  h.1.2.2.2.2

/-- **The inner cut formula is not the outer one.**  `a` is its own subformula,
so `c ∉ sub a` excludes `c = a`. -/
theorem essCompound_c_ne_a {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c L R1 R2) : c ≠ a := by
  intro hca
  exact h.2 (by rw [hca]; exact self_mem_sub a)

/-- **The cut formula is a subformula of itself** (the row's closure point). -/
theorem essCompound_a_mem_sub (a : Formula) : a ∈ sub a :=
  self_mem_sub a

/-! ## 2. The closed routes, composed -/

/-- **The contraction side.**  When `a ∈ Γ` the fold holds at rank `k` by
`GbMDLCutEssential.cutFold_of_mem_left`, with no hypothesis on `c`, on the root
of either inner premise, or on the branches.  (In `EssCompoundResidual` this
route is excluded by definition; the theorem is stated over the row so that the
census records it.  `EssCompoundResidual` carries `a ∉ Γ`, so this route and the
residual are complementary.) -/
theorem cutFold_of_essCompound_of_mem_left {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c L R1 R2) (hmem : a ∈ Γ) :
    CutFold S k Γ Δ c :=
  GbMDLCutEssential.cutFold_of_mem_left h.1 h.2.2.1 hmem

/-- **`c ∈ sub a` at rank `k + 1`**, over the essential compound row and with no
root-shape hypothesis (`GbMDLCutRoot.cutFold_succ_of_sub`).  At the row's own
rank `k` this route needs the `→L` root of both inner premises; see
`cutFold_of_essCompound_sImpL_roots_of_mem_sub`, and for the `→R` root shape
`cutFold_of_essCompound_mem_right_of_mem_sub`. -/
theorem cutFold_of_essCompound_succ_of_mem_sub {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c L R1 R2)
    (hrank : rank a = k + 1) (hc : c ∈ sub a) :
    CutFold S (k + 1) Γ Δ c :=
  GbMDLCutRoot.cutFold_succ_of_sub h.1 h.2.1 h.2.2.1 hrank hc

/-- **The `→L`-root shape with `c ∈ sub a`**: the fold at the row's own rank `k`
(`GbMDLCutEssential.cutFold_of_both_sImpL_roots_of_mem_sub`, improving the
`k + 1` route above).  Both inner premises are rooted at `→L` at `a`. -/
theorem cutFold_of_essCompound_sImpL_roots_of_mem_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q)
      (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))
    (hrank : rank a = k + 1) (hc : c ∈ sub a) :
    CutFold S k Γ Δ c :=
  GbMDLCutEssential.cutFold_of_both_sImpL_roots_of_mem_sub ha hm hsub Q hm₁ hsub₁
    A B hm₂ hsub₂ A2 B2 h.1 h.2.1 h.2.2.1 hrank hc

/-- **The `→L`-root shape under the off-`sub a` closure of `Q`**: the fold at the
row's own rank `k` (`GbMDLEssentialRoot.cutFold_of_both_sImpL_roots_of_off_sub`).
This is the exact closure route the compound census consumes; the row itself
determines the closure on `sub a`, so only the off-`sub a` part is assumed. -/
theorem cutFold_of_essCompound_sImpL_roots_of_offSub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q)
      (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    CutFold S k Γ Δ c :=
  GbMDLEssentialRoot.cutFold_of_both_sImpL_roots_of_off_sub ha hm hsub Q hm₁ hsub₁
    A B hm₂ hsub₂ A2 B2 h.1 h.2.1 h.2.2.1 hrank hq

/-- **The `→L`-root shape under the full `Q`-tail closure**: the fold at rank `k`
(`GbMDLBranchBuild.cutFold_of_q_closure`).  This is the literal
`cutFold_of_q_closure` route of the census; it is the full-closure special case
of the off-`sub a` theorem above. -/
theorem cutFold_of_essCompound_sImpL_roots_of_qClosure {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q)
      (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    CutFold S k Γ Δ c :=
  GbMDLBranchBuild.cutFold_of_q_closure ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    h.1 h.2.1 h.2.2.1 hrank hq

/-- **The branch-pair route at the shape**: in the `→L`-root shape, the two
branches (derivations of `x :: Γ ⊢ y :: c :: Δ` and `x :: c :: Γ ⊢ y :: Δ`)
give the fold at rank `k` and consume no closure of `Q`
(`GbMDLEssentialRoot.cutFold_of_sImpL_root_of_branch`). -/
theorem cutFold_of_essCompound_sImpL_roots_of_branchPair {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q)
      (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))
    (hrank : rank a = k + 1)
    (hbrL : LeftBranch S k Γ Δ a c x y) (hbrR : RightBranch S k Γ Δ a c x y) :
    CutFold S k Γ Δ c :=
  GbMDLEssentialRoot.cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B
    hm₂ hsub₂ A2 B2 h.1 h.2.2.1 hrank hbrL hbrR

/-- **The branch closed forms at the shape**: the decidable, rule-by-rule
criterion `BranchClosed` at the two branch sequents is enough
(`GbMDLBranchGeneral.cutFold_of_branchClosed`); the transplant route may cover
shapes no concrete census does. -/
theorem cutFold_of_essCompound_sImpL_roots_of_branchClosed {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q)
      (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))
    (hrank : rank a = k + 1)
    (hbrL : BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ))
    (hbrR : BranchClosed (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ)) :
    CutFold S k Γ Δ c :=
  GbMDLBranchGeneral.cutFold_of_branchClosed ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
    A2 B2 h.1 h.2.2.1 hrank hbrL hbrR

/-- **The `→L`-root census in one statement**: any one of the three closed-route
data — `c ∈ sub a`, the off-`sub a` closure of `Q`, or an explicit branch pair —
gives the fold at the row's own rank `k`. -/
theorem cutFold_of_essCompound_sImpL_roots_of_routes {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q)
      (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))
    (hrank : rank a = k + 1)
    (hroute : c ∈ sub a ∨ (∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) ∨
      (LeftBranch S k Γ Δ a c x y ∧ RightBranch S k Γ Δ a c x y)) :
    CutFold S k Γ Δ c := by
  rcases hroute with hc | hq | hbr
  · exact cutFold_of_essCompound_sImpL_roots_of_mem_sub ha hm hsub Q hm₁ hsub₁
      A B hm₂ hsub₂ A2 B2 h hrank hc
  · exact cutFold_of_essCompound_sImpL_roots_of_offSub ha hm hsub Q hm₁ hsub₁
      A B hm₂ hsub₂ A2 B2 h hrank hq
  · exact cutFold_of_essCompound_sImpL_roots_of_branchPair ha hm hsub Q hm₁ hsub₁
      A B hm₂ hsub₂ A2 B2 h hrank hbr.1 hbr.2

/-! ## 2b. The `→R` route: re-firing the outer `→R` at `a` with `c` in context -/

/-- **The fold at rank `k` when `a` is in the inner cut's right context.**
`a ∈ c :: Δ` (the exact shape of a `→R` root at `a` for the inner left
premise).  When `a ≠ c`, `a ∈ Δ`; then the outer `→R` node at `a` re-fires with
`c` added to its conclusion context:

`U1 = →R at a over Q : Γ ⊢ c :: Δ`,
`U2 = →R at a over (Q widened to c :: Γ) : c :: Γ ⊢ Δ`.

The tails of both are `Q`'s tail `Δ₁`, which lies in `c :: Δ` because it lies in
`a :: Δ` and `a ∈ Δ`.  The discipline over `sub c` is `L`'s own `NoCopy`, known
from the row on `sub a` and assumed off `sub a`.  No `→L` decomposition, no
branch, and no cut on `a` is consumed: the rank budget is exactly `Q`'s. -/
theorem cutFold_of_mem_right_of_offSub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q) (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hmc : a ∈ c :: Δ) (hne : c ≠ a)
    (hoff : ∀ b ∈ sub c, b ∉ sub a → NoCopy b (SDer.sImpR hm hsub Q)) :
    CutFold S k Γ Δ c := by
  subst ha
  obtain ⟨hclL, -, -, hnL, -, -, hsubA, -⟩ := cutRoot_invariants hS
  have hclQ : SatCl Q := (satCl_sImpR).mp hclL
  have hQk : scrk Q ≤ k := by simpa using hL
  have hca' : c ≠ Formula.imp x y := hne
  have haΔ : Formula.imp x y ∈ Δ := by
    rcases List.mem_cons.mp hmc with heq | hin
    · exact absurd heq.symm hca'
    · exact hin
  have hΓincl : ∀ z ∈ x :: Γ, z ∈ x :: c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)
  have hsubΔ : ∀ z ∈ Δ₁, z ∈ Δ := by
    intro z hz
    rcases List.mem_cons.mp (hsub z hz) with heq | hin
    · rw [heq]
      exact haΔ
    · exact hin
  have hsubΛ : ∀ z ∈ Δ₁, z ∈ c :: Δ := by
    intro z hz
    rcases List.mem_cons.mp (hsub z hz) with heq | hin
    · rw [heq]
      exact List.mem_cons_of_mem c haΔ
    · exact List.mem_cons_of_mem c hin
  have hclos : ∀ b ∈ sub c, b ∉ Δ₁ ∧ NoCopy b Q := by
    intro b hb
    by_cases hba : b ∈ sub (Formula.imp x y)
    · exact (noCopy_sImpR_iff (a := b)).mp ((hsubA b hba).1)
    · exact (noCopy_sImpR_iff (a := b)).mp (hoff b hb hba)
  have hU1k : scrk (SDer.sImpR (Δ := c :: Δ) hmc hsubΛ Q) ≤ k := by
    rw [scrk_sImpR]
    exact hQk
  have hU2k : scrk (SDer.sImpR (Γ := c :: Γ) (Δ := Δ) haΔ hsubΔ
      (SDer.mono Q hΓincl (fun z hz => hz))) ≤ k := by
    rw [scrk_sImpR, scrk_mono]
    exact hQk
  have hU1sat : SatCl (SDer.sImpR (Δ := c :: Δ) hmc hsubΛ Q) :=
    (satCl_sImpR).mpr hclQ
  have hU2sat : SatCl (SDer.sImpR (Γ := c :: Γ) (Δ := Δ) haΔ hsubΔ
      (SDer.mono Q hΓincl (fun z hz => hz))) :=
    (satCl_sImpR).mpr ((satCl_mono_iff Q hΓincl (fun z hz => hz)).mpr hclQ)
  have hU1nc : ∀ b ∈ sub c, NoCopy b (SDer.sImpR (Δ := c :: Δ) hmc hsubΛ Q) := by
    intro b hb
    exact (noCopy_sImpR_iff (a := b)).mpr (hclos b hb)
  have hU2nc : ∀ b ∈ sub c,
      NoCopy b (SDer.sImpR (Γ := c :: Γ) (Δ := Δ) haΔ hsubΔ
        (SDer.mono Q hΓincl (fun z hz => hz))) := by
    intro b hb
    refine (noCopy_sImpR_iff (a := b)).mpr ⟨(hclos b hb).1, ?_⟩
    exact (noCopy_mono_iff (a := b) Q hΓincl (fun z hz => hz)).mpr (hclos b hb).2
  have hU1nS : NoCopyAll S (SDer.sImpR (Δ := c :: Δ) hmc hsubΛ Q) := by
    intro b hb
    exact (noCopy_sImpR_iff (a := b)).mpr ((noCopy_sImpR_iff (a := b)).mp (hnL b hb))
  have hU2nS : NoCopyAll S (SDer.sImpR (Γ := c :: Γ) (Δ := Δ) haΔ hsubΔ
      (SDer.mono Q hΓincl (fun z hz => hz))) := by
    intro b hb
    obtain ⟨hnot, hnc⟩ := (noCopy_sImpR_iff (a := b)).mp (hnL b hb)
    exact (noCopy_sImpR_iff (a := b)).mpr
      ⟨hnot, (noCopy_mono_iff (a := b) Q hΓincl (fun z hz => hz)).mpr hnc⟩
  exact ⟨SDer.sImpR (Δ := c :: Δ) hmc hsubΛ Q,
    SDer.sImpR (Γ := c :: Γ) (Δ := Δ) haΔ hsubΔ
      (SDer.mono Q hΓincl (fun z hz => hz)),
    hU1k, hU2k, hU1sat, hU2sat,
    fun b hb => ⟨hU1nc b hb, hU2nc b hb⟩, hU1nS, hU2nS⟩

/-- **The `→R`-root route at the essential compound shape.**  The shape's own
rank bounds supply `Q`'s; the only extra datum is the off-`sub a` part of `L`'s
tail discipline. -/
theorem cutFold_of_essCompound_mem_right_of_offSub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c (SDer.sImpR hm hsub Q) R1 R2)
    (hmc : a ∈ c :: Δ)
    (hoff : ∀ b ∈ sub c, b ∉ sub a → NoCopy b (SDer.sImpR hm hsub Q)) :
    CutFold S k Γ Δ c :=
  cutFold_of_mem_right_of_offSub ha hm hsub Q h.1.1 h.1.2.1 hmc
    (essCompound_c_ne_a h) hoff

/-- **`sub c ⊆ sub a` discharges the closure**: in the `→R`-root shape with
`a ∈ c :: Δ`, the fold at rank `k` needs no tail closure when every subformula of
`c` is a subformula of `a` (in particular when `c ∈ sub a`). -/
theorem cutFold_of_mem_right_of_sub_subset {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q) (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hmc : a ∈ c :: Δ) (hne : c ≠ a)
    (hsc : ∀ b ∈ sub c, b ∈ sub a) :
    CutFold S k Γ Δ c :=
  cutFold_of_mem_right_of_offSub ha hm hsub Q hS hL hmc hne
    (fun b hb hnot => absurd (hsc b hb) hnot)

/-- **`sub c ⊆ sub a` at the essential compound shape** in the `→R`-root shape:
the fold at rank `k` with no closure hypothesis. -/
theorem cutFold_of_essCompound_mem_right_of_sub_subset {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c (SDer.sImpR hm hsub Q) R1 R2)
    (hmc : a ∈ c :: Δ) (hsc : ∀ b ∈ sub c, b ∈ sub a) :
    CutFold S k Γ Δ c :=
  cutFold_of_mem_right_of_sub_subset ha hm hsub Q h.1.1 h.1.2.1 hmc
    (essCompound_c_ne_a h) hsc

/-- **The general `→R`-root fold when `c ∈ sub a`**: if `c = a` the inner-equal
closure applies; otherwise the re-firing construction applies, with the closure
read off `sub c ⊆ sub a`. -/
theorem cutFold_of_mem_right_of_mem_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q) (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k)
    (hmc : a ∈ c :: Δ) (hc : c ∈ sub a) :
    CutFold S k Γ Δ c := by
  by_cases heq : c = a
  · exact GbMDLCutRoot.cutFold_of_inner_eq hS hL hR heq
  · exact cutFold_of_mem_right_of_offSub ha hm hsub Q hS hL hmc heq
      (fun b hb hnot => absurd (sub_subset_of_mem_sub a c hc b hb) hnot)

/-- **The `→R`-root route with `c ∈ sub a` at the essential compound row**:
unconditional at rank `k` (the inner-equal case when `c = a`, the re-firing
construction otherwise). -/
theorem cutFold_of_essCompound_mem_right_of_mem_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundRow S k Γ Δ a c (SDer.sImpR hm hsub Q) R1 R2)
    (hmc : a ∈ c :: Δ) (hc : c ∈ sub a) :
    CutFold S k Γ Δ c :=
  cutFold_of_mem_right_of_mem_sub ha hm hsub Q h.1 h.2.1 h.2.2.1 hmc hc

/-- **The `→R`-root census in one statement**: the fold at rank `k` holds if
either `sub c ⊆ sub a` or the off-`sub a` closure does. -/
theorem cutFold_of_essCompound_mem_right_of_routes {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (h : EssCompoundShape S k Γ Δ a c (SDer.sImpR hm hsub Q) R1 R2)
    (hmc : a ∈ c :: Δ)
    (hroute : (∀ b ∈ sub c, b ∈ sub a) ∨
      (∀ b ∈ sub c, b ∉ sub a → NoCopy b (SDer.sImpR hm hsub Q))) :
    CutFold S k Γ Δ c := by
  rcases hroute with hsc | hoff
  · exact cutFold_of_essCompound_mem_right_of_sub_subset ha hm hsub Q h hmc hsc
  · exact cutFold_of_essCompound_mem_right_of_offSub ha hm hsub Q h hmc hoff
/-- **One-sided `→L` route**: inner left premise rooted at `→L` at `a`, inner
right premise passive, left branch given.  The fold at rank `k`
(`GbMDLEssentialRoot.cutFold_of_leftBranch_of_notUses_right`); the construction
of the right fold premise is the erasure route, at the same rank. -/
theorem cutFold_of_essCompound_sImpL_root_of_branch_of_notUses_right
    {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q) (SDer.sImpL hm₁ hsub₁ A B) R2)
    (hrank : rank a = k + 1)
    (hbrL : LeftBranch S k Γ Δ a c x y) (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c :=
  GbMDLEssentialRoot.cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁
    A B R2 h.1 h.2.2.1 hrank hbrL hnot

/-- **The dual one-sided `→L` route**: inner right premise rooted at `→L` at
`a`, inner left premise passive, right branch given. -/
theorem cutFold_of_essCompound_sImpL_root_of_branch_of_notUses_left
    {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (h : EssCompoundRow S k Γ Δ a c
      (SDer.sImpR hm hsub Q) R1 (SDer.sImpL hm₂ hsub₂ A2 B2))
    (hrank : rank a = k + 1)
    (hbrR : RightBranch S k Γ Δ a c x y) (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  GbMDLEssentialRoot.cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂
    A2 B2 h.1 h.2.2.1 hrank hbrR hnot

/-! ## 3. The `→R`-root essential compound instance: `mr` -/

/-- The cut formula `(atom 2 → atom 3) → atom 0`. -/
abbrev mrA : Formula :=
  Formula.imp (Formula.imp (Formula.atom 2) (Formula.atom 3)) (Formula.atom 0)

/-- The cut formula's antecedent. -/
abbrev mrX : Formula := Formula.imp (Formula.atom 2) (Formula.atom 3)

/-- The cut formula's consequent. -/
abbrev mrY : Formula := Formula.atom 0

/-- The compound inner cut formula `□(atom 5)`. -/
abbrev mrC : Formula := Formula.box (Formula.atom 5)

/-- The left context `[atom 0, □⊥]`. -/
abbrev mrΓ : List Formula := [Formula.atom 0, Formula.box Formula.bot]

/-- The right context `[mrA]`. -/
abbrev mrΔ : List Formula := [mrA]

/-- The outer `→R` premise `mrX :: mrΓ ⊢ mrY :: []`; its explicit tail is
empty. -/
abbrev mrQ : SDer true (mrX :: mrΓ) (mrY :: []) :=
  SDer.ax (p := 0) (by simp [mrΓ, mrX]) (by simp)

/-- The outer left premise: `→R` at `mrA` over `mrQ`, empty tail. -/
abbrev mrL : SDer true mrΓ (mrA :: mrΔ) :=
  SDer.sImpR (x := mrX) (y := mrY) (Γ := mrΓ) (Δ := mrA :: mrΔ) (Δ₁ := [])
    (by simp [mrA, mrΔ]) (by simp) mrQ

/-- The inner left premise: `→R` at `mrA` — a root use of `a`, so essential
and not passive. -/
abbrev mrR1 : SDer true (mrA :: mrΓ) (mrC :: mrΔ) :=
  SDer.sImpR (x := mrX) (y := mrY) (Γ := mrA :: mrΓ) (Δ := mrC :: mrΔ) (Δ₁ := [])
    (by simp [mrA, mrC, mrΔ]) (by simp)
    (SDer.ax (p := 0) (by simp [mrΓ, mrX, mrA]) (by simp))

/-- The inner right premise: `→R` at `mrA` — also essential at its root, so no
passive route exists at this instance. -/
abbrev mrR2 : SDer true (mrC :: mrA :: mrΓ) mrΔ :=
  SDer.sImpR (x := mrX) (y := mrY) (Γ := mrC :: mrA :: mrΓ) (Δ := mrΔ) (Δ₁ := [])
    (by simp [mrA, mrΔ]) (by simp)
    (SDer.ax (p := 0) (by simp [mrΓ, mrX, mrA, mrC]) (by simp))

/-- The inner cut. -/
abbrev mrR : SDer true (mrA :: mrΓ) mrΔ := SDer.sCut rfl mrR1 mrR2

/-- The row's cut node. -/
abbrev mrCut : SDer true mrΓ mrΔ := SDer.sCut rfl mrL mrR

theorem mr_nc_L_of_subA : ∀ b ∈ sub mrA, NoCopy b mrL := by
  intro b hb
  simp [NoCopy, mrL, mrQ]

theorem mr_nc_R1_of_subA : ∀ b ∈ sub mrA, NoCopy b mrR1 := by
  intro b hb
  simp [NoCopy, mrR1, mrQ]

theorem mr_nc_R2_of_subA : ∀ b ∈ sub mrA, NoCopy b mrR2 := by
  intro b hb
  simp [NoCopy, mrR2, mrQ]

theorem mr_nc_R1_of_subC : ∀ b ∈ sub mrC, NoCopy b mrR1 := by
  intro b hb
  simp [NoCopy, mrR1, mrQ]

theorem mr_nc_R2_of_subC : ∀ b ∈ sub mrC, NoCopy b mrR2 := by
  intro b hb
  simp [NoCopy, mrR2, mrQ]

theorem mr_satCl_L : SatCl mrL := by
  simp [SatCl, mrL, mrQ]

theorem mr_satCl_R1 : SatCl mrR1 := by
  simp [SatCl, mrR1, mrQ]

theorem mr_satCl_R2 : SatCl mrR2 := by
  simp [SatCl, mrR2, mrQ]

theorem mr_satCl_inner : SatCl mrR :=
  (satCl_cut rfl mrR1 mrR2).mpr
    ⟨fun b hb => ⟨mr_nc_R1_of_subC b hb, mr_nc_R2_of_subC b hb⟩,
      mr_satCl_R1, mr_satCl_R2⟩

theorem mr_satClS : SatClS [] mrCut := by
  refine ⟨?_, fun z hz => by simp at hz⟩
  exact (satCl_cut rfl mrL mrR).mpr
    ⟨fun b hb => ⟨mr_nc_L_of_subA b hb,
      (noCopy_sCut_iff rfl mrR1 mrR2).mpr
        ⟨mr_nc_R1_of_subA b hb, mr_nc_R2_of_subA b hb⟩⟩,
      mr_satCl_L, by rw [mrR]; exact mr_satCl_inner⟩

theorem mr_scrk_L : scrk mrL = 0 := by
  simp [mrL, mrQ]

theorem mr_scrk_inner : scrk (SDer.sCut rfl mrR1 mrR2) = 1 := by
  simp [mrR1, mrR2, mrC, rank_box, rank_atom]

theorem mr_rank : rank mrA = 1 + 1 := by
  simp [mrA, mrX, rank_imp, rank_atom]

theorem mr_uses_R1 : Uses mrA mrR1 := Or.inl rfl

theorem mr_uses_R2 : Uses mrA mrR2 := Or.inl rfl

/-- Both inner premises are essential, so the passive route is unavailable. -/
theorem mr_not_passive : Uses mrA (SDer.sCut rfl mrR1 mrR2) := Or.inl mr_uses_R1

theorem mr_a_mem_right : mrA ∈ mrC :: mrΔ := by
  simp [mrA, mrC, mrΔ]

theorem mr_c_not_sub_a : mrC ∉ sub mrA := by
  simp [mrC, mrA, mrX, sub]

theorem mr_nonAtom : NonAtom mrC :=
  nonAtom_of_eq_box rfl

/-- The `Q`-tail closure holds trivially: `mrQ` is an initial sequent, so it has
no explicit tail. -/
theorem mr_offSub_hold : ∀ b ∈ sub mrC, b ∉ sub mrA → NoCopy b mrL := by
  intro b hb hnot
  simp [NoCopy, mrL, mrQ]

theorem mr_shape : EssCompoundShape [] 1 mrΓ mrΔ mrA mrC mrL mrR1 mrR2 :=
  ⟨⟨mr_satClS, by rw [mr_scrk_L]; omega, by rw [mr_scrk_inner]; omega,
    mr_nonAtom, Or.inl mr_uses_R1⟩, mr_c_not_sub_a⟩

/-- **The fold at the `→R`-root instance**, produced by §2b's re-firing
construction. -/
theorem mr_cutFold : CutFold [] 1 mrΓ mrΔ mrC :=
  cutFold_of_essCompound_mem_right_of_offSub
    (ha := rfl) (hm := by simp [mrA, mrX, mrY, mrΔ]) (hsub := by intro z hz; simp at hz)
    (Q := mrQ) (R1 := mrR1) (R2 := mrR2) mr_shape mr_a_mem_right mr_offSub_hold

/-- No atom of the branch contexts escapes the alphabet `sub c ∪ sub a`: the
only context atom is `atom 0 ∈ sub a`. -/
theorem mr_no_fresh_atom :
    (∀ q, Formula.atom q ∈ mrX :: mrΓ → Formula.atom q ∈ sub mrA ++ sub mrC) ∧
      (∀ q, Formula.atom q ∈ mrY :: mrΔ → Formula.atom q ∈ sub mrA ++ sub mrC) := by
  constructor
  · intro q hq
    have hq' : Formula.atom q = Formula.atom 0 := by simpa [mrX, mrΓ] using hq
    rw [hq']
    simp [sub, mrA, mrX, mrY, mrC]
  · intro q hq
    have hq' : Formula.atom q = Formula.atom 0 := by simpa [mrY, mrΔ, mrA] using hq
    rw [hq']
    simp [sub, mrA, mrX, mrY, mrC]

/-- `□(atom 5)` is outside every one of the seventeen fresh c-principal forms;
the box-atom form would require `mrY = atom 5`, but `mrY = atom 0`. -/
theorem mr_no_fresh_principal :
    (∀ x y, mrC ≠ Formula.imp x y) ∧ (∀ φ ψ, mrC ≠ Formula.ob φ ψ) ∧
      mrC ≠ Formula.box Formula.bot ∧
      (∀ p, mrC ≠ Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))) ∧
      (∀ v, mrC ≠ Formula.box (Formula.imp Formula.bot v)) ∧
      mrC = Formula.box (Formula.atom 5) ∧ mrY ≠ Formula.atom 5 := by
  refine ⟨fun x y => by simp [mrC], fun φ ψ => by simp [mrC], by simp [mrC],
    fun p => by simp [mrC], fun v => by simp [mrC], rfl, by simp [mrY]⟩

/-- **The `→R`-root essential compound instance, assembled.**  Row data at
`k = 1`, compound inner cut formula `□(atom 5)` outside `sub a`, `a` in the
inner right context, both inner premises essential at their `→R` roots, no fresh
atom, and the fold at the row's rank. -/
theorem mr_instance :
    SatClS [] mrCut ∧ scrk mrL ≤ 1 ∧ scrk (SDer.sCut rfl mrR1 mrR2) ≤ 1 ∧
      rank mrA = 1 + 1 ∧ NonAtom mrC ∧ mrC ∉ sub mrA ∧ mrA ∉ mrΓ ∧
      Uses mrA mrR1 ∧ Uses mrA mrR2 ∧
      (∀ b ∈ sub mrC, b ∉ sub mrA → NoCopy b mrL) ∧
      CutFold [] 1 mrΓ mrΔ mrC :=
  ⟨mr_satClS, by rw [mr_scrk_L]; omega, by rw [mr_scrk_inner]; omega, mr_rank,
    mr_nonAtom, mr_c_not_sub_a, by simp [mrA, mrΓ], mr_uses_R1, mr_uses_R2,
    mr_offSub_hold, mr_cutFold⟩

/-! ## 4. The `→L`-root essential compound instance with failing closure: `lr` -/

/-- The cut formula `(atom 2 → atom 3) → atom 0`. -/
abbrev lrA : Formula :=
  Formula.imp (Formula.imp (Formula.atom 2) (Formula.atom 3)) (Formula.atom 0)

/-- The cut formula's antecedent. -/
abbrev lrX : Formula := Formula.imp (Formula.atom 2) (Formula.atom 3)

/-- The cut formula's consequent. -/
abbrev lrY : Formula := Formula.atom 0

/-- The compound inner cut formula `□(atom 5)`. -/
abbrev lrC : Formula := Formula.box (Formula.atom 5)

/-- The branch principal `atom 5 → atom 5`. -/
abbrev lrP : Formula := Formula.imp (Formula.atom 5) (Formula.atom 5)

/-- The `Q`-re-firing principal `atom 0 → atom 0` (outside `sub a`). -/
abbrev lrQp : Formula := Formula.imp (Formula.atom 0) (Formula.atom 0)

/-- The left context `[atom 0, □⊥]`. -/
abbrev lrΓ : List Formula := [Formula.atom 0, Formula.box Formula.bot]

/-- The right context `[atom 5, P, atom 0 → atom 0]`. -/
abbrev lrΔ : List Formula := [Formula.atom 5, lrP, lrQp]

/-- The outer `→R` node's explicit tail `[atom 5, Qp]`. -/
abbrev lrΛ : List Formula := [Formula.atom 5, lrQp]

/-- The outer `→R` premise, with `atom 5 ∈ sub c \ sub a` in its explicit
`→R` tail: the witness of the closure failure. -/
abbrev lrQ : SDer true (lrX :: lrΓ) (lrY :: lrΛ) :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 0)
    (Γ := lrX :: lrΓ) (Δ := lrY :: lrΛ) (Δ₁ := [Formula.atom 5])
    (by simp [lrY, lrΛ, lrQp])
    (by simp [lrY, lrΛ])
    (SDer.ax (p := 0) (by simp [lrΓ, lrX]) (by simp))

/-- The outer left premise: `→R` at `lrA` over `lrQ` with tail `lrΛ`. -/
abbrev lrL : SDer true lrΓ (lrA :: lrΔ) :=
  SDer.sImpR (x := lrX) (y := lrY) (Γ := lrΓ) (Δ := lrA :: lrΔ) (Δ₁ := lrΛ)
    (by simp [lrA, lrΔ]) (by simp [lrA, lrΔ, lrΛ, lrP, lrQp]) lrQ

/-- The `→L` premise's first premise: `→R` at the branch principal `lrP`. -/
abbrev lrA1 : SDer true [Formula.box Formula.bot] (lrX :: lrC :: lrΔ) :=
  SDer.sImpR (x := Formula.atom 5) (y := Formula.atom 5)
    (Γ := [Formula.box Formula.bot]) (Δ := lrX :: lrC :: lrΔ) (Δ₁ := [])
    (by simp [lrP, lrΔ]) (by simp)
    (SDer.ax (p := 5) (by simp) (by simp))

/-- The `→L` premise's second premise: rule `4` at `lrC` over `T` at `□⊥`. -/
abbrev lrB1 : SDer true (lrY :: [Formula.box Formula.bot]) (lrC :: lrΔ) :=
  SDer.sFour (b := Formula.atom 5) (Γ := lrY :: [Formula.box Formula.bot])
    (Δ := lrC :: lrΔ) (Γ₁ := [Formula.box Formula.bot])
    (by simp [lrC, lrΔ])
    (by
      intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      rw [mem_boxes]
      exact ⟨by simp [lrY], rfl⟩)
      (SDer.sT (b := Formula.bot) (Γ := [Formula.box Formula.bot])
      (Δ := [Formula.atom 5]) (Γ₁ := []) (by simp) (by simp)
      (SDer.botL (by simp)))

/-- The inner left premise: `→L` at `lrA` — essential at its root. -/
abbrev lrR1 : SDer true (lrA :: lrΓ) (lrC :: lrΔ) :=
  SDer.sImpL (x := lrX) (y := lrY) (Γ := lrA :: lrΓ) (Δ := lrC :: lrΔ)
    (Γ₁ := [Formula.box Formula.bot])
    (by simp [lrA]) (by simp [lrA, lrΓ]) lrA1 lrB1

/-- The inner right premise: passive in `lrA`, `→R` at `lrP`. -/
abbrev lrR2 : SDer true (lrC :: lrA :: lrΓ) lrΔ :=
  SDer.sImpR (x := Formula.atom 5) (y := Formula.atom 5)
    (Γ := lrC :: lrA :: lrΓ) (Δ := lrΔ) (Δ₁ := [])
    (by simp [lrP, lrΔ]) (by simp)
    (SDer.ax (p := 5) (by simp) (by simp))

/-- The inner cut. -/
abbrev lrR : SDer true (lrA :: lrΓ) lrΔ := SDer.sCut rfl lrR1 lrR2

/-- The row's cut node. -/
abbrev lrCut : SDer true lrΓ lrΔ := SDer.sCut rfl lrL lrR

theorem lr_sub_a (b : Formula) (hb : b ∈ sub lrA) :
    b = lrA ∨ b = lrX ∨ b = Formula.atom 2 ∨ b = Formula.atom 3 ∨
      b = Formula.atom 0 := by
  simpa [lrA, lrX, sub] using hb

theorem lr_sub_c (b : Formula) (hb : b ∈ sub lrC) :
    b = lrC ∨ b = Formula.atom 5 := by
  simpa [lrC, sub] using hb

theorem lr_nc_L_of_subA : ∀ b ∈ sub lrA, NoCopy b lrL := by
  intro b hb
  rcases lr_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, lrL, lrQ, lrΛ, lrQp, lrP, lrX, lrY, lrA, lrC]

theorem lr_nc_R1_of_subA : ∀ b ∈ sub lrA, NoCopy b lrR1 := by
  intro b hb
  rcases lr_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, lrR1, lrA1, lrB1, lrP, lrQp, lrX, lrY, lrA, lrC]

theorem lr_nc_R2_of_subA : ∀ b ∈ sub lrA, NoCopy b lrR2 := by
  intro b hb
  simp [NoCopy, lrR2]

theorem lr_nc_R1_of_subC : ∀ b ∈ sub lrC, NoCopy b lrR1 := by
  intro b hb
  rcases lr_sub_c b hb with rfl | rfl <;>
    simp [NoCopy, lrR1, lrA1, lrB1, lrP, lrQp, lrX, lrY, lrA, lrC]

theorem lr_nc_R2_of_subC : ∀ b ∈ sub lrC, NoCopy b lrR2 := by
  intro b hb
  simp [NoCopy, lrR2]

theorem lr_satCl_L : SatCl lrL := by
  simp [SatCl, lrL, lrQ]

theorem lr_satCl_R1 : SatCl lrR1 := by
  simp [SatCl, lrR1, lrA1, lrB1]

theorem lr_satCl_R2 : SatCl lrR2 := by
  simp [SatCl, lrR2]

theorem lr_satCl_inner : SatCl lrR :=
  (satCl_cut rfl lrR1 lrR2).mpr
    ⟨fun b hb => ⟨lr_nc_R1_of_subC b hb, lr_nc_R2_of_subC b hb⟩,
      lr_satCl_R1, lr_satCl_R2⟩

theorem lr_satClS : SatClS [] lrCut := by
  refine ⟨?_, fun z hz => by simp at hz⟩
  exact (satCl_cut rfl lrL lrR).mpr
    ⟨fun b hb => ⟨lr_nc_L_of_subA b hb,
      (noCopy_sCut_iff rfl lrR1 lrR2).mpr
        ⟨lr_nc_R1_of_subA b hb, lr_nc_R2_of_subA b hb⟩⟩,
      lr_satCl_L, by rw [lrR]; exact lr_satCl_inner⟩

theorem lr_scrk_L : scrk lrL = 0 := by
  simp [lrL, lrQ]

theorem lr_scrk_inner : scrk (SDer.sCut rfl lrR1 lrR2) = 1 := by
  simp [lrR1, lrR2, lrA1, lrB1, lrC, rank_box, rank_atom]

theorem lr_rank : rank lrA = 1 + 1 := by
  simp [lrA, lrX, rank_imp, rank_atom]

theorem lr_uses_R1 : Uses lrA lrR1 := Or.inl rfl

theorem lr_notUses_R2 : ¬ Uses lrA lrR2 := by
  simp [Uses, lrR2, lrP, lrA, lrX, lrY, lrC]

theorem lr_a_not_mem_left : lrA ∉ lrΓ := by
  simp [lrA, lrX, lrΓ]

theorem lr_c_not_sub_a : lrC ∉ sub lrA := by
  simp [lrC, lrA, lrX, sub]

theorem lr_nonAtom : NonAtom lrC :=
  nonAtom_of_eq_box rfl

/-- **The off-`sub a` closure of `Q` fails**: `atom 5 ∈ sub c \ sub a` occurs in
`lrQ`'s explicit `→R` tail. -/
theorem lr_offSub_fails : ¬ (∀ b ∈ sub lrC, b ∉ sub lrA → NoCopy b lrQ) := by
  intro h
  have h5c : Formula.atom 5 ∈ sub lrC := by simp [lrC, sub]
  have h5a : Formula.atom 5 ∉ sub lrA := by simp [lrA, lrX, sub]
  have hnc := h (Formula.atom 5) h5c h5a
  simp [NoCopy, lrQ, lrY, lrΛ, lrQp] at hnc

theorem lr_shape : EssCompoundShape [] 1 lrΓ lrΔ lrA lrC lrL lrR1 lrR2 :=
  ⟨⟨lr_satClS, by rw [lr_scrk_L]; omega, by rw [lr_scrk_inner]; omega,
    lr_nonAtom, Or.inl lr_uses_R1⟩, lr_c_not_sub_a⟩

/-- The left branch closed form: `→R` at `lrP` over the initial sequent on
`atom 5`; the canonical tails are never consulted for the leaf. -/
theorem lr_branchClosed_left :
    BranchClosed (branchForbidden [] lrA lrC) 1 (lrX :: lrΓ) (lrY :: lrC :: lrΔ) := by
  refine BranchClosed.impR (x := Formula.atom 5) (y := Formula.atom 5) ?_ ?_
  · simp [lrP, lrY, lrC, lrΔ]
  · exact BranchClosed.ax List.mem_cons_self List.mem_cons_self

/-- The right branch closed form. -/
theorem lr_branchClosed_right :
    BranchClosed (branchForbidden [] lrA lrC) 1 (lrX :: lrC :: lrΓ) (lrY :: lrΔ) := by
  refine BranchClosed.impR (x := Formula.atom 5) (y := Formula.atom 5) ?_ ?_
  · simp [lrP, lrY, lrΔ]
  · exact BranchClosed.ax List.mem_cons_self List.mem_cons_self

/-- **The left branch**, from the closed form. -/
theorem lr_branchLeft : LeftBranch [] 1 lrΓ lrΔ lrA lrC lrX lrY :=
  leftBranch_of_branchClosed lr_branchClosed_left

/-- **The right branch**, from the closed form. -/
theorem lr_branchRight : RightBranch [] 1 lrΓ lrΔ lrA lrC lrX lrY :=
  rightBranch_of_branchClosed lr_branchClosed_right

/-- **The fold at the `→L`-root instance**, from the one-sided branch route: the
left branch is the transplant construction, the right premise is passive, and no
closure of `Q` is consumed. -/
theorem lr_cutFold_via_branchClosed : CutFold [] 1 lrΓ lrΔ lrC :=
  cutFold_of_essCompound_sImpL_root_of_branch_of_notUses_right
    (ha := rfl) (hm := by simp [lrA, lrX, lrY, lrΔ])
    (hsub := by simp [lrA, lrX, lrY, lrΔ, lrΛ, lrP, lrQp])
    (Q := lrQ) (hm₁ := by simp [lrA, lrΓ]) (hsub₁ := by simp [lrA, lrΓ])
    (A := lrA1) (B := lrB1) (R2 := lrR2) lr_shape.1 lr_rank lr_branchLeft
    lr_notUses_R2

/-- Every atom of the branch contexts lies in `sub c ∪ sub a`: the context atoms
are `atom 0 ∈ sub a` and `atom 5 ∈ sub c`, so no fresh atom is available for the
branch tails. -/
theorem lr_no_fresh_atom :
    (∀ q, Formula.atom q ∈ lrX :: lrΓ → Formula.atom q ∈ sub lrA ++ sub lrC) ∧
      (∀ q, Formula.atom q ∈ lrY :: lrΔ → Formula.atom q ∈ sub lrA ++ sub lrC) := by
  constructor
  · intro q hq
    have hq' : Formula.atom q = Formula.atom 0 := by simpa [lrX, lrΓ] using hq
    rw [hq']
    simp [sub, lrA, lrX, lrY, lrC]
  · intro q hq
    have hq' : Formula.atom q = Formula.atom 0 ∨ Formula.atom q = Formula.atom 5 := by
      simpa [lrY, lrΔ, lrP, lrQp] using hq
    rcases hq' with h | h
    · rw [h]; simp [sub, lrA, lrX, lrY, lrC]
    · rw [h]; simp [sub, lrA, lrX, lrY, lrC]

/-- `□(atom 5)` is outside the seventeen fresh c-principal forms; the box-atom
form would require `lrY = atom 5`, but `lrY = atom 0`. -/
theorem lr_no_fresh_principal :
    (∀ x y, lrC ≠ Formula.imp x y) ∧ (∀ φ ψ, lrC ≠ Formula.ob φ ψ) ∧
      lrC ≠ Formula.box Formula.bot ∧
      (∀ p, lrC ≠ Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))) ∧
      (∀ v, lrC ≠ Formula.box (Formula.imp Formula.bot v)) ∧
      lrC = Formula.box (Formula.atom 5) ∧ lrY ≠ Formula.atom 5 := by
  refine ⟨fun x y => by simp [lrC], fun φ ψ => by simp [lrC], by simp [lrC],
    fun p => by simp [lrC], fun v => by simp [lrC], rfl, by simp [lrY]⟩

/-- **The `→L`-root essential compound instance with failing closure,
assembled.**  Row data at `k = 1`; `→L` at `a` (essential root use); compound
`c = □(atom 5)` outside `sub a`; `a ∉ Γ`; the off-`sub a` closure fails; no fresh
atom; and the fold at the row's rank via the branch transplant criterion. -/
theorem lr_instance :
    SatClS [] lrCut ∧ scrk lrL ≤ 1 ∧ scrk (SDer.sCut rfl lrR1 lrR2) ≤ 1 ∧
      rank lrA = 1 + 1 ∧ NonAtom lrC ∧ lrC ∉ sub lrA ∧ lrA ∉ lrΓ ∧
      Uses lrA lrR1 ∧ ¬ Uses lrA lrR2 ∧
      ¬ (∀ b ∈ sub lrC, b ∉ sub lrA → NoCopy b lrQ) ∧
      LeftBranch [] 1 lrΓ lrΔ lrA lrC lrX lrY ∧
      RightBranch [] 1 lrΓ lrΔ lrA lrC lrX lrY ∧
      CutFold [] 1 lrΓ lrΔ lrC :=
  ⟨lr_satClS, by rw [lr_scrk_L]; omega, by rw [lr_scrk_inner]; omega, lr_rank,
    lr_nonAtom, lr_c_not_sub_a, lr_a_not_mem_left, lr_uses_R1, lr_notUses_R2,
    lr_offSub_fails, lr_branchLeft, lr_branchRight, lr_cutFold_via_branchClosed⟩

/-! ## 5. The status of the essential compound shape -/

/-- **The essential compound shape with no fresh principal is inhabited** in both
root shapes, with the fold true: the `→R`-root shape at `mr` (both premises
essential at `→R` at `a`) and the `→L`-root shape at `lr` (essential `→L` at
`a`, passive right premise, failing off-`sub a` closure).  Hence no
uninhabitability holds for the shape; it cannot be excluded from the compound
stripe. -/
theorem essCompound_inhabited :
    (NonAtom mrC ∧ mrC ∉ sub mrA ∧ mrA ∉ mrΓ ∧ Uses mrA mrR1 ∧
      Uses mrA mrR2 ∧ CutFold [] 1 mrΓ mrΔ mrC) ∧
    (NonAtom lrC ∧ lrC ∉ sub lrA ∧ lrA ∉ lrΓ ∧ Uses lrA lrR1 ∧
      ¬ Uses lrA lrR2 ∧ CutFold [] 1 lrΓ lrΔ lrC) :=
  ⟨⟨mr_nonAtom, mr_c_not_sub_a, by simp [mrA, mrΓ], mr_uses_R1, mr_uses_R2,
      mr_cutFold⟩,
    ⟨lr_nonAtom, lr_c_not_sub_a, lr_a_not_mem_left, lr_uses_R1, lr_notUses_R2,
      lr_cutFold_via_branchClosed⟩⟩

/-- **The status of the essential compound shape with no fresh principal.**
Both root shapes are inhabited with the fold true:

* the `→R`-root shape (`mr`): both inner premises are essential at their `→R`
  roots (the passive route is unavailable, `mr_not_passive`), the off-`sub a`
  closure holds, and §2b's re-firing construction gives the fold;
* the `→L`-root shape with the off-`sub a` closure **failing** (`lr`): the left
  premise is essential at its `→L` root, the right premise is passive, the two
  branches hold, and the branch route gives the fold.

Neither instance has a fresh atom available for the branch tails.  So the
essential compound shape is inhabited and fold-positive in both roots; the
closure route is sufficient but not necessary, and the shape cannot be excluded
from the compound stripe.  The residual is the `→L`-root shape with no branch
pair and the deep essential uses. -/
theorem essentialCompound_status :
    CutFold [] 1 mrΓ mrΔ mrC ∧ Uses mrA mrR1 ∧ Uses mrA mrR2 ∧
      (∀ b ∈ sub mrC, b ∉ sub mrA → NoCopy b mrL) ∧
      CutFold [] 1 lrΓ lrΔ lrC ∧ Uses lrA lrR1 ∧ ¬ Uses lrA lrR2 ∧
      ¬ (∀ b ∈ sub lrC, b ∉ sub lrA → NoCopy b lrQ) ∧
      LeftBranch [] 1 lrΓ lrΔ lrA lrC lrX lrY ∧
      RightBranch [] 1 lrΓ lrΔ lrA lrC lrX lrY ∧
      (∀ q, Formula.atom q ∈ mrX :: mrΓ →
        Formula.atom q ∈ sub mrA ++ sub mrC) ∧
      (∀ q, Formula.atom q ∈ lrY :: lrΔ →
        Formula.atom q ∈ sub lrA ++ sub lrC) :=
  ⟨mr_cutFold, mr_uses_R1, mr_uses_R2, mr_offSub_hold,
    lr_cutFold_via_branchClosed, lr_uses_R1, lr_notUses_R2, lr_offSub_fails,
    lr_branchLeft, lr_branchRight, mr_no_fresh_atom.1, lr_no_fresh_atom.2⟩

end Scripture.Vedic.GbMDLEssCompound
