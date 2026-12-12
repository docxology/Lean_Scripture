import Scripture.Vedic.GbMDLEssLeftRoot

/-!
# Layer 3 — GbMDL: the left-root residual's branch obligations are the fold

`GbMDLEssLeftRoot` left the essential `→L`-root compound shape with the two
branch obligations pinned to the `sub a`-closed fold premises
(`leftBranch_iff_strongPremise`), the fold known from the branch pair and from
the `Q`-tail closure, the `→L`/`→L` cell inhabited (`rl`) with the `Q`-closure
failing and both branches initial, and the residual described as "no `Q`-closure,
no fresh branch principal, no erased `x`/`y`, no counterexample, no uniform
construction".  This module settles what the branch obligations *are* and
answers the decisive question — do they hold for every inhabited row, or only
at `rl`? — as far as the kernel goes.

The answer is: **the branch obligations are not a `Q`-transport at all.**  They
are exactly the pair of `sub a`-closed fold premises, an object that never
mentions `Q`; and the `sub a` group they carry on top of `CutFold` is
*dictated by the row's own premises*, which supply it directly along the
erasure and weakening routes.  So the branches hold `Q`-free — not only at
`rl` — in every position where the row's premises are erased or weakened, and
the residual is exactly the fold's remaining position.

## What is proved

### §1. The tail-provenance theorem

`CutsIn U D` — every cut formula of `D` is a member of `U` (so `CutsIn [] D` is
cut-freeness).

* `noCopy_of_cutsIn_of_closed` — **the structural theorem**: if `U` is closed
  under immediate subformulas, the conclusion contexts are `Over U`, every cut
  formula of `D` lies in `U`, and `b ∉ U`, then `NoCopy b D`.  Explicit tails
  see only subformulas of the conclusion contexts or of the cut formulas —
  nothing else can ever enter one.
* `noCopy_of_cutsIn_univ` — the instantiation at the conclusion universe
  `univ Γ Δ`: `b ∉ univ Γ Δ` and `CutsIn (univ Γ Δ) D` give `NoCopy b D`.
* `cutsIn_mono` — the predicate is monotone in the alphabet, so cut-free
  witnesses (`CutsIn []`) satisfy every instance.

### §2. The branch pair from the fold, with the `sub a` group for free

* `leftBranch_of_foldPremise` / `rightBranch_of_foldPremise` — a fold premise at
  rank `≤ k` with the `sub c`/`S` closures is a **branch** as soon as its cut
  formulas stay inside the conclusion universe and `sub a` lies outside it.
  No `Q`-datum is consumed.
* `branchPair_of_foldPremises` — both branches from both premises.
* `branchPair_iff_foldPremises` — **the exact content, one statement**: the
  branch pair is *exactly* the pair of fold premises, each carrying the `sub a`
  group.  So the branch question equals the fold question plus a group that
  §1 makes automatic away from the contexts.

### §3. The direct merge of the inner premises is structurally unavailable

* `essLeftRoot_x_not_mem_Γ₁`, `essLeftRoot_c_not_mem_Γ₁`,
  `essLeftRoot_x_not_mem_Γ₂` — the row's closures at `R1`/`R2` put `x` (resp.
  `c`) outside the `→L` tails.
* `merge_targets_left` / `merge_targets_right` — **the shared-formula census**:
  a formula lying both in `A`'s succedent and in `B`'s left context is `y`
  itself or a member of `Δ ∩ Γ₁` (dually `Δ ∩ Γ₂`).  `SDer.merge` cuts on the
  heads, so the direct `A`–`B` merge (and its `congr` variants) needs such a
  formula.
* `no_shared_left` / `no_shared_right` — when `y` is not itself in `A`'s
  succedent (`y ≠ x`, `y ≠ c`, `y ∉ Δ`) and `Δ ∩ Γ₁ = ∅` (resp. `Δ ∩ Γ₂ = ∅`),
  there is **no** shared formula: the direct merge is not closure-blocked but
  structurally impossible.  The route for `x` out of `A`'s succedent that
  remains is a cut against a left context containing `x` — `Q`'s `x :: Γ`.

### §4. The `Q`-free constructions: the erasure and weakening routes are branches

`GbMDLEssLeftRoot` extracted only the *fold premise* from each erasure route,
dropping the `sub a` group.  The witnesses it builds carry that group too — the
premises' own closures at `sub a` supply it — so each route gives a **branch
pair**, with no `Q`-closure anywhere:

* `leftBranch_of_passive_y`, `rightBranch_of_passive_y`, `branchPair_of_passive_y`
  (`¬ Uses y B`, `¬ Uses y B2`);
* `leftBranch_of_passive_x`, `rightBranch_of_passive_x`, `branchPair_of_passive_x`
  (`¬ Uses x A`, `¬ Uses x A2`);
* `leftBranch_of_mem_y`, `rightBranch_of_mem_y`, `branchPair_of_mem_y`
  (`y ∈ Γ`, no passivity).

### §5. The residual instance, `Q`-free

* `rl_branchPair_of_passive_y` — at `rl` both branches by the uniform erasure
  route (the hand-built initial sequents are not needed).
* `rl_branchPair_of_passive_x` — the dual route at the same instance.
* `rl_subA_mem_univ_iff` — at `rl` exactly one formula of `sub a` (`atom 0`,
  the consequent `y`) lies in the conclusion universe, so the §2 route alone
  does *not* close `rl`; the on-context part there is supplied by §3.  The two
  routes are therefore complementary, and both are non-vacuous.
* `rl_q_failing_obligation` — the exact failing obligation of every `Q`-route
  at `rl`, named: `atom 5 ∈ sub c \ sub a` and `¬ NoCopy (atom 5) rlQ`.
* `rl_branches_qFree` — `rl` packaged: the `Q`-closure fails, both branches
  hold `Q`-free, and the fold follows at the row's rank from the branch pair.

### §6. The status

`essLeftRoot_branch_status` — the packaged statement: the branch pair is
exactly the `sub a`-closed fold premises, and it holds `Q`-free in all four
positions the row determines (both `y`-erasures, both `x`-erasures, `y ∈ Γ`,
and the `Q`-closure).

## What remains, exactly

1. **The residual is the fold's remaining position, not a branch obstruction.**
   By `branchPair_iff_foldPremises` the branch pair is the pair of fold
   premises with the `sub a` group; the group is automatic off the contexts
   (`noCopy_of_cutsIn_univ`) and the three erasure/weakening routes of §3
   deliver it on the contexts.  What is *not* known is a construction of the
   fold premises themselves in the position where `Q`'s `sub c` tails are live,
   no component of `A`, `B`, `A2`, `B2` is passive, `y ∉ Γ` and no
   context-fresh leaf exists; there the fold (`CutFold`) is open, and with it
   the branch pair — but the obstruction is the fold, not `Q`.
2. **No inhabited row with a failing branch is known**, and none is refuted:
   `rl` has both branches (`rl_branchPair_of_passive_y`,
   `rl_branchPair_of_passive_x`) and its `Q`-closure fails; §1 shows the
   `sub a` group can only be violated through a cut formula or through `sub a`
   meeting the contexts, and no row is constructed where either happens.
3. **The `Q`-route is redundant for the branch.**  `LeftBranch` never mentions
   `Q`, and §4 produces both branches without it wherever the row's premises
   permit; the `Q`-closure is one sufficient route
   (`GbMDLEssLeftRoot.leftBranch_of_qClosure`) and stays unentailed by the row
   (`rl_qClosure_fails`), which is now seen to be irrelevant to the branch
   obligations except as a route that happens to be blocked.

**Frontier sentence.**  In the essential `→L`-root compound shape the two branch
obligations are exactly the pair of `sub a`-closed fold premises
(`branchPair_iff_foldPremises`) — a `Q`-free datum — and they follow from the
row's own premises without any `Q`-tail closure whenever the erased component is
passive or the consequent lies in the shared context
(`branchPair_of_passive_y`, `branchPair_of_passive_x`, `branchPair_of_mem_y`),
while the `sub a` group is automatic for every witness whose cut formulas stay
inside the conclusion universe
(`leftBranch_of_foldPremise`, `rightBranch_of_foldPremise`); hence the residual
is the position where the fold premises themselves are unconstructed (no
`Q`-closure, no passive component, no `y ∈ Γ`, no context-fresh leaf), the
`→L`/`→L` cell is inhabited by `rl` with both branches `Q`-free
(`rl_branchPair_of_passive_y`) and its `Q`-closure failing, and no inhabited row
with a failing branch is known or refuted.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]` (here
`[propext, Quot.sound]` only).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLBranchObl

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLEssentialRoot
open Scripture.Vedic.GbMDLBranchBuild
open Scripture.Vedic.GbMDLGenShape
open Scripture.Vedic.GbMDLBranchGeneral
open Scripture.Vedic.GbMDLEssCompound
open Scripture.Vedic.GbMDLEssLeftRoot
open Scripture.Vedic.GbMDLResidualRoot

/-! ## 1. The tail-provenance theorem -/

/-- The cut formulas of a derivation all lie in `U`.  Every rule constructor is
transparent; at a cut node the cut formula itself must be a member.  With
`U = []` this is exactly cut-freeness. -/
def CutsIn (U : List Formula) : {c : Bool} → {Γ Δ : List Formula} → SDer c Γ Δ → Prop
  | _, _, _, .ax _ _ => True
  | _, _, _, .botL _ => True
  | _, _, _, .sImpL _ _ s1 s2 => CutsIn U s1 ∧ CutsIn U s2
  | _, _, _, .sImpR _ _ s => CutsIn U s
  | _, _, _, .sFour _ _ s => CutsIn U s
  | _, _, _, .sT _ _ s => CutsIn U s
  | _, _, _, .sMon _ _ _ s1 s2 s3 => CutsIn U s1 ∧ CutsIn U s2 ∧ CutsIn U s3
  | _, _, _, .sD1 _ _ s => CutsIn U s
  | _, _, _, .sD2 _ _ _ s1 s2 s3 => CutsIn U s1 ∧ CutsIn U s2 ∧ CutsIn U s3
  | _, _, _, @SDer.sCut _ _ _ a _ s1 s2 => a ∈ U ∧ CutsIn U s1 ∧ CutsIn U s2

/-- The cut-formula alphabet is monotone. -/
theorem cutsIn_mono {U U' : List Formula} (h : ∀ z ∈ U, z ∈ U') :
    ∀ {c : Bool} {Γ Δ : List Formula} (D : SDer c Γ Δ), CutsIn U D → CutsIn U' D := by
  intro c Γ Δ D
  induction D with
  | ax _ _ => intro _; simp only [CutsIn]
  | botL _ => intro _; simp only [CutsIn]
  | sImpL _ _ s1 s2 ih1 ih2 =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ⟨ih1 h1.1, ih2 h1.2⟩
  | sImpR _ _ s ih =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ih h1
  | sFour _ _ s ih =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ih h1
  | sT _ _ s ih =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ih h1
  | sMon _ _ _ s1 s2 s3 ih1 ih2 ih3 =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ⟨ih1 h1.1, ih2 h1.2.1, ih3 h1.2.2⟩
  | sD1 _ _ s ih =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ih h1
  | sD2 _ _ _ s1 s2 s3 ih1 ih2 ih3 =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ⟨ih1 h1.1, ih2 h1.2.1, ih3 h1.2.2⟩
  | sCut _ s1 s2 ih1 ih2 =>
      intro h1
      simp only [CutsIn] at h1 ⊢
      exact ⟨h _ h1.1, ih1 h1.2.1, ih2 h1.2.2⟩

/-- **The tail-provenance theorem.**  If `U` is closed under immediate
subformulas, both conclusion contexts are `Over U`, every cut formula of `D`
lies in `U`, and `b ∉ U`, then no explicit tail of `D` contains `b`.  A formula
can enter a tail only as a subformula of the conclusion contexts or of a cut
formula; the rule principals are always subformulas of the contexts they are
read from (`closed_imp`, `closed_box`, `closed_ob`). -/
theorem noCopy_of_cutsIn_of_closed {U : List Formula} {b : Formula}
    (hU : Closed U) (hb : b ∉ U) :
    ∀ {c : Bool} {Γ Δ : List Formula} (D : SDer c Γ Δ),
      Over U Γ → Over U Δ → CutsIn U D → NoCopy b D := by
  intro c Γ Δ D
  induction D with
  | ax _ _ => intro _ _ _; simp only [CutsIn, NoCopy]
  | botL _ => intro _ _ _; simp only [CutsIn, NoCopy]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      obtain ⟨hx, hy⟩ := closed_imp hU (hΓ _ hm)
      simp only [NoCopy]
      refine ⟨?_, ih1 (fun z hz => hΓ z (hsub z hz)) (over_cons hx hΔ) hcuts.1,
        ih2 (over_cons hy (fun z hz => hΓ z (hsub z hz))) hΔ hcuts.2⟩
      intro hmem
      exact hb (hΓ b (hsub b hmem))
  | sImpR hm hsub s ih =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      obtain ⟨hx, hy⟩ := closed_imp hU (hΔ _ hm)
      simp only [NoCopy]
      refine ⟨?_, ih (over_cons hx hΓ)
        (over_cons hy (fun z hz => hΔ z (hsub z hz))) hcuts⟩
      intro hmem
      exact hb (hΔ b (hsub b hmem))
  | sFour hm hsub s ih =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      simp only [NoCopy]
      refine ⟨?_, ih (fun z hz => over_boxes hΓ z (hsub z hz))
        (over_single (closed_box hU (hΔ _ hm))) hcuts⟩
      intro hmem
      exact hb (hΓ b (mem_boxes.mp (hsub b hmem)).1)
  | sT hm hsub s ih =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      simp only [NoCopy]
      refine ⟨?_, ih (over_cons (closed_box hU (hΓ _ hm))
        (fun z hz => hΓ z (hsub z hz))) hΔ hcuts⟩
      intro hmem
      exact hb (hΓ b (hsub b hmem))
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      obtain ⟨hφ, hψ⟩ := closed_ob hU (hΓ _ h1)
      obtain ⟨hθ, hχ⟩ := closed_ob hU (hΔ _ h2)
      simp only [NoCopy]
      refine ⟨?_, ih1 (over_cons hφ (fun z hz => over_boxes hΓ z (hsub z hz)))
          (over_single hθ) hcuts.1,
        ih2 (over_cons hψ (fun z hz => over_boxes hΓ z (hsub z hz)))
          (over_single hχ) hcuts.2.1,
        ih3 (over_cons hχ (fun z hz => over_boxes hΓ z (hsub z hz)))
          (over_single hψ) hcuts.2.2⟩
      intro hmem
      exact hb (hΓ b (mem_boxes.mp (hsub b hmem)).1)
  | sD1 h1 hsub s ih =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      simp only [NoCopy]
      refine ⟨?_, ih (over_cons (closed_ob hU (hΓ _ h1)).1
        (fun z hz => over_boxes hΓ z (hsub z hz))) over_nil hcuts⟩
      intro hmem
      exact hb (hΓ b (mem_boxes.mp (hsub b hmem)).1)
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      obtain ⟨hφ, hψ⟩ := closed_ob hU (hΓ _ h1)
      obtain ⟨hθ, hχ⟩ := closed_ob hU (hΓ _ h2)
      simp only [NoCopy]
      refine ⟨?_, ih1 (over_cons hφ (over_cons hθ
          (fun z hz => over_boxes hΓ z (hsub z hz)))) over_nil hcuts.1,
        ih2 (over_cons hψ (fun z hz => over_boxes hΓ z (hsub z hz)))
          (over_single hχ) hcuts.2.1,
        ih3 (over_cons hχ (fun z hz => over_boxes hΓ z (hsub z hz)))
          (over_single hψ) hcuts.2.2⟩
      intro hmem
      exact hb (hΓ b (mem_boxes.mp (hsub b hmem)).1)
  | sCut hc s1 s2 ih1 ih2 =>
      intro hΓ hΔ hcuts
      simp only [CutsIn] at hcuts
      simp only [NoCopy]
      exact ⟨ih1 hΓ (over_cons hcuts.1 hΔ) hcuts.2.1,
        ih2 (over_cons hcuts.1 hΓ) hΔ hcuts.2.2⟩

/-- **The tail-provenance theorem at the conclusion universe.**  A formula
outside `univ Γ Δ = (Γ ++ Δ).flatMap sub` never enters an explicit tail of a
derivation of `Γ ⊢ Δ` whose cut formulas stay inside that universe. -/
theorem noCopy_of_cutsIn_univ {b : Formula} :
    ∀ {c : Bool} {Γ Δ : List Formula} (D : SDer c Γ Δ),
      CutsIn (univ Γ Δ) D → b ∉ univ Γ Δ → NoCopy b D :=
  fun D hcuts hb =>
    noCopy_of_cutsIn_of_closed closed_univ hb D over_univ_l over_univ_r hcuts

/-! ## 2. The branch pair from the fold, with the `sub a` group for free -/

section Row

variable {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
  {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
  {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
  {Q : SDer true (x :: Γ) (y :: Δ₁)}
  {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
  {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
  {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
  {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
  {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
  {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}

/-- **The left branch from a fold premise.**  A derivation `Γ ⊢ c :: Δ` at cut
rank `≤ k`, saturated, avoiding `sub c` and `S`, whose cut formulas stay inside
the conclusion universe `univ Γ (c :: Δ)`, is a **left branch** as soon as every
subformula of `a` lies outside that universe: the `sub a` group of the branch
is then automatic (`noCopy_of_cutsIn_univ`).  No `Q`-datum is consumed. -/
theorem leftBranch_of_foldPremise
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (U1 : SDer true Γ (c :: Δ)) (hk : scrk U1 ≤ k) (hsat : SatCl U1)
    (hcl : ∀ b ∈ sub c, NoCopy b U1) (hS : NoCopyAll S U1)
    (hcuts : CutsIn (univ Γ (c :: Δ)) U1)
    (hoff : ∀ b ∈ sub (Formula.imp x y), b ∉ univ Γ (c :: Δ)) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y :=
  (leftBranch_iff_strongPremise h).mpr
    ⟨U1, hk, hsat, hcl, fun b hb => noCopy_of_cutsIn_univ U1 hcuts (hoff b hb), hS⟩

/-- **The right branch from a fold premise**, dually. -/
theorem rightBranch_of_foldPremise
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (U2 : SDer true (c :: Γ) Δ) (hk : scrk U2 ≤ k) (hsat : SatCl U2)
    (hcl : ∀ b ∈ sub c, NoCopy b U2) (hS : NoCopyAll S U2)
    (hcuts : CutsIn (univ (c :: Γ) Δ) U2)
    (hoff : ∀ b ∈ sub (Formula.imp x y), b ∉ univ (c :: Γ) Δ) :
    RightBranch S k Γ Δ (Formula.imp x y) c x y :=
  (rightBranch_iff_strongPremise h).mpr
    ⟨U2, hk, hsat, hcl, fun b hb => noCopy_of_cutsIn_univ U2 hcuts (hoff b hb), hS⟩

/-- **Both branches from the two fold premises** at the off-context position. -/
theorem branchPair_of_foldPremises
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (U1 : SDer true Γ (c :: Δ)) (hk1 : scrk U1 ≤ k) (hsat1 : SatCl U1)
    (hcl1 : ∀ b ∈ sub c, NoCopy b U1) (hS1 : NoCopyAll S U1)
    (hcuts1 : CutsIn (univ Γ (c :: Δ)) U1)
    (hoff1 : ∀ b ∈ sub (Formula.imp x y), b ∉ univ Γ (c :: Δ))
    (U2 : SDer true (c :: Γ) Δ) (hk2 : scrk U2 ≤ k) (hsat2 : SatCl U2)
    (hcl2 : ∀ b ∈ sub c, NoCopy b U2) (hS2 : NoCopyAll S U2)
    (hcuts2 : CutsIn (univ (c :: Γ) Δ) U2)
    (hoff2 : ∀ b ∈ sub (Formula.imp x y), b ∉ univ (c :: Γ) Δ) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
      RightBranch S k Γ Δ (Formula.imp x y) c x y :=
  ⟨leftBranch_of_foldPremise h U1 hk1 hsat1 hcl1 hS1 hcuts1 hoff1,
    rightBranch_of_foldPremise h U2 hk2 hsat2 hcl2 hS2 hcuts2 hoff2⟩

/-- **The exact content of the branch pair, in one statement**: the pair of
branches *is* the pair of fold premises, each carrying the `sub a` group on top
of the `sub c`/`S` closures.  `Q` does not occur in the statement, so the branch
obligations are `Q`-free data. -/
theorem branchPair_iff_foldPremises
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) :
    ((LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
        RightBranch S k Γ Δ (Formula.imp x y) c x y) ↔
      (∃ U1 : SDer true Γ (c :: Δ), ∃ U2 : SDer true (c :: Γ) Δ,
        scrk U1 ≤ k ∧ scrk U2 ≤ k ∧ SatCl U1 ∧ SatCl U2 ∧
          (∀ b ∈ sub c, NoCopy b U1 ∧ NoCopy b U2) ∧
            (∀ b ∈ sub (Formula.imp x y), NoCopy b U1 ∧ NoCopy b U2) ∧
              NoCopyAll S U1 ∧ NoCopyAll S U2)) := by
  rw [branchPair_iff_strongPremises h]
  constructor
  · rintro ⟨⟨U1, h1, h2, h3, h4, h5⟩, ⟨U2, k1, k2, k3, k4, k5⟩⟩
    exact ⟨U1, U2, h1, k1, h2, k2, fun b hb => ⟨h3 b hb, k3 b hb⟩,
      fun b hb => ⟨h4 b hb, k4 b hb⟩, h5, k5⟩
  · rintro ⟨U1, U2, h1, k1, h2, k2, h3, h4, h5, k5⟩
    exact ⟨⟨U1, h1, h2, fun b hb => (h3 b hb).1, fun b hb => (h4 b hb).1, h5⟩,
      ⟨U2, k1, k2, fun b hb => (h3 b hb).2, fun b hb => (h4 b hb).2, k5⟩⟩

/-! ## 3. The direct merge of the inner premises: the shared-formula census -/

/-- The row's `sub a` closure at `R1` puts `x` outside the `→L` tail `Γ₁`. -/
theorem essLeftRoot_x_not_mem_Γ₁
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) :
    x ∉ Γ₁ := by
  obtain ⟨-, -, -, -, -, -, hsubA, -⟩ := cutRoot_invariants h.1
  exact ((noCopy_sImpL_iff (a := x)).mp
    ((hsubA x (sub_imp_left (self_mem_sub x))).2.1)).1

/-- The row's `sub c` closure at `R1` puts `c` outside the `→L` tail `Γ₁`. -/
theorem essLeftRoot_c_not_mem_Γ₁
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) :
    c ∉ Γ₁ := by
  obtain ⟨-, -, -, -, -, -, -, hsubC⟩ := cutRoot_invariants h.1
  exact ((noCopy_sImpL_iff (a := c)).mp ((hsubC c (self_mem_sub c)).1)).1

/-- The row's `sub a` closure at `R2` puts `x` outside the `→L` tail `Γ₂`. -/
theorem essLeftRoot_x_not_mem_Γ₂
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) :
    x ∉ Γ₂ := by
  obtain ⟨-, -, -, -, -, -, hsubA, -⟩ := cutRoot_invariants h.1
  exact ((noCopy_sImpL_iff (a := x)).mp
    ((hsubA x (sub_imp_left (self_mem_sub x))).2.2)).1

/-- **The shared-formula census for the direct `A`–`B` merge.**  `SDer.merge`
cuts on the head of the first premise's succedent against the head of the
second's left context, so a merge (up to `SDer.congr`) needs a formula lying in
both `x :: c :: Δ` and `y :: Γ₁`.  Every such formula is either `y` itself or a
member of `Δ ∩ Γ₁`: `x` and `c` cannot be cut out of `A` against `B`, because
the row's own closures (`sub a` and `sub c` at `R1`) put both outside `Γ₁`. -/
theorem merge_targets_left
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    {d : Formula} (hdA : d ∈ x :: c :: Δ) (hdB : d ∈ y :: Γ₁) :
    d = y ∨ (d ∈ Δ ∧ d ∈ Γ₁) := by
  have hx : x ∉ Γ₁ := essLeftRoot_x_not_mem_Γ₁ h
  have hc : c ∉ Γ₁ := essLeftRoot_c_not_mem_Γ₁ h
  rcases List.mem_cons.mp hdA with h1 | h1
  · rw [h1] at hdB ⊢
    rcases List.mem_cons.mp hdB with h2 | h2
    · exact Or.inl h2
    · exact absurd h2 hx
  · rcases List.mem_cons.mp h1 with h1 | h1
    · rw [h1] at hdB ⊢
      rcases List.mem_cons.mp hdB with h2 | h2
      · exact Or.inl h2
      · exact absurd h2 hc
    · rcases List.mem_cons.mp hdB with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩

/-- **The direct `A`–`B` merge is structurally unavailable in the residual
position**: unless `y` is itself in `A`'s succedent (`y = x`, `y = c`, or
`y ∈ Δ`), the only shared formulas lie in `Δ ∩ Γ₁`, and there are none. -/
theorem no_shared_left
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hyx : y ≠ x) (hyc : y ≠ c) (hyΔ : y ∉ Δ) (hΔΓ₁ : ∀ d ∈ Δ, d ∉ Γ₁) :
    ¬ ∃ d, d ∈ x :: c :: Δ ∧ d ∈ y :: Γ₁ := by
  rintro ⟨d, hdA, hdB⟩
  rcases merge_targets_left h hdA hdB with heq | ⟨hdΔ, hdΓ⟩
  · rw [heq] at hdA
    rcases List.mem_cons.mp hdA with h1 | h1
    · exact hyx h1
    · rcases List.mem_cons.mp h1 with h2 | h2
      · exact hyc h2
      · exact hyΔ h2
  · exact hΔΓ₁ d hdΔ hdΓ

/-- **The shared-formula census for the direct `A2`–`B2` merge**, dually: every
shared formula is `y` itself or a member of `Δ ∩ Γ₂` (`x ∉ Γ₂` is the row's
`sub a` closure at `R2`). -/
theorem merge_targets_right
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    {d : Formula} (hdA : d ∈ x :: Δ) (hdB : d ∈ y :: Γ₂) :
    d = y ∨ (d ∈ Δ ∧ d ∈ Γ₂) := by
  have hx : x ∉ Γ₂ := essLeftRoot_x_not_mem_Γ₂ h
  rcases List.mem_cons.mp hdA with h1 | h1
  · rw [h1] at hdB ⊢
    rcases List.mem_cons.mp hdB with h2 | h2
    · exact Or.inl h2
    · exact absurd h2 hx
  · rcases List.mem_cons.mp hdB with h2 | h2
    · exact Or.inl h2
    · exact Or.inr ⟨h1, h2⟩

/-- **The direct `A2`–`B2` merge is structurally unavailable in the residual
position**, dually. -/
theorem no_shared_right
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hyx : y ≠ x) (hyΔ : y ∉ Δ) (hΔΓ₂ : ∀ d ∈ Δ, d ∉ Γ₂) :
    ¬ ∃ d, d ∈ x :: Δ ∧ d ∈ y :: Γ₂ := by
  rintro ⟨d, hdA, hdB⟩
  rcases merge_targets_right h hdA hdB with heq | ⟨hdΔ, hdΓ⟩
  · rw [heq] at hdA
    rcases List.mem_cons.mp hdA with h1 | h1
    · exact hyx h1
    · exact hyΔ h1
  · exact hΔΓ₂ d hdΔ hdΓ

/-! ## 4. The `Q`-free constructions: the erasure and weakening routes are
branches -/

/-- **The left branch when the consequent `y` is passive in `B`.**  The erasure
of `y` from `y :: Γ₁ ⊢ c :: Δ` keeps the cut rank, `SatCl` and every `NoCopy`
obligation, and the row supplies `NoCopy b B` for every `b ∈ sub a` and every
`b ∈ sub c`; so the erased, widened derivation carries the *full* `sub a` group
and is a branch, not only a fold premise.  No `Q`-closure is consumed. -/
theorem leftBranch_of_passive_y
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hnot : ¬ Uses y B) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y := by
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
  refine (leftBranch_iff_strongPremise h).mpr
    ⟨SDer.mono B' hΓ₁Γ (fun z hz => hz), ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B' hΓ₁Γ (fun z hz => hz)).mpr hB'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) B' hΓ₁Γ (fun z hz => hz)).mpr
      (hB'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).1).2.2))
  · intro b hb
    exact (noCopy_mono_iff (a := b) B' hΓ₁Γ (fun z hz => hz)).mpr
      (hB'nc b (((noCopy_sImpL_iff (a := b)).mp ((hsubA b hb).2.1)).2.2))
  · refine (noCopyAll_mono_iff B' hΓ₁Γ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hB'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR1 d hd)).2.2)

/-- **The right branch when the consequent `y` is passive in `B2`** (dual). -/
theorem rightBranch_of_passive_y
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hnot : ¬ Uses y B2) :
    RightBranch S k Γ Δ (Formula.imp x y) c x y := by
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
  refine (rightBranch_iff_strongPremise h).mpr
    ⟨SDer.mono B2' hΓ₂cΓ (fun z hz => hz), ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B2' hΓ₂cΓ (fun z hz => hz)).mpr hB2'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) B2' hΓ₂cΓ (fun z hz => hz)).mpr
      (hB2'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).2).2.2))
  · intro b hb
    exact (noCopy_mono_iff (a := b) B2' hΓ₂cΓ (fun z hz => hz)).mpr
      (hB2'nc b (((noCopy_sImpL_iff (a := b)).mp ((hsubA b hb).2.2)).2.2))
  · refine (noCopyAll_mono_iff B2' hΓ₂cΓ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hB2'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR2 d hd)).2.2)

/-- **Both branches when the consequent is passive in both inner premises.** -/
theorem branchPair_of_passive_y
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hnotB : ¬ Uses y B) (hnotB2 : ¬ Uses y B2) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
      RightBranch S k Γ Δ (Formula.imp x y) c x y :=
  ⟨leftBranch_of_passive_y h hnotB, rightBranch_of_passive_y h hnotB2⟩

/-- **The left branch when the antecedent `x` is passive in `A`.**  Dual
erasure axis: `erase_right` trims `x` from `Γ₁ ⊢ x :: c :: Δ`; the row supplies
`NoCopy b A` over `sub a` and `sub c`, so the trimmed, widened derivation is a
branch.  No `Q`-closure is consumed. -/
theorem leftBranch_of_passive_x
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hnot : ¬ Uses x A) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y := by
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
  refine (leftBranch_iff_strongPremise h).mpr
    ⟨SDer.mono A' hΓ₁Γ (fun z hz => hz), ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff A' hΓ₁Γ (fun z hz => hz)).mpr hA'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) A' hΓ₁Γ (fun z hz => hz)).mpr
      (hA'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).1).2.1))
  · intro b hb
    exact (noCopy_mono_iff (a := b) A' hΓ₁Γ (fun z hz => hz)).mpr
      (hA'nc b (((noCopy_sImpL_iff (a := b)).mp ((hsubA b hb).2.1)).2.1))
  · refine (noCopyAll_mono_iff A' hΓ₁Γ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hA'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR1 d hd)).2.1)

/-- **The right branch when the antecedent `x` is passive in `A2`** (dual). -/
theorem rightBranch_of_passive_x
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hnot : ¬ Uses x A2) :
    RightBranch S k Γ Δ (Formula.imp x y) c x y := by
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
  refine (rightBranch_iff_strongPremise h).mpr
    ⟨SDer.mono A2' hΓ₂cΓ (fun z hz => hz), ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff A2' hΓ₂cΓ (fun z hz => hz)).mpr hA2'sat
  · intro b hb
    exact (noCopy_mono_iff (a := b) A2' hΓ₂cΓ (fun z hz => hz)).mpr
      (hA2'nc b (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).2).2.1))
  · intro b hb
    exact (noCopy_mono_iff (a := b) A2' hΓ₂cΓ (fun z hz => hz)).mpr
      (hA2'nc b (((noCopy_sImpL_iff (a := b)).mp ((hsubA b hb).2.2)).2.1))
  · refine (noCopyAll_mono_iff A2' hΓ₂cΓ (fun z hz => hz)).mpr ?_
    intro d hd
    exact hA2'nc d (((noCopy_sImpL_iff (a := d)).mp (hnR2 d hd)).2.1)

/-- **Both branches when the antecedent is passive in both inner premises.** -/
theorem branchPair_of_passive_x
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hnotA : ¬ Uses x A) (hnotA2 : ¬ Uses x A2) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
      RightBranch S k Γ Δ (Formula.imp x y) c x y :=
  ⟨leftBranch_of_passive_x h hnotA, rightBranch_of_passive_x h hnotA2⟩

/-- **The left branch when the consequent lies in the shared context**
(`y ∈ Γ`).  `y :: Γ₁ ⊆ Γ`, so `B` itself is the premise — no erasure and no
passivity hypothesis — and its `sub a`/`sub c` closures are the row's.  This
carries the erasure route's dual weakening axis to the branch pair. -/
theorem leftBranch_of_mem_y
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hy : y ∈ Γ) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y := by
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
  refine (leftBranch_iff_strongPremise h).mpr
    ⟨SDer.mono B hΓ₁y (fun z hz => hz), ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B hΓ₁y (fun z hz => hz)).mpr ((satCl_sImpL).mp hclR1).2
  · intro b hb
    exact (noCopy_mono_iff (a := b) B hΓ₁y (fun z hz => hz)).mpr
      (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).1).2.2)
  · intro b hb
    exact (noCopy_mono_iff (a := b) B hΓ₁y (fun z hz => hz)).mpr
      (((noCopy_sImpL_iff (a := b)).mp ((hsubA b hb).2.1)).2.2)
  · refine (noCopyAll_mono_iff B hΓ₁y (fun z hz => hz)).mpr ?_
    intro d hd
    exact ((noCopy_sImpL_iff (a := d)).mp (hnR1 d hd)).2.2

/-- **The right branch when `y ∈ Γ`** (dual). -/
theorem rightBranch_of_mem_y
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hy : y ∈ Γ) :
    RightBranch S k Γ Δ (Formula.imp x y) c x y := by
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
  refine (rightBranch_iff_strongPremise h).mpr
    ⟨SDer.mono B2 hΓ₂y (fun z hz => hz), ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]
    omega
  · exact (satCl_mono_iff B2 hΓ₂y (fun z hz => hz)).mpr ((satCl_sImpL).mp hclR2).2
  · intro b hb
    exact (noCopy_mono_iff (a := b) B2 hΓ₂y (fun z hz => hz)).mpr
      (((noCopy_sImpL_iff (a := b)).mp (hsubC b hb).2).2.2)
  · intro b hb
    exact (noCopy_mono_iff (a := b) B2 hΓ₂y (fun z hz => hz)).mpr
      (((noCopy_sImpL_iff (a := b)).mp ((hsubA b hb).2.2)).2.2)
  · refine (noCopyAll_mono_iff B2 hΓ₂y (fun z hz => hz)).mpr ?_
    intro d hd
    exact ((noCopy_sImpL_iff (a := d)).mp (hnR2 d hd)).2.2

/-- **Both branches when `y ∈ Γ`.** -/
theorem branchPair_of_mem_y
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
    (hy : y ∈ Γ) :
    LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
      RightBranch S k Γ Δ (Formula.imp x y) c x y :=
  ⟨leftBranch_of_mem_y h hy, rightBranch_of_mem_y h hy⟩

/-! ## 5. The residual instance, `Q`-free -/

/-- **Both branches at `rl` by the uniform `y`-erasure route.**  The hand-built
initial sequents of `GbMDLEssLeftRoot` are not needed: the passivity of the
consequent in `B`/`B2` alone supplies the branch pair. -/
theorem rl_branchPair_of_passive_y :
    LeftBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY ∧
      RightBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY :=
  branchPair_of_passive_y rl_shape rl_passive_B_y rl_passive_B2_y

/-- **Both branches at `rl` by the dual `x`-erasure route.** -/
theorem rl_branchPair_of_passive_x :
    LeftBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY ∧
      RightBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY :=
  branchPair_of_passive_x rl_shape rl_passive_A_x rl_passive_A2_x

/-- **The exact failing obligation of every `Q`-route at `rl`**: the formula
`atom 5` lies in `sub c \ sub a` and occurs in `rlQ`'s explicit `→L` tail, so
the obligation `NoCopy (atom 5) rlQ` that both the widening and the `A`–`Q`–`B`
composition consume fails.  This is the only datum the `Q`-transports need and
the row does not supply. -/
theorem rl_q_failing_obligation :
    Formula.atom 5 ∈ sub rlC ∧ Formula.atom 5 ∉ sub rlA ∧
      ¬ NoCopy (Formula.atom 5) rlQ := by
  refine ⟨by simp [rlC, sub], by simp [rlA, rlX, sub], ?_⟩
  intro h
  simp [NoCopy, rlQ, rlX, rlY, rlA, rlC] at h

/-- **The two routes are complementary at `rl`**: exactly one formula of
`sub a` — the consequent `atom 0` — lies in the conclusion universe of the
fold's first premise, so §2's off-context automaticity covers four of the five
`sub a` formulas and the fifth must come from a premise's own closure, which §3
supplies.  Neither route is vacuous. -/
theorem rl_subA_mem_univ_iff (b : Formula) (hb : b ∈ sub rlA) :
    b ∈ univ rlΓ (rlC :: rlΔ) → b = rlY := by
  intro hmem
  rcases rl_sub_a b hb with rfl | rfl | rfl | rfl | rfl
  · simp [univ, sub, rlA, rlX, rlΓ, rlC, rlΔ, rlP, rlU] at hmem
  · simp [univ, sub, rlA, rlX, rlΓ, rlC, rlΔ, rlP, rlU] at hmem
  · simp [univ, sub, rlA, rlX, rlΓ, rlC, rlΔ, rlP, rlU] at hmem
  · simp [univ, sub, rlA, rlX, rlΓ, rlC, rlΔ, rlP, rlU] at hmem
  · rfl

/-- **`rl`, packaged**: the `Q`-tail closure fails, both branches hold without
it, and the fold follows at the row's rank from the branch pair rather than from
the hand-built initial sequents. -/
theorem rl_branches_qFree :
    ¬ (∀ b ∈ sub rlC, NoCopy b rlQ) ∧
      LeftBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY ∧
        RightBranch [] 1 rlΓ rlΔ rlA rlC rlX rlY ∧
          CutFold [] 1 rlΓ rlΔ rlC :=
  ⟨rl_qClosure_fails, rl_branchPair_of_passive_y.1, rl_branchPair_of_passive_y.2,
    cutFold_of_branchPair rl_shape rl_branchPair_of_passive_y.1
      rl_branchPair_of_passive_y.2⟩

/-! ## 6. The status -/

/-- **The status of the branch obligations in the essential `→L`-root compound
shape.**  Four conjuncts:

1. the branch pair is *exactly* the pair of fold premises carrying the `sub a`
   group — a datum that never mentions `Q`;
2. it holds without any `Q`-closure when the consequent is passive in both inner
   premises (the `y`-erasure route);
3. it holds without any `Q`-closure when the antecedent is passive in both inner
   premises (the `x`-erasure route);
4. it holds without any `Q`-closure when `y ∈ Γ` (the weakening route);

and, for comparison, from the `Q`-tail closure.  So the branch pair is `Q`-free
in every position the row's own premises determine, and the `Q`-route is only
one sufficient route. -/
theorem essLeftRoot_branch_status
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) :
    ((LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
        RightBranch S k Γ Δ (Formula.imp x y) c x y) ↔
      (∃ U1 : SDer true Γ (c :: Δ), ∃ U2 : SDer true (c :: Γ) Δ,
        scrk U1 ≤ k ∧ scrk U2 ≤ k ∧ SatCl U1 ∧ SatCl U2 ∧
          (∀ b ∈ sub c, NoCopy b U1 ∧ NoCopy b U2) ∧
            (∀ b ∈ sub (Formula.imp x y), NoCopy b U1 ∧ NoCopy b U2) ∧
              NoCopyAll S U1 ∧ NoCopyAll S U2)) ∧
      ((¬ Uses y B) → (¬ Uses y B2) →
        LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
          RightBranch S k Γ Δ (Formula.imp x y) c x y) ∧
      ((¬ Uses x A) → (¬ Uses x A2) →
        LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
          RightBranch S k Γ Δ (Formula.imp x y) c x y) ∧
      (y ∈ Γ → LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
        RightBranch S k Γ Δ (Formula.imp x y) c x y) ∧
      ((∀ b ∈ sub c, NoCopy b Q) →
        LeftBranch S k Γ Δ (Formula.imp x y) c x y ∧
          RightBranch S k Γ Δ (Formula.imp x y) c x y) :=
  ⟨branchPair_iff_foldPremises h,
    fun h1 h2 => branchPair_of_passive_y h h1 h2,
    fun h1 h2 => branchPair_of_passive_x h h1 h2,
    fun hy => branchPair_of_mem_y h hy,
    fun hq => ⟨leftBranch_of_qClosure h hq, rightBranch_of_qClosure h hq⟩⟩

end Row

end Scripture.Vedic.GbMDLBranchObl
