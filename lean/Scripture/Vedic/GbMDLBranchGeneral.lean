import Scripture.Vedic.GbMDLQFree
import Scripture.Vedic.GbMDLLeafSeq4

/-!
# Layer 3 — GbMDL: the general branch, characterized at every rank

`GbMDLBranchBuild`/`GbMDLQFree` closed the `→L`-root fold on eighteen context
shapes and pinned the general branch question to the tail discipline
`∀ b ∈ sub c \ sub a, NoCopy b Q` at the `→R` premise.  This module leaves the
shape census and characterizes the branch for **arbitrary** shapes, at **every**
rank, by transposing the `GbMDLLeafSeq4` closed form onto the branch sequents.

## What is proved

### §1. The semantic decomposition at every rank

* `branchForbidden S a c` — the branch's forbidden alphabet
  `sub c ++ (sub a ++ S)`.
* `ClosedWitness U k Θ Ξ` — a witness derivation of `Θ ⊢ Ξ` at cut rank `≤ k`,
  saturated, whose explicit tails avoid the whole alphabet `U`.
* `leftBranch_iff_sValid_and_closedWitness` — for arbitrary `S, k, Γ, Δ, a, c,
  x, y`:
  `LeftBranch S k Γ Δ a c x y ↔ SValid (x :: Γ) (y :: c :: Δ) ∧
  ClosedWitness (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)`.
  This is the exact form of "validity plus the two closure groups": validity is
  the semantic half, and the closures are the existence of a tail-disciplined
  witness.  It generalizes `leftBranch_content` to every rank and every shape.
* `leftBranch_sValid`, `rightBranch_sValid`, `leftBranch_mono_rank`,
  `rightBranch_mono_rank` — soundness and monotonicity in the rank budget.

### §2. The closed form of the branch: no derivation quantifier, every rank

`keepNot U Γ = Γ.filter (· ∉ U)` is the canonical disciplined tail.
`BranchClosed U k Γ Δ` has **one constructor per rule** of `SDer` — `bot`, `ax`,
`impL`, `impR`, the four box rules and the obligation rules — with every tail
the canonical `keepNot`, and one `cut` constructor whose formula is bounded by
the rank budget (`rank a ≤ k`) and whose premises carry the *grown* forbidden
list `U ++ sub a` (this is exactly the `SatCl` subformula closure at the cut
compiled into the alphabet).

* `branchClosed_sound` — a `BranchClosed` witness yields a real derivation with
  `scrk ≤ k`, `SatCl`, and `NoCopyAll U`.
* `branchClosed_complete` — conversely, *every* derivation with `scrk ≤ k`,
  `SatCl` and `NoCopyAll U` is a `BranchClosed` witness.  The `→L`/`→R` roots
  transport their own smaller tail into the canonical `keepNot`, and a `cut`
  root transports `SatCl`'s subformula closure into the grown alphabet.
* `branchClosed_mono` — the closed form is monotone in the contexts.
* `leftBranch_iff_branchClosed` / `rightBranch_iff_branchClosed` — **the exact
  characterization at every rank, for arbitrary shapes**:
  `LeftBranch S k Γ Δ a c x y ↔
  BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)`.
  So the branch question is exactly the derivability of a rule-by-rule
  recursion; no quantifier over derivations remains, and validity alone is not
  enough (§4).

### §3. The `NoBoxOb` transplant and the fold criterion

`allowed U Θ Ξ` is the alphabet `sub(Θ ++ Ξ) \ U`.  The cut-free sub-form of
`BranchClosed` is `GbMDLLeafSeq4.CutFree`, and the transplant is the implication
that a cut-free disciplined closed form settles the branch at *every* rank:

* `branchClosed_of_cutFree` — `CutFree T Θ Ξ K` implies `BranchClosed U k Θ Ξ`
  for every `k` whenever `T` is disjoint from `U` (via `cutFree_sound`,
  `satCl_of_cutfree`, `scrk_eq_zero_of_cutfree`, and completeness).
* `leftBranch_of_cutFree`, `leftBranch_of_allowedCutFree` — the transposed
  statement on the branch sequents, with the literal alphabet
  `T = sub c ∪ sub a ∪ S` on its allowed side.
* `rightBranch_of_allowedCutFree` — the dual branch.
* `cutFree_branch_iff_deriv_le` — the imported closed-form equivalence restated
  on the branch sequents: over the `NoBoxObList` fragment, the transposed
  closed form at budget `K` is exactly a cut-free derivation of the branch
  sequent whose tails lie in the alphabet and whose node count is `≤ K`.
* `cutFold_of_branchClosed` — both branch closed forms compose with
  `GbMDLEssentialRoot.cutFold_of_sImpL_root_of_branch` to give the fold at rank
  `k` for every component `S`.
* `cutFold_of_allowedCutFree` — the same composition from the two decidable
  `CutFree` criteria; this is the **decidable, settled-style criterion for the
  branches over the fragment** (per budget, by `branchCriterionDecidable` /
  `GbMDLLeafSeq4.cutFree_decidable`).
* `branchCriterionDecidable`, `leftBranchCriterionDecidable`,
  `rightBranchCriterionDecidable` — the criterion is decidable at every fixed
  node budget `K`.

### §4. The boundary: validity alone is not the branch

* `dgW`, `dg_sValid` — the distinguished branch sequent
  `atom 0 :: [atom 0 → atom 1, atom 0] ⊢ atom 1 :: atom 1 :: []` is derivable
  (hence valid).
* `dg_core` — its rank-zero **core** is a theorem
  (`leftBranchCore_nil_iff_sValid`), so the derivational core is not the
  obstruction.
* `not_leftBranch_dg` — but **no** rank-zero branch exists: the `→L` that
  introduces `atom 1` must copy `atom 0` into its premise tail
  (`GbMDLBranchBuild.not_leftBranch_distinguished`), and `atom 0 ∈ sub dgA`.
* `validity_not_sufficient` — the packaged statement: a valid branch sequent
  with a rank-zero core and **no** rank-zero branch.  So the closures are a
  genuine obstruction beyond validity, and the semantic reduction of §1 cannot
  drop them.

## What remains, exactly

1. **The exact characterization is the closed form of §2, not the cut-free one
   of §3.**  `BranchClosed` contains the `cut` constructor (rank-bounded, with
   the alphabet grown by `sub a`); `CutFree` is its cut-free sub-form.  The
   implication `CutFree → LeftBranch` is proved at every rank (§3); the converse
   would require replacing a rank-disciplined witness by a cut-free one while
   preserving the tail discipline.  At `k = 0` the cuts in question are on
   formulas of rank `0` (atoms and `⊥`), so the converse is exactly
   *atomic-cut elimination under the tail discipline*; for `k > 0` it would
   also need a bound on the cut formulas.  Neither is attempted here.
2. **The branch question is therefore reduced but not decided.**  It is exactly
   the derivability of `BranchClosed (branchForbidden S a c) k (x :: Γ)
   (y :: c :: Δ)` (§2).  The closed form is a rule-by-rule recursion with no
   derivation quantifier; the `NoBoxOb` route decides a *sufficient* criterion
   at each fixed node budget (§3), and the exact criterion's decidability is
   open (the `cut` constructor admits cuts on unboundedly many atoms).
3. **No counterexample and no uniform construction.**  §4 shows that validity
   plus the rank-zero core does not give the branch at rank `0`; no inhabited
   row is constructed on which the branch fails, and no shape is constructed on
   which a rank-`k` branch exists while no rank-`0` branch does.  The rank axis
   therefore remains a candidate obstruction only through the cut constructor
   of §2; it is not exhibited.

**Frontier sentence.**  For arbitrary shapes and every rank the branch is
exactly its closed form `BranchClosed (branchForbidden S a c) k (x :: Γ)
(y :: c :: Δ)` — one constructor per rule, canonical tails `keepNot`, a
rank-bounded `cut` constructor whose premises carry the alphabet grown by
`sub a` (`branchClosed_sound`, `branchClosed_complete`,
`leftBranch_iff_branchClosed`) — so the general branch question is exactly the
derivability of that recursion, its cut-free sub-form `GbMDLLeafSeq4.CutFree`
over the `NoBoxOb` fragment is a decidable-per-budget sufficient criterion
(`leftBranch_of_allowedCutFree`, `cutFold_of_allowedCutFree`,
`branchCriterionDecidable`) that composes with
`cutFold_of_sImpL_root_of_branch` to settle the fold at rank `k`, and validity
alone is refuted as a sufficient condition by a valid branch sequent whose
rank-zero core holds but whose rank-zero branch does not
(`validity_not_sufficient`).

## Build order

1. §1's `branchForbidden`, `ClosedWitness` and the decomposition iff, then
   soundness/monotonicity.
2. §2's `keepNot` lemmas, the `BranchClosed` inductive, context monotonicity,
   soundness, completeness, and the two branch iffs.
3. §3's `allowed` lemmas, the `CutFree → BranchClosed` transfer, the branch
   statements, the closed-form restatement, the two fold theorems, and the
   decidability wrappers.
4. §4's distinguished instance: the derivation, its validity, the core, the
   rank-zero refutation, and the packaged boundary.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]` (`Classical.choice`
enters only through the imported completeness/decidability results).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLBranchGeneral

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLCutEssential
open Scripture.Vedic.GbMDLEssentialRoot
open Scripture.Vedic.GbMDLDeepUseFold
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLBranchBuild
open Scripture.Vedic.GbMDLQFree
open Scripture.Vedic.GbMDLLeafSeq4

/-! ## 1. The semantic decomposition at every rank -/

/-- The branch's forbidden alphabet: the component's closure over `sub c`, the
row's closure over `sub a`, and the ambient component `S`. -/
def branchForbidden (S : List Formula) (a c : Formula) : List Formula :=
  sub c ++ (sub a ++ S)

/-- A witness of the branch's derivational content: a derivation at cut rank
`≤ k`, saturated, whose explicit tails avoid the alphabet `U`. -/
def ClosedWitness (U : List Formula) (k : Nat) (Θ Ξ : List Formula) : Prop :=
  ∃ W : SDer true Θ Ξ, scrk W ≤ k ∧ SatCl W ∧ NoCopyAll U W

/-- **The exact decomposition of the branch at every rank, for arbitrary
shapes**: the branch is validity of its sequent together with the existence of a
saturated witness at cut rank `≤ k` whose tails avoid `sub c ∪ sub a ∪ S`.  The
left conjunct is the semantic half, the right conjunct is the two closure
groups in bundled form. -/
theorem leftBranch_iff_sValid_and_closedWitness {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} :
    LeftBranch S k Γ Δ a c x y ↔
      SValid (x :: Γ) (y :: c :: Δ) ∧
        ClosedWitness (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ) := by
  constructor
  · rintro ⟨W, hk, hsat, hncC, hncA, hncS⟩
    refine ⟨SDer.sound W, W, hk, hsat, ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hncC b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact hncA b hb
    · exact hncS b hb
  · rintro ⟨-, W, hk, hsat, hnc⟩
    refine ⟨W, hk, hsat, ?_, ?_, ?_⟩
    · intro b hb
      exact hnc b (List.mem_append_left _ hb)
    · intro b hb
      exact hnc b (List.mem_append_right _ (List.mem_append_left _ hb))
    · intro b hb
      exact hnc b (List.mem_append_right _ (List.mem_append_right _ hb))

/-- The branch sequent is valid: soundness of its witness. -/
theorem leftBranch_sValid {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : LeftBranch S k Γ Δ a c x y) :
    SValid (x :: Γ) (y :: c :: Δ) := by
  obtain ⟨W, -⟩ := h
  exact SDer.sound W

/-- The dual soundness for the right branch. -/
theorem rightBranch_sValid {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : RightBranch S k Γ Δ a c x y) :
    SValid (x :: c :: Γ) (y :: Δ) := by
  obtain ⟨W, -⟩ := h
  exact SDer.sound W

/-- The branch is monotone in its rank budget. -/
theorem leftBranch_mono_rank {S : List Formula} {k k' : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : LeftBranch S k Γ Δ a c x y) (hk : k ≤ k') :
    LeftBranch S k' Γ Δ a c x y := by
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := h
  exact ⟨W, by omega, h2, h3, h4, h5⟩

/-- The dual monotonicity for the right branch. -/
theorem rightBranch_mono_rank {S : List Formula} {k k' : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : RightBranch S k Γ Δ a c x y) (hk : k ≤ k') :
    RightBranch S k' Γ Δ a c x y := by
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := h
  exact ⟨W, by omega, h2, h3, h4, h5⟩

/-! ## 2. The closed form: one constructor per rule, canonical tails -/

/-- The canonical disciplined tail: the members of `Γ` that avoid the forbidden
list `U`.  Every tail of a `BranchClosed` witness is this list, so no
sub-context is quantified and no forbidden formula can enter a tail. -/
def keepNot (U : List Formula) (Γ : List Formula) : List Formula :=
  Γ.filter fun z => decide (z ∉ U)

theorem mem_keepNot {U Γ : List Formula} {z : Formula} :
    z ∈ keepNot U Γ ↔ z ∈ Γ ∧ z ∉ U := by
  rw [keepNot, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

theorem keepNot_sub {U Γ : List Formula} {z : Formula} (h : z ∈ keepNot U Γ) :
    z ∈ Γ :=
  (mem_keepNot.mp h).1

theorem keepNot_not_mem {U Γ : List Formula} {z : Formula}
    (h : z ∈ keepNot U Γ) : z ∉ U :=
  (mem_keepNot.mp h).2

theorem not_mem_keepNot {U Γ : List Formula} {z : Formula} (h : z ∈ U) :
    z ∉ keepNot U Γ :=
  fun hz => keepNot_not_mem hz h

theorem keepNot_mono {U Γ Γ' : List Formula} (h : ∀ z ∈ Γ, z ∈ Γ') :
    ∀ z ∈ keepNot U Γ, z ∈ keepNot U Γ' :=
  fun z hz => mem_keepNot.mpr ⟨h z (keepNot_sub hz), keepNot_not_mem hz⟩

/-- Membership in `boxes` is monotone in the context. -/
theorem boxes_mono {Γ Γ' : List Formula} (h : ∀ z ∈ Γ, z ∈ Γ') :
    ∀ z ∈ boxes Γ, z ∈ boxes Γ' := by
  intro z hz
  rw [mem_boxes] at hz ⊢
  exact ⟨h z hz.1, hz.2⟩

/-- **The closed form of the branch.**  A `Nat`-indexed closure with one
constructor per rule of `SDer`: the leaf rules, `→L`, `→R`, the four box rules
and the obligation rules, each over the **canonical** tail `keepNot U`, and the
cut rule with the cut formula's rank bounded by `k` and the forbidden list grown
by the cut formula's subformula closure (so that `SatCl`'s retained-cut
obligation is compiled into the alphabet).  No sub-context and no derivation is
quantified. -/
inductive BranchClosed : List Formula → Nat → List Formula → List Formula → Prop where
  /-- `⊥`-left. -/
  | bot {U : List Formula} {k : Nat} {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) :
      BranchClosed U k Γ Δ
  /-- The initial sequent. -/
  | ax {U : List Formula} {k : Nat} {Γ Δ : List Formula} {p : Nat}
      (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ) : BranchClosed U k Γ Δ
  /-- `→L` at an implication of the left context, over the canonical tail. -/
  | impL {U : List Formula} {k : Nat} {Γ Δ : List Formula} {x y : Formula}
      (hm : Formula.imp x y ∈ Γ)
      (h1 : BranchClosed U k (keepNot U Γ) (x :: Δ))
      (h2 : BranchClosed U k (y :: keepNot U Γ) Δ) : BranchClosed U k Γ Δ
  /-- `→R` at an implication of the right context, over the canonical tail. -/
  | impR {U : List Formula} {k : Nat} {Γ Δ : List Formula} {x y : Formula}
      (hm : Formula.imp x y ∈ Δ)
      (h0 : BranchClosed U k (x :: Γ) (y :: keepNot U Δ)) : BranchClosed U k Γ Δ
  /-- `4` at a boxed right-context formula, over the canonical boxed tail. -/
  | four {U : List Formula} {k : Nat} {Γ Δ : List Formula} {b : Formula}
      (hm : Formula.box b ∈ Δ)
      (h0 : BranchClosed U k (keepNot U (boxes Γ)) [b]) : BranchClosed U k Γ Δ
  /-- `T` at a boxed left-context formula, over the canonical tail. -/
  | t {U : List Formula} {k : Nat} {Γ Δ : List Formula} {b : Formula}
      (hm : Formula.box b ∈ Γ)
      (h0 : BranchClosed U k (b :: keepNot U Γ) Δ) : BranchClosed U k Γ Δ
  /-- `Mon` at a pair of obligations, over the canonical boxed tail. -/
  | mon {U : List Formula} {k : Nat} {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
      (h1' : BranchClosed U k (φ :: keepNot U (boxes Γ)) [θ])
      (h2' : BranchClosed U k (ψ :: keepNot U (boxes Γ)) [χ])
      (h3' : BranchClosed U k (χ :: keepNot U (boxes Γ)) [ψ]) : BranchClosed U k Γ Δ
  /-- `D₁` at an obligation of the left context. -/
  | d1 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {φ ψ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ)
      (h0 : BranchClosed U k (φ :: keepNot U (boxes Γ)) []) : BranchClosed U k Γ Δ
  /-- `D₂` at two obligations of the left context. -/
  | d2 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
      (h0 : BranchClosed U k (φ :: θ :: keepNot U (boxes Γ)) [])
      (h1' : BranchClosed U k (ψ :: keepNot U (boxes Γ)) [χ])
      (h2' : BranchClosed U k (χ :: keepNot U (boxes Γ)) [ψ]) : BranchClosed U k Γ Δ
  /-- The cut rule: the cut formula's rank is bounded by the budget, and the
  premises carry the forbidden list grown by the cut formula's subformulas
  (the retained-cut obligation of `SatCl`). -/
  | cut {U : List Formula} {k : Nat} {Γ Δ : List Formula} {a : Formula}
      (hrank : rank a ≤ k)
      (h1 : BranchClosed (U ++ sub a) k Γ (a :: Δ))
      (h2 : BranchClosed (U ++ sub a) k (a :: Γ) Δ) : BranchClosed U k Γ Δ

/-- **The closed form is monotone in its two contexts.**  The canonical tails are
recomputed, and `keepNot` (respectively `keepNot` of `boxes`) is monotone. -/
theorem branchClosed_mono {U : List Formula} {k : Nat} {Γ Δ Γ' Δ' : List Formula}
    (h : BranchClosed U k Γ Δ) (hΓ : ∀ z ∈ Γ, z ∈ Γ') (hΔ : ∀ z ∈ Δ, z ∈ Δ') :
    BranchClosed U k Γ' Δ' := by
  induction h generalizing Γ' Δ' with
  | bot hb => exact .bot (hΓ _ hb)
  | ax hp hq => exact .ax (hΓ _ hp) (hΔ _ hq)
  | impL hm h1 h2 ih1 ih2 =>
      refine .impL (hΓ _ hm) ?_ ?_
      · refine ih1 (keepNot_mono hΓ) ?_
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΔ _ hz)
      · refine ih2 ?_ hΔ
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keepNot_mono hΓ _ hz)
  | impR hm h0 ih0 =>
      refine .impR (hΔ _ hm) ?_
      refine ih0 ?_ ?_
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΓ _ hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keepNot_mono hΔ _ hz)
  | four hm h0 ih0 =>
      refine .four (hΔ _ hm) ?_
      exact ih0 (keepNot_mono (boxes_mono hΓ)) (fun z hz => hz)
  | t hm h0 ih0 =>
      refine .t (hΓ _ hm) ?_
      refine ih0 ?_ hΔ
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keepNot_mono hΓ _ hz)
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      refine .mon (hΓ _ h1) (hΔ _ h2) ?_ ?_ ?_
      · exact ih1 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
      · exact ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
      · exact ih3 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
  | d1 h1 h0 ih0 =>
      refine .d1 (hΓ _ h1) ?_
      exact ih0 (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
        (fun z hz => hz)
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      refine .d2 (hΓ _ h1) (hΓ _ h2) ?_ ?_ ?_
      · exact ih0 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz)))
          (fun z hz => hz)
      · exact ih1 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
      · exact ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
  | cut hrank h1 h2 ih1 ih2 =>
      exact .cut hrank
        (ih1 hΓ (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΔ _ hz)))
        (ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΓ _ hz)) hΔ)

/-- **Soundness of the closed form.**  A `BranchClosed` witness builds a real
derivation: cut rank `≤ k`, saturated, tails avoiding `U`. -/
theorem branchClosed_sound {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosed U k Γ Δ) :
    ∃ W : SDer true Γ Δ, scrk W ≤ k ∧ SatCl W ∧ NoCopyAll U W := by
  induction h with
  | bot hb =>
      exact ⟨SDer.botL hb, by simp, by simp [SatCl], fun b _ => by simp [NoCopy]⟩
  | ax hp hq =>
      exact ⟨SDer.ax hp hq, by simp, by simp [SatCl], fun b _ => by simp [NoCopy]⟩
  | impL hm h1 h2 ih1 ih2 =>
      obtain ⟨W1, hk1, hc1, hn1⟩ := ih1
      obtain ⟨W2, hk2, hc2, hn2⟩ := ih2
      refine ⟨SDer.sImpL hm (fun z hz => keepNot_sub hz) W1 W2, ?_,
        (satCl_sImpL).mpr ⟨hc1, hc2⟩, ?_⟩
      · rw [scrk_sImpL]
        omega
      · intro b hb
        exact (noCopy_sImpL_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn1 b hb, hn2 b hb⟩
  | impR hm h0 ih0 =>
      obtain ⟨W0, hk0, hc0, hn0⟩ := ih0
      refine ⟨SDer.sImpR hm (fun z hz => keepNot_sub hz) W0, ?_,
        (satCl_sImpR).mpr hc0, ?_⟩
      · rw [scrk_sImpR]
        exact hk0
      · intro b hb
        exact (noCopy_sImpR_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | four hm h0 ih0 =>
      obtain ⟨W0, hk0, hc0, hn0⟩ := ih0
      refine ⟨SDer.sFour hm (fun z hz => keepNot_sub hz) W0, ?_,
        (satCl_sFour).mpr hc0, ?_⟩
      · rw [scrk_sFour]
        exact hk0
      · intro b hb
        exact (noCopy_sFour_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | t hm h0 ih0 =>
      obtain ⟨W0, hk0, hc0, hn0⟩ := ih0
      refine ⟨SDer.sT hm (fun z hz => keepNot_sub hz) W0, ?_,
        (satCl_sT).mpr hc0, ?_⟩
      · rw [scrk_sT]
        exact hk0
      · intro b hb
        exact (noCopy_sT_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      obtain ⟨W1, hk1, hc1, hn1⟩ := ih1
      obtain ⟨W2, hk2, hc2, hn2⟩ := ih2
      obtain ⟨W3, hk3, hc3, hn3⟩ := ih3
      refine ⟨SDer.sMon h1 h2 (fun z hz => keepNot_sub hz) W1 W2 W3, ?_,
        (satCl_sMon).mpr ⟨hc1, hc2, hc3⟩, ?_⟩
      · rw [scrk_sMon]
        omega
      · intro b hb
        exact (noCopy_sMon_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn1 b hb, hn2 b hb, hn3 b hb⟩
  | d1 h1 h0 ih0 =>
      obtain ⟨W0, hk0, hc0, hn0⟩ := ih0
      refine ⟨SDer.sD1 h1 (fun z hz => keepNot_sub hz) W0, ?_,
        (satCl_sD1).mpr hc0, ?_⟩
      · rw [scrk_sD1]
        exact hk0
      · intro b hb
        exact (noCopy_sD1_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      obtain ⟨W0, hk0, hc0, hn0⟩ := ih0
      obtain ⟨W1, hk1, hc1, hn1⟩ := ih1
      obtain ⟨W2, hk2, hc2, hn2⟩ := ih2
      refine ⟨SDer.sD2 h1 h2 (fun z hz => keepNot_sub hz) W0 W1 W2, ?_,
        (satCl_sD2).mpr ⟨hc0, hc1, hc2⟩, ?_⟩
      · rw [scrk_sD2]
        omega
      · intro b hb
        exact (noCopy_sD2_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb, hn1 b hb, hn2 b hb⟩
  | cut hrank h1 h2 ih1 ih2 =>
      obtain ⟨W1, hk1, hc1, hn1⟩ := ih1
      obtain ⟨W2, hk2, hc2, hn2⟩ := ih2
      refine ⟨SDer.sCut rfl W1 W2, ?_, (satCl_cut rfl W1 W2).mpr ⟨?_, hc1, hc2⟩,
        (noCopyAll_cut_iff rfl W1 W2).mpr ⟨?_, ?_⟩⟩
      · rw [scrk_sCut]
        omega
      · intro b hb
        exact ⟨hn1 b (List.mem_append_right _ hb), hn2 b (List.mem_append_right _ hb)⟩
      · intro b hb
        exact hn1 b (List.mem_append_left _ hb)
      · intro b hb
        exact hn2 b (List.mem_append_left _ hb)

/-- **Completeness of the closed form.**  Every derivation with cut rank `≤ k`,
saturated, whose tails avoid `U`, is a `BranchClosed` witness.  The `→L`/`→R`
roots move their own (smaller) tail into the canonical `keepNot`, and a cut root
moves `SatCl`'s subformula closure into the grown alphabet. -/
theorem branchClosed_complete :
    ∀ {Γ Δ : List Formula} (u : SDer true Γ Δ) (U : List Formula) (k : Nat),
      scrk u ≤ k → SatCl u → NoCopyAll U u → BranchClosed U k Γ Δ := by
  intro Γ Δ u
  induction u with
  | ax hp hq =>
      intro U k _ _ _
      exact .ax hp hq
  | botL hb =>
      intro U k _ _ _
      exact .bot hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ Γ₁ x y
      intro U k hscrk hsat hnc
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sImpL] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sImpL] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_sImpL).mp hsat).1
      have hsat2 : SatCl s2 := ((satCl_sImpL).mp hsat).2
      have hnc1 : NoCopyAll U s1 :=
        fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hnc b hb)).2.1
      have hnc2 : NoCopyAll U s2 :=
        fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hnc b hb)).2.2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U Γ₀ := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sImpL_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .impL hm ?_ ?_
      · exact branchClosed_mono (ih1 U k hscrk1 hsat1 hnc1) htail (fun z hz => hz)
      · exact branchClosed_mono (ih2 U k hscrk2 hsat2 hnc2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
  | sImpR hm hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Δ₁ x y
      intro U k hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sImpR] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sImpR).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b hb => ((noCopy_sImpR_iff (a := b)).mp (hnc b hb)).2
      have htail : ∀ z ∈ Δ₁, z ∈ keepNot U Δ₀ := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sImpR_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .impR hm ?_
      exact branchClosed_mono (ih0 U k hscrk0 hsat0 hnc0)
        (fun z hz => hz)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htail z hz))
  | sFour hm hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Γ₁ b
      intro U k hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sFour] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sFour).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b' hb' => ((noCopy_sFour_iff (a := b')).mp (hnc b' hb')).2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sFour_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .four hm ?_
      exact branchClosed_mono (ih0 U k hscrk0 hsat0 hnc0) htail (fun z hz => hz)
  | sT hm hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Γ₁ b
      intro U k hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sT] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sT).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b' hb' => ((noCopy_sT_iff (a := b')).mp (hnc b' hb')).2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U Γ₀ := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sT_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .t hm ?_
      exact branchClosed_mono (ih0 U k hscrk0 hsat0 hnc0)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htail z hz))
        (fun z hz => hz)
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rename_i Γ₀ Δ₀ Γ₁ φ ψ θ χ
      intro U k hscrk hsat hnc
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sMon] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sMon] at hscrk; omega
      have hscrk3 : scrk s3 ≤ k := by rw [scrk_sMon] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_sMon).mp hsat).1
      have hsat2 : SatCl s2 := ((satCl_sMon).mp hsat).2.1
      have hsat3 : SatCl s3 := ((satCl_sMon).mp hsat).2.2
      have hnc1 : NoCopyAll U s1 :=
        fun b hb => ((noCopy_sMon_iff (a := b)).mp (hnc b hb)).2.1
      have hnc2 : NoCopyAll U s2 :=
        fun b hb => ((noCopy_sMon_iff (a := b)).mp (hnc b hb)).2.2.1
      have hnc3 : NoCopyAll U s3 :=
        fun b hb => ((noCopy_sMon_iff (a := b)).mp (hnc b hb)).2.2.2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sMon_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .mon h1 h2 ?_ ?_ ?_
      · exact branchClosed_mono (ih1 U k hscrk1 hsat1 hnc1)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
      · exact branchClosed_mono (ih2 U k hscrk2 hsat2 hnc2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
      · exact branchClosed_mono (ih3 U k hscrk3 hsat3 hnc3)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
  | sD1 h1 hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Γ₁ φ ψ
      intro U k hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sD1] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sD1).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b hb => ((noCopy_sD1_iff (a := b)).mp (hnc b hb)).2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sD1_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .d1 h1 ?_
      exact branchClosed_mono (ih0 U k hscrk0 hsat0 hnc0)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htail z hz))
        (fun z hz => hz)
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rename_i Γ₀ Δ₀ Γ₁ φ ψ θ χ
      intro U k hscrk hsat hnc
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sD2] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sD2] at hscrk; omega
      have hscrk3 : scrk s3 ≤ k := by rw [scrk_sD2] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_sD2).mp hsat).1
      have hsat2 : SatCl s2 := ((satCl_sD2).mp hsat).2.1
      have hsat3 : SatCl s3 := ((satCl_sD2).mp hsat).2.2
      have hnc1 : NoCopyAll U s1 :=
        fun b hb => ((noCopy_sD2_iff (a := b)).mp (hnc b hb)).2.1
      have hnc2 : NoCopyAll U s2 :=
        fun b hb => ((noCopy_sD2_iff (a := b)).mp (hnc b hb)).2.2.1
      have hnc3 : NoCopyAll U s3 :=
        fun b hb => ((noCopy_sD2_iff (a := b)).mp (hnc b hb)).2.2.2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sD2_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .d2 h1 h2 ?_ ?_ ?_
      · exact branchClosed_mono (ih1 U k hscrk1 hsat1 hnc1)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (htail z hz)))
          (fun z hz => hz)
      · exact branchClosed_mono (ih2 U k hscrk2 hsat2 hnc2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
      · exact branchClosed_mono (ih3 U k hscrk3 hsat3 hnc3)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ a
      intro U k hscrk hsat hnc
      have hrank : rank a ≤ k := by
        rw [scrk_sCut] at hscrk
        omega
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sCut] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sCut] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_cut hc s1 s2).mp hsat).2.1
      have hsat2 : SatCl s2 := ((satCl_cut hc s1 s2).mp hsat).2.2
      have hnc1 : NoCopyAll (U ++ sub a) s1 := fun b hb =>
        (List.mem_append.mp hb).elim
          (fun hU => (noCopyAll_cut_iff hc s1 s2).mp hnc |>.1 b hU)
          (fun hsubA => ((satCl_cut hc s1 s2).mp hsat).1 b hsubA |>.1)
      have hnc2 : NoCopyAll (U ++ sub a) s2 := fun b hb =>
        (List.mem_append.mp hb).elim
          (fun hU => (noCopyAll_cut_iff hc s1 s2).mp hnc |>.2 b hU)
          (fun hsubA => ((satCl_cut hc s1 s2).mp hsat).1 b hsubA |>.2)
      exact .cut hrank (ih1 (U ++ sub a) k hscrk1 hsat1 hnc1)
        (ih2 (U ++ sub a) k hscrk2 hsat2 hnc2)

/-! ### The branch is exactly its closed form -/

/-- **The left branch from its closed form.** -/
theorem leftBranch_of_branchClosed {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)) :
    LeftBranch S k Γ Δ a c x y := by
  obtain ⟨W, hk, hsat, hnc⟩ := branchClosed_sound h
  refine ⟨W, hk, hsat, ?_, ?_, ?_⟩
  · intro b hb
    exact hnc b (List.mem_append_left _ hb)
  · intro b hb
    exact hnc b (List.mem_append_right _ (List.mem_append_left _ hb))
  · intro b hb
    exact hnc b (List.mem_append_right _ (List.mem_append_right _ hb))

/-- **The right branch from its closed form.** -/
theorem rightBranch_of_branchClosed {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : BranchClosed (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ)) :
    RightBranch S k Γ Δ a c x y := by
  obtain ⟨W, hk, hsat, hnc⟩ := branchClosed_sound h
  refine ⟨W, hk, hsat, ?_, ?_, ?_⟩
  · intro b hb
    exact hnc b (List.mem_append_left _ hb)
  · intro b hb
    exact hnc b (List.mem_append_right _ (List.mem_append_left _ hb))
  · intro b hb
    exact hnc b (List.mem_append_right _ (List.mem_append_right _ hb))

/-- **The left branch is its closed form.** -/
theorem branchClosed_of_leftBranch {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : LeftBranch S k Γ Δ a c x y) :
    BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ) := by
  obtain ⟨W, hk, hsat, hncC, hncA, hncS⟩ := h
  refine branchClosed_complete W (branchForbidden S a c) k hk hsat ?_
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hncC b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hncA b hb
  · exact hncS b hb

/-- **The right branch is its closed form.** -/
theorem branchClosed_of_rightBranch {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : RightBranch S k Γ Δ a c x y) :
    BranchClosed (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ) := by
  obtain ⟨W, hk, hsat, hncC, hncA, hncS⟩ := h
  refine branchClosed_complete W (branchForbidden S a c) k hk hsat ?_
  intro b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hncC b hb
  rcases List.mem_append.mp hb with hb | hb
  · exact hncA b hb
  · exact hncS b hb

/-- **The general branch question, characterized at every rank for arbitrary
shapes**: the branch is exactly its rule-by-rule closed form, with the two
closure groups compiled into the alphabet and the cut rule constrained to the
rank budget and the grown alphabet. -/
theorem leftBranch_iff_branchClosed {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} :
    LeftBranch S k Γ Δ a c x y ↔
      BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ) :=
  ⟨branchClosed_of_leftBranch, leftBranch_of_branchClosed⟩

/-- The dual characterization of the right branch. -/
theorem rightBranch_iff_branchClosed {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} :
    RightBranch S k Γ Δ a c x y ↔
      BranchClosed (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ) :=
  ⟨branchClosed_of_rightBranch, rightBranch_of_branchClosed⟩

/-! ## 3. The `NoBoxOb` transplant and the fold criterion -/

/-- The alphabet of the branch sequent that is *not* forbidden: the subformulas
of the two conclusion contexts, with the forbidden list removed.  This is the
allowed side of `T = sub c ∪ sub a ∪ S`. -/
def allowed (U Θ Ξ : List Formula) : List Formula :=
  ((Θ ++ Ξ).flatMap sub).filter fun z => decide (z ∉ U)

theorem mem_allowed {U Θ Ξ : List Formula} {z : Formula} :
    z ∈ allowed U Θ Ξ ↔ z ∈ (Θ ++ Ξ).flatMap sub ∧ z ∉ U := by
  rw [allowed, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

/-- Every forbidden formula is outside the allowed alphabet. -/
theorem allowed_disjoint {U Θ Ξ : List Formula} {b : Formula} (hb : b ∈ U) :
    b ∉ allowed U Θ Ξ :=
  fun h => (mem_allowed.mp h).2 hb

/-- **The cut-free closed form is inside the branch closed form.**  A
`GbMDLLeafSeq4.CutFree` witness whose alphabet is disjoint from the forbidden
list `U` is a `BranchClosed` witness at every rank: the cut-free witness has cut
rank zero and its tail discipline is the closure. -/
theorem branchClosed_of_cutFree {U T Θ Ξ : List Formula} {k K : Nat}
    (hdisj : ∀ b ∈ U, b ∉ T) (hcf : CutFree T Θ Ξ K) :
    BranchClosed U k Θ Ξ := by
  obtain ⟨s, hcut, hdisc, -⟩ := cutFree_sound hcf
  refine branchClosed_complete s U k ?_ (satCl_of_cutfree s hcut) ?_
  · rw [scrk_eq_zero_of_cutfree s hcut]
    omega
  · intro b hb
    exact hdisc b (hdisj b hb)

/-- **The cut-free transplant at the branch sequents.**  A `CutFree` witness of
the left branch's sequent whose alphabet meets the forbidden list
`sub c ∪ sub a ∪ S` nowhere yields the left branch at *every* rank. -/
theorem leftBranch_of_cutFree {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {T : List Formula} {K : Nat}
    (hdisj : ∀ b ∈ branchForbidden S a c, b ∉ T)
    (hcf : CutFree T (x :: Γ) (y :: c :: Δ) K) :
    LeftBranch S k Γ Δ a c x y :=
  leftBranch_of_branchClosed (branchClosed_of_cutFree hdisj hcf)

/-- **The cut-free transplant with the literal alphabet** `sub c ∪ sub a ∪ S`
removed from the sequent's subformula closure. -/
theorem leftBranch_of_allowedCutFree {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {K : Nat}
    (hcf : CutFree (allowed (branchForbidden S a c) (x :: Γ) (y :: c :: Δ))
      (x :: Γ) (y :: c :: Δ) K) :
    LeftBranch S k Γ Δ a c x y :=
  leftBranch_of_cutFree (fun b hb => allowed_disjoint hb) hcf

/-- The dual transplant for the right branch. -/
theorem rightBranch_of_allowedCutFree {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {K : Nat}
    (hcf : CutFree (allowed (branchForbidden S a c) (x :: c :: Γ) (y :: Δ))
      (x :: c :: Γ) (y :: Δ) K) :
    RightBranch S k Γ Δ a c x y :=
  rightBranch_of_branchClosed
    (branchClosed_of_cutFree (fun b hb => allowed_disjoint hb) hcf)

/-- **The transplanted closed form on the branch sequents, verbatim.**  Over the
`NoBoxObList` fragment the closed form at budget `K` is exactly a cut-free
derivation of the branch sequent whose explicit tails lie in the alphabet and
whose node count is at most `K`. -/
theorem cutFree_branch_iff_deriv_le {T Θ Ξ : List Formula} {K : Nat}
    (hΘ : NoBoxObList Θ) (hΞ : NoBoxObList Ξ) :
    CutFree T Θ Ξ K ↔
      ∃ s : SDer true Θ Ξ, cutCount s = 0 ∧
        (∀ b : Formula, b ∉ T → NoCopy b s) ∧ ssize s ≤ K :=
  cutFree_iff_deriv_le hΘ hΞ

/-- **The fold at rank `k` from the two branch closed forms.**  Composes
`GbMDLEssentialRoot.cutFold_of_sImpL_root_of_branch` with §2. -/
theorem cutFold_of_branchClosed {S : List Formula} {k : Nat}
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
    (hbrL : BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ))
    (hbrR : BranchClosed (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ)) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_branchClosed hbrL)
    (rightBranch_of_branchClosed hbrR)

/-- **The fold at rank `k` from the two decidable, cut-free branch criteria.**
This is the settled-style criterion over the `NoBoxOb` fragment: both branches
follow from their cut-free closed forms, and the fold follows from the branch
pair. -/
theorem cutFold_of_allowedCutFree {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {KL KR : Nat}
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
    (hcfL : CutFree (allowed (branchForbidden S a c) (x :: Γ) (y :: c :: Δ))
      (x :: Γ) (y :: c :: Δ) KL)
    (hcfR : CutFree (allowed (branchForbidden S a c) (x :: c :: Γ) (y :: Δ))
      (x :: c :: Γ) (y :: Δ) KR) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_allowedCutFree hcfL)
    (rightBranch_of_allowedCutFree hcfR)

/-- **The branch criterion is decidable at every fixed node budget.**  A direct
wrapper around `GbMDLLeafSeq4.cutFree_decidable`; the criterion's alphabet is the
allowed side of `sub c ∪ sub a ∪ S`. -/
def branchCriterionDecidable (U Θ Ξ : List Formula) (K : Nat) :
    Decidable (CutFree (allowed U Θ Ξ) Θ Ξ K) :=
  cutFree_decidable (allowed U Θ Ξ) K Θ Ξ

/-- The same criterion at the left branch's sequent. -/
def leftBranchCriterionDecidable {S : List Formula} {Γ Δ : List Formula}
    {a c x y : Formula} (K : Nat) :
    Decidable (CutFree (allowed (branchForbidden S a c) (x :: Γ) (y :: c :: Δ))
      (x :: Γ) (y :: c :: Δ) K) :=
  branchCriterionDecidable (branchForbidden S a c) (x :: Γ) (y :: c :: Δ) K

/-- The same criterion at the right branch's sequent. -/
def rightBranchCriterionDecidable {S : List Formula} {Γ Δ : List Formula}
    {a c x y : Formula} (K : Nat) :
    Decidable (CutFree (allowed (branchForbidden S a c) (x :: c :: Γ) (y :: Δ))
      (x :: c :: Γ) (y :: Δ) K) :=
  branchCriterionDecidable (branchForbidden S a c) (x :: c :: Γ) (y :: Δ) K

/-! ## 4. The boundary: validity and the rank-zero core are not the branch -/

/-- The distinguished left context: the implication `atom 0 → atom 1` together
with its antecedent. -/
def dgΓ : List Formula := [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]

/-- The distinguished right tail is empty. -/
def dgΔ : List Formula := []

/-- The cut formula of the distinguished instance. -/
def dgA : Formula := Formula.imp (Formula.atom 0) (Formula.atom 1)

/-- The second right-context formula of the distinguished branch sequent. -/
def dgC : Formula := Formula.atom 1

/-- The antecedent of the distinguished cut formula. -/
def dgX : Formula := Formula.atom 0

/-- The consequent of the distinguished cut formula. -/
def dgY : Formula := Formula.atom 1

/-- The distinguished branch sequent
`atom 0 :: [atom 0 → atom 1, atom 0] ⊢ atom 1 :: atom 1 :: []` is derivable:
`→L` at the distinguished implication, whose first premise must carry `atom 0`
in its explicit tail. -/
abbrev dgW : SDer true (dgX :: dgΓ) (dgY :: dgC :: dgΔ) :=
  SDer.sImpL (x := Formula.atom 0) (y := Formula.atom 1)
    (Γ := dgX :: dgΓ) (Δ := dgY :: dgC :: dgΔ) (Γ₁ := [Formula.atom 0])
    (by simp [dgX, dgΓ, dgA])
    (by simp [dgX, dgΓ])
    (SDer.ax (p := 0) (by simp) (by simp))
    (SDer.ax (p := 1) (by simp) (by simp [dgY, dgC, dgΔ]))

/-- The distinguished branch sequent is valid. -/
theorem dg_sValid : SValid (dgX :: dgΓ) (dgY :: dgC :: dgΔ) :=
  SDer.sound dgW

/-- Its rank-zero **core** is a theorem: the derivational core is never the
obstruction. -/
theorem dg_core : LeftBranchCore [] 0 dgΓ dgΔ dgA dgC dgX dgY :=
  leftBranchCore_nil_iff_sValid.mpr dg_sValid

/-- **No rank-zero left branch exists at the distinguished instance**: the `→L`
that introduces `atom 1` must copy `atom 0` into its premise tail, and
`atom 0 ∈ sub dgA`. -/
theorem not_leftBranch_dg : ¬ LeftBranch [] 0 dgΓ dgΔ dgA dgC dgX dgY := by
  refine not_leftBranch_distinguished (S := []) (Γ := dgΓ) (Δ := dgΔ)
    (c := dgC) ?_ ?_ ?_
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr rfl
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · simp [dgΔ] at hz
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl ⟨1, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl ⟨1, rfl⟩
    · simp [dgΔ] at hz
  · intro hz
    rcases List.mem_cons.mp hz with h | h
    · cases h
    rcases List.mem_cons.mp h with h | h
    · cases h
    · simp [dgΔ] at h

/-- The closure groups are not a consequence of validity: at the distinguished
sequent no tail-disciplined witness exists at rank zero. -/
theorem not_closedWitness_dg :
    ¬ ClosedWitness (branchForbidden [] dgA dgC) 0 (dgX :: dgΓ) (dgY :: dgC :: dgΔ) := by
  intro h
  exact not_leftBranch_dg ((leftBranch_iff_sValid_and_closedWitness).mpr ⟨dg_sValid, h⟩)

/-- **Validity is not sufficient for the branch.**  The distinguished branch
sequent is valid and its rank-zero core is a theorem, yet there is no
tail-disciplined witness at rank zero and hence no rank-zero branch: the
closures over `sub a` are a genuine obstruction beyond validity. -/
theorem validity_not_sufficient :
    SValid (dgX :: dgΓ) (dgY :: dgC :: dgΔ) ∧
      LeftBranchCore [] 0 dgΓ dgΔ dgA dgC dgX dgY ∧
      ¬ ClosedWitness (branchForbidden [] dgA dgC) 0 (dgX :: dgΓ) (dgY :: dgC :: dgΔ) ∧
      ¬ LeftBranch [] 0 dgΓ dgΔ dgA dgC dgX dgY :=
  ⟨dg_sValid, dg_core, not_closedWitness_dg, not_leftBranch_dg⟩

end Scripture.Vedic.GbMDLBranchGeneral
