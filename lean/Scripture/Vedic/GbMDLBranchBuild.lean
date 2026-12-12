import Scripture.Vedic.GbMDLEssentialRoot
import Scripture.Vedic.GbMDLDeepUseFold

/-!
# Layer 3 — GbMDL: building the two branch derivations of the `→L`-root fold

`GbMDLEssentialRoot` pinned the `→L`-root shape's fold at rank `k` to its two
branch obligations `LeftBranch`/`RightBranch` — tail-disciplined derivations of
`x :: Γ ⊢ y :: c :: Δ` and `x :: c :: Γ ⊢ y :: Δ` at rank `≤ k` avoiding
`sub c ∪ sub a ∪ S` — proved the branch sequents necessary in every root shape,
and exhibited a frontier instance satisfying both branches while failing the old
`Q`-tail closure.  The question left open there: **does every inhabited row shape
admit the two branches?**  This module attacks that question in four ways and
pins the answer's exact location.

## What is proved

### §1. The branch is its derivational core plus two closure groups

* `LeftBranchCore` / `RightBranchCore` — the branch without the two `NoCopy`
  groups over `sub c` and `sub a`: a derivation at rank `≤ k`, saturated, avoiding
  the component.
* `leftBranch_core` / `rightBranch_core` — the branch gives the core.
* `leftBranch_content` / `rightBranch_content` — the branch **is** the core plus
  the two closure groups.
* `sValid_mono`, `sValid_shortBranch`, `sValid_leftBranch`, `sValid_rightBranch`
  — **both branch sequents are valid on the row's data** (from `SDer.sound Q`
  and `Δ₁ ⊆ a :: Δ`): validity is never the obstruction.
* `leftBranchCore_nil` / `rightBranchCore_nil` — **the core exists at rank `0`
  for every inhabited row** (`S = []`): the branch sequents are valid, and
  completeness gives cut-free saturated derivations.
* `leftBranchCore_nil_iff_sValid` / `rightBranchCore_nil_iff_sValid` — at the
  empty component and rank `0` the core is *exactly* validity of the branch
  sequent.  So the open content of the branches is precisely the two tail-closure
  groups (and the component, for `S ≠ []`).

### §2. Context-fresh constructions

The branches need not pass through `Q` at all: they can be rebuilt from the
*contents of the contexts*, with empty explicit tails (so every `NoCopy` group
and every component is free, at every rank).

* `leftBranch_of_ax` / `rightBranch_of_ax` — `y = atom q` with `atom q` in the
  branch's left context: the initial sequent.
* `leftBranch_of_ax_right` / `rightBranch_of_ax_right` — `x = atom p` with
  `atom p` in the branch's right context: the dual initial sequent.
* `leftBranch_of_botL` / `rightBranch_of_botL` — `⊥` in the branch's left context.
* `leftBranch_of_selfImp` / `rightBranch_of_selfImp` — the right context contains
  a reflexivity implication `atom p → atom p`: `→R` over the initial sequent
  `p ⊢ p` (the frontier instance's own route, made uniform).
* `leftBranch_of_sT_bot` / `rightBranch_of_sT_bot` — `□⊥` in the branch's left
  context: `T` over the explosive premiss, empty tail.

### §3. Every construction through `Q` is exactly the off-`sub a` closure

* `mem_append_cons_cons` — the context permutation `A ++ (y :: B) ~ y :: (A ++ B)`.
* The **inversion** route is exactly the decomposition `A`, `B`, `A2`, `B2` that
  `cutRoot_invariants` reads off `R1`/`R2`; it is the same data the composition
  consumes, so it adds no closure.
* The `GbMDLStripeFive` **refit** pattern does not apply: `refitRight`/`refitLeft`
  are complete only at `weight ≤ 2` (a unary rule over a leaf), and they delete a
  *redundant occurrence from a conclusion context*, whereas the branch needs `b`
  removed from `Q`'s explicit *tail* `Δ₁` with no weight bound — dropping a tail
  formula is strengthening, refuted in general by
  `GbMDLInput.left_tail_trim_false` / `GbMDLInput.right_tail_trim_false`.
* `leftBranch_of_q_closure` / `rightBranch_of_q_closure` — the two retained
  subformula cuts composed (`A`–`Q`–`B` and `A2`–`Q`–`B2`, the
  `rowReduct_R_sImpL_root` pattern): the branches at rank `≤ k` from
  `NoCopy b Q` for `b ∈ sub c`.  Everything else is read off `cutRoot_invariants`
  (`sub a` at all three premises, `sub c` at `A`, `B`, `A2`, `B2`).
* `q_closure_iff_off_sub` — **on the row's data, that hypothesis is *the same
  datum* as the off-`sub a` closure** `∀ b ∈ sub c, b ∉ sub a → NoCopy b Q`
  (`noCopy_Q_of_mem_sub_a` supplies the on-`sub a` part).  So no route through `Q`
  weakens the requirement.

### §4. The branch pair closes the fold at rank `k` on the named shapes

Each theorem composes the branch pair with
`GbMDLEssentialRoot.cutFold_of_sImpL_root_of_branch` (both inner premises at
`→L` at `a`), and the mixed-shape theorems use
`cutFold_of_leftBranch_of_notUses_right` / `cutFold_of_rightBranch_of_notUses_left`:

* `cutFold_of_atom_mem` — `y = atom q` with `atom q ∈ Γ`;
* `cutFold_of_atom_right_mem` — `x = atom p` with `atom p ∈ y :: Δ` (dual);
* `cutFold_of_atom_eq` — `x = y = atom p` (the cut formula is `p → p`);
* `cutFold_of_bot_mem` — `⊥ ∈ Γ`;
* `cutFold_of_sT_bot_mem` — `□⊥ ∈ Γ` (a fifth context shape);
* `cutFold_of_selfImp_mem` — `Δ` contains `atom p → atom p` (no `Q`-closure, no
  `Uses` hypothesis);
* `cutFold_of_leftBranch_of_atom_right`, `..._of_selfImp_right`,
  `..._of_bot_right` — the right branch is fresh, the left branch is given;
* `cutFold_of_rightBranch_of_atom_left`, `..._of_selfImp_left`,
  `..._of_bot_left` — dual;
* `cutFold_of_q_closure` — the composition route's endpoint;
* `cutFold_of_notUses_right_of_bot`, `..._of_atom`, `..._of_selfImp` and
  `cutFold_of_notUses_left_of_bot`, `..._of_atom`, `..._of_selfImp` — the mixed
  shape (`R2` resp. `R1` passive), which is the frontier instance's shape;
* `es_leftBranch_selfImp`, `es_rightBranch_selfImp`, `es_cutFold_selfImp` — the
  frontier instance re-derived through the uniform reflexivity route, with no
  hand-built witness and no `Uses` hypothesis.

### §5. The obstruction audit

* `mem_cons_swap_branch`, `scrk_cut_branches_ge` — **cutting the two branches
  against each other on `c` pays `rank c`**: the mutual cut has cut rank
  `max (max (scrk W1) (scrk W2)) (rank c)`, so the branches at rank `k` do not
  compose at rank `k` unless `rank c ≤ k`.
* `not_leftBranch_distinguished` — the library's rank-zero sequent-level tail
  refutation (`GbMDLDeepUseFold.noCopy_atom0_of_atom1_mem`) applies to the
  branch: with `x = atom 0`, `y = atom 1`, left context consisting of `atom 0`
  and `atom 0 → atom 1`, right context atom-or-`⊥` containing `atom 1` and not
  `atom 0`, **no** rank-zero left branch exists.
* `not_satClS_distinguished` — **but that shape is not a row**: at
  `a = atom 0 → atom 1` the row's rank is `k = 0`, `SatClS` forces
  `NoCopy (atom 0) Q`, and every rank-zero derivation of `Q`'s sequent copies
  `atom 0` (the same lemma).  So the refutation cannot be instantiated at an
  inhabited row.
* `es_offSub_fails` — the frontier instance fails the composition route's
  hypothesis (`esQ` copies `esC` into its `→R` tail, and `esC ∉ sub esA`);
* `es_frontier_selfImp` — yet both branches and the fold hold there at the row's
  rank.  So the composition route's hypothesis is **strictly stronger** than the
  branch obligation and is *not determined* by the row data.

## What remains, exactly

1. **The general branch question is undecided.**  The branch sequents are valid
   and admit cut-free saturated derivations at rank `0` on every inhabited row
   (`leftBranchCore_nil`, `rightBranchCore_nil`,
   `leftBranchCore_nil_iff_sValid`); the branch is exactly that core plus
   `NoCopy` over `sub c` and `sub a` (`leftBranch_content`); and the rank-zero
   sequent-level `NoCopy` refutation available rejects a derivation only in a
   shape that no row inhabits (`not_leftBranch_distinguished` with
   `not_satClS_distinguished`).  No counterexample at an inhabited row is
   constructed here.
2. **Every route through `Q` is exactly the off-`sub a` closure.**  The
   `A`–`Q`–`B` composition is no better than widening `Q`: both need
   `NoCopy b Q` for `b ∈ sub c`, which on the row's data is equivalent to the
   off-`sub a` closure (`leftBranch_of_q_closure`, `rightBranch_of_q_closure`,
   `q_closure_iff_off_sub`).  That datum is not implied by the row: it fails at
   the frontier instance, where the branches nevertheless hold
   (`es_offSub_fails`, `es_frontier_selfImp`).  So the remaining branch content
   is the tail discipline over `sub c \ sub a` at `Q` function of the branch's
   *other* sources, and the context-fresh routes close it only when the contexts
   themselves supply a leaf or a reflexivity implication (§2, §4).
3. **The rank axis is not the obstruction to the branches** (the core is
   cut-free at rank `0`); it is an obstruction to two *compositions*: the
   canonical cut on `a` sits strictly one step above the row's rank
   (`GbMDLCutEssential.scrk_cut_route_eq_of_rank_succ`), and the mutual cut of the
   branches pays `rank c` (`scrk_cut_branches_ge`).
4. **No counterexample.**  No inhabited row is constructed on which a branch
   fails; the only available refutation shape is proved empty of rows.

**Frontier sentence.**  The branch obligations are exactly their derivational
core — validity at the empty component, cut-free and saturated at rank `0` on
every inhabited row (`leftBranchCore_nil_iff_sValid`,
`rightBranchCore_nil`) — plus the two tail-closure groups
(`leftBranch_content`, `rightBranch_content`); the row supplies `sub a` at every
premise and `sub c` at `A`, `B`, `A2`, `B2`, and every construction through `Q`
(the widening and the `A`–`Q`–`B` composition alike) needs exactly the
off-`sub a` closure at `Q` (`q_closure_iff_off_sub`), which is not determined by
the row data (`es_offSub_fails`, while `es_frontier_selfImp` satisfies the
branches and the fold there); the context shapes `⊥ ∈ Γ`, `y = atom q ∈ Γ`, `x = atom p ∈ y :: Δ`,
`□⊥ ∈ Γ`, `x = y = atom p`, and a reflexivity implication in `Δ` close the branch
pair and hence the fold at rank `k` for every component (`cutFold_of_bot_mem`,
`cutFold_of_atom_mem`, `cutFold_of_atom_right_mem`, `cutFold_of_sT_bot_mem`,
`cutFold_of_atom_eq`, `cutFold_of_selfImp_mem`), the last re-deriving the
frontier instance without any `Uses` hypothesis; the available rank-zero `NoCopy` refutation (`not_leftBranch_distinguished`)
refutes the branch at rank `0` in a shape that is not an inhabited row
(`not_satClS_distinguished`), and the rank axis is not the branch's obstruction (only the two compositions pay:
`scrk_cut_branches_ge`), so the general branch question is exactly the tail
discipline over `sub c \ sub a` at `Q`, with no counterexample and no uniform
construction known.

## Build order

1. §1's cores, the content equivalences, the validity lemmas, the rank-zero core
   and the core/validity equivalences.
2. §2's six context-fresh branch constructions.
3. §3's permutation, the two composition theorems.
4. §4's fold theorems (`atom_mem`, `atom_eq`, `bot_mem`, `selfImp_mem`), the six
   one-sided theorems, the six mixed-shape theorems, and the frontier instance.
5. §5's permutation for the mutual cut, its rank bound, the branch refutation,
   the row-emptiness theorem, and the frontier-instance obstructions.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]`; `Classical.choice`
enters only through `GbMDL.completeness` (via
`GbMDLDeepUseFold.sder_cutfree_of_sValid`).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLBranchBuild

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

/-- The derivational core of the left branch: a derivation of `x :: Γ ⊢ y :: c :: Δ`
at cut rank `≤ k`, saturated, avoiding the component.  The branch is this datum
plus the two `NoCopy` closure groups over `sub c` and `sub a`. -/
def LeftBranchCore (S : List Formula) (k : Nat) (Γ Δ : List Formula) (a c : Formula)
    (x y : Formula) : Prop :=
  ∃ W : SDer true (x :: Γ) (y :: c :: Δ), scrk W ≤ k ∧ SatCl W ∧ NoCopyAll S W

/-- The derivational core of the right branch. -/
def RightBranchCore (S : List Formula) (k : Nat) (Γ Δ : List Formula) (a c : Formula)
    (x y : Formula) : Prop :=
  ∃ W : SDer true (x :: c :: Γ) (y :: Δ), scrk W ≤ k ∧ SatCl W ∧ NoCopyAll S W

theorem leftBranch_core {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : LeftBranch S k Γ Δ a c x y) :
    LeftBranchCore S k Γ Δ a c x y := by
  obtain ⟨W, h1, h2, -, -, h3⟩ := h
  exact ⟨W, h1, h2, h3⟩

theorem rightBranch_core {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : RightBranch S k Γ Δ a c x y) :
    RightBranchCore S k Γ Δ a c x y := by
  obtain ⟨W, h1, h2, -, -, h3⟩ := h
  exact ⟨W, h1, h2, h3⟩

/-- **The exact content of the left branch**: its derivational core plus the
two tail-closure groups.  The `sub a` group is the row's own closure, the
`sub c` group is the frontier. -/
theorem leftBranch_content {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} :
    LeftBranch S k Γ Δ a c x y ↔
      ∃ W : SDer true (x :: Γ) (y :: c :: Δ), scrk W ≤ k ∧ SatCl W ∧
        (∀ b ∈ sub c, NoCopy b W) ∧ (∀ b ∈ sub a, NoCopy b W) ∧ NoCopyAll S W := by
  unfold LeftBranch
  exact Iff.rfl

theorem rightBranch_content {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} :
    RightBranch S k Γ Δ a c x y ↔
      ∃ W : SDer true (x :: c :: Γ) (y :: Δ), scrk W ≤ k ∧ SatCl W ∧
        (∀ b ∈ sub c, NoCopy b W) ∧ (∀ b ∈ sub a, NoCopy b W) ∧ NoCopyAll S W := by
  unfold RightBranch
  exact Iff.rfl

theorem sValid_mono {Γ Δ Γ' Δ' : List Formula} (hv : SValid Γ Δ)
    (hΓ : ∀ z ∈ Γ, z ∈ Γ') (hΔ : ∀ z ∈ Δ, z ∈ Δ') : SValid Γ' Δ' := by
  intro n F hF val w0 hΓ'
  obtain ⟨δ, hδ, hδt⟩ := hv n F hF val w0 (fun z hz => hΓ' z (hΓ z hz))
  exact ⟨δ, hΔ δ hδ, hδt⟩

theorem sValid_shortBranch {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ) (hna : a ∉ Δ₁)
    (Q : SDer true (x :: Γ) (y :: Δ₁)) : SValid (x :: Γ) (y :: Δ) := by
  have hΔ₁Δ : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub hna
  refine sValid_mono (SDer.sound Q) (fun z hz => hz) ?_
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem y (hΔ₁Δ z hz)

theorem sValid_leftBranch {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ) (hna : a ∉ Δ₁)
    (Q : SDer true (x :: Γ) (y :: Δ₁)) : SValid (x :: Γ) (y :: c :: Δ) := by
  refine sValid_mono (sValid_shortBranch hsub hna Q) (fun z hz => hz) ?_
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem y (List.mem_cons_of_mem c hz)

theorem sValid_rightBranch {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ) (hna : a ∉ Δ₁)
    (Q : SDer true (x :: Γ) (y :: Δ₁)) : SValid (x :: c :: Γ) (y :: Δ) := by
  refine sValid_mono (sValid_shortBranch hsub hna Q) ?_ (fun z hz => hz)
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)

theorem not_mem_tail_of_row {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2))) : a ∉ Δ₁ := by
  obtain ⟨-, -, -, -, -, -, hsubA, -⟩ := cutRoot_invariants hS
  exact ((noCopy_sImpR_iff (a := a)).mp (hsubA a (self_mem_sub a)).1).1

/-- **The left branch's core is a theorem at rank zero and the empty component.**
The branch sequent is `SValid` (`sValid_leftBranch`), and completeness gives a
cut-free saturated derivation of it.  So the derivational side of the branch is
never the obstruction. -/
theorem leftBranchCore_nil {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS [] (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2))) : LeftBranchCore [] 0 Γ Δ a c x y := by
  have hna := not_mem_tail_of_row (R1 := R1) (R2 := R2) hS
  obtain ⟨W, hscrk, hsat⟩ := sder_cutfree_of_sValid (sValid_leftBranch hsub hna Q)
  exact ⟨W, by omega, hsat, fun z hz => by simp at hz⟩

theorem rightBranchCore_nil {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS [] (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2))) : RightBranchCore [] 0 Γ Δ a c x y := by
  have hna := not_mem_tail_of_row (R1 := R1) (R2 := R2) hS
  obtain ⟨W, hscrk, hsat⟩ := sder_cutfree_of_sValid (sValid_rightBranch hsub hna Q)
  exact ⟨W, by omega, hsat, fun z hz => by simp at hz⟩

/-- **At the empty component and rank zero, the branch core is exactly validity
of the branch sequent.**  Forward: a derivation is sound.  Backward: completeness
gives a cut-free, saturated derivation (`sder_cutfree_of_sValid`).  So the
derivational core is a *semantic* notion; the branch obligation adds precisely
the two tail-closure groups to it. -/
theorem leftBranchCore_nil_iff_sValid {Γ Δ : List Formula} {a c x y : Formula} :
    LeftBranchCore [] 0 Γ Δ a c x y ↔ SValid (x :: Γ) (y :: c :: Δ) := by
  constructor
  · rintro ⟨W, -, -, -⟩
    exact SDer.sound W
  · intro h
    obtain ⟨W, hscrk, hsat⟩ := sder_cutfree_of_sValid h
    exact ⟨W, by omega, hsat, fun z hz => by simp at hz⟩

/-- The dual equivalence for the right branch. -/
theorem rightBranchCore_nil_iff_sValid {Γ Δ : List Formula} {a c x y : Formula} :
    RightBranchCore [] 0 Γ Δ a c x y ↔ SValid (x :: c :: Γ) (y :: Δ) := by
  constructor
  · rintro ⟨W, -, -, -⟩
    exact SDer.sound W
  · intro h
    obtain ⟨W, hscrk, hsat⟩ := sder_cutfree_of_sValid h
    exact ⟨W, by omega, hsat, fun z hz => by simp at hz⟩

/-! ## 2. Construction from the contexts: initial sequents, `⊥`, reflexivity -/

/-- **The left branch from an initial sequent.**  If `y` is the atom `q` and `q`
occurs in the branch's left context `x :: Γ`, the branch sequent is initial: the
witness is `ax`, whose explicit tails are empty, so every `NoCopy` group and
every component is trivially carried. -/
theorem leftBranch_of_ax {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {q : Nat} (hy : y = Formula.atom q)
    (hq : Formula.atom q ∈ x :: Γ) : LeftBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.ax (p := q) hq List.mem_cons_self, by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **The right branch from an initial sequent.** -/
theorem rightBranch_of_ax {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {q : Nat} (hy : y = Formula.atom q)
    (hq : Formula.atom q ∈ x :: c :: Γ) : RightBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.ax (p := q) hq List.mem_cons_self, by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **The left branch from `⊥` in its left context** (`⊥L` ignores its right
context and has no explicit tail). -/
theorem leftBranch_of_botL {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (hb : Formula.bot ∈ x :: Γ) :
    LeftBranch S k Γ Δ a c x y :=
  ⟨SDer.botL hb, by simp, by simp [SatCl], fun b _ => by simp [NoCopy],
    fun b _ => by simp [NoCopy], fun b _ => by simp [NoCopy]⟩

/-- **The right branch from `⊥` in its left context.** -/
theorem rightBranch_of_botL {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (hb : Formula.bot ∈ x :: c :: Γ) :
    RightBranch S k Γ Δ a c x y :=
  ⟨SDer.botL hb, by simp, by simp [SatCl], fun b _ => by simp [NoCopy],
    fun b _ => by simp [NoCopy], fun b _ => by simp [NoCopy]⟩

/-- **The left branch from a reflexivity implication in its right context.**
`→R` at `p → p` over the initial sequent `p ⊢ p`; the `→R` node's explicit tail is
empty. -/
theorem leftBranch_of_selfImp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hp : Formula.imp (Formula.atom p) (Formula.atom p) ∈ c :: Δ) :
    LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sImpR (x := Formula.atom p) (y := Formula.atom p)
    (Γ := x :: Γ) (Δ := y :: c :: Δ) (Δ₁ := [])
    (List.mem_cons_of_mem y hp) (by simp)
    (SDer.ax (p := p) List.mem_cons_self List.mem_cons_self),
    by simp, by simp [SatCl], ?_, ?_, ?_⟩
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **The right branch from a reflexivity implication in its right context.** -/
theorem rightBranch_of_selfImp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hp : Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ) :
    RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sImpR (x := Formula.atom p) (y := Formula.atom p)
    (Γ := x :: c :: Γ) (Δ := y :: Δ) (Δ₁ := [])
    (List.mem_cons_of_mem y hp) (by simp)
    (SDer.ax (p := p) List.mem_cons_self List.mem_cons_self),
    by simp, by simp [SatCl], ?_, ?_, ?_⟩
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-! ## 3. The route through `Q`: the two subformula cuts composed -/

/-- The membership permutation `A ++ (y :: B) ~ y :: (A ++ B)`. -/
theorem mem_append_cons_cons {A B : List Formula} {y : Formula} (z : Formula) :
    (z ∈ A ++ (y :: B)) ↔ (z ∈ y :: (A ++ B)) := by
  simp only [List.mem_append, List.mem_cons]
  constructor
  · intro h
    rcases h with h | rfl | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  · intro h
    rcases h with rfl | h | h
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-- **The left branch by composing `A`, `Q`, `B`**: the reduct
`cut (A widened to Γ) (cut (Q widened, then permuted) (B widened to Γ ++ Γ))`,
i.e. two retained subformula cuts on `x` and `y` at rank `≤ k`
(`rowReduct_R_sImpL_root`'s pattern).  Its closure demands are exactly
`NoCopy b Q` for `b ∈ sub c`: `A`, `B` supply the `sub c` and `sub a` groups by
the row, `Q` supplies `sub a` by `noCopy_Q_of_mem_sub_a`. -/
theorem leftBranch_of_q_closure {S : List Formula} {k : Nat}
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
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    LeftBranch S k Γ Δ a c x y := by
  obtain ⟨hclL, hclR1, -, hnL, hnR1, -, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hQk : scrk Q ≤ k := by simpa using hL
  have hR1k : scrk (SDer.sImpL hm₁ hsub₁ A B) ≤ k := by
    have h := hR; rw [scrk_sCut] at h; omega
  have hAk : scrk A ≤ k := by
    have h := hR1k; rw [scrk_sImpL] at h; omega
  have hBk : scrk B ≤ k := by
    have h := hR1k; rw [scrk_sImpL] at h; omega
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ ha hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ ha hrank
  have hnaΓ₁ : a ∉ Γ₁ := ((noCopy_sImpL_iff (a := a)).mp
    ((hsubA a (self_mem_sub a)).2.1)).1
  have hΓ₁Γ : ∀ z ∈ Γ₁, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub₁ hnaΓ₁
  have hΔ₁Δ : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub
    (not_mem_tail_of_row (R1 := SDer.sImpL hm₁ hsub₁ A B) (R2 := R2) hS)
  have hAcl : SatCl A := ((satCl_sImpL).mp hclR1).1
  have hBcl : SatCl B := ((satCl_sImpL).mp hclR1).2
  have hQcl : SatCl Q := (satCl_sImpR).mp hclL
  have hnA : NoCopyAll S A :=
    fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnR1 z hz)).2.1
  have hnB : NoCopyAll S B :=
    fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnR1 z hz)).2.2
  have hnQ : NoCopyAll S Q :=
    fun z hz => ((noCopy_sImpR_iff (a := z)).mp (hnL z hz)).2
  let A' : SDer true Γ (x :: c :: Δ) := SDer.mono A hΓ₁Γ (fun z hz => hz)
  let V1 : SDer true (Γ ++ Γ) ((c :: Δ) ++ (y :: Δ₁)) := SDer.merge A' Q
  let V1' : SDer true (Γ ++ Γ) (y :: ((c :: Δ) ++ Δ₁)) :=
    SDer.congr V1 (fun z => Iff.rfl) (fun z => mem_append_cons_cons z)
  have hΓ₂ : ∀ z ∈ y :: Γ₁, z ∈ y :: (Γ ++ Γ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_append_left _ (hΓ₁Γ z hz))
  let B' : SDer true (y :: (Γ ++ Γ)) (c :: Δ) := SDer.mono B hΓ₂ (fun z hz => hz)
  let V2 : SDer true ((Γ ++ Γ) ++ (Γ ++ Γ)) (((c :: Δ) ++ Δ₁) ++ (c :: Δ)) :=
    SDer.merge V1' B'
  have hLctx : ∀ z ∈ (Γ ++ Γ) ++ (Γ ++ Γ), z ∈ x :: Γ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz <;>
      rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_cons_of_mem x hz
    · exact List.mem_cons_of_mem x hz
    · exact List.mem_cons_of_mem x hz
    · exact List.mem_cons_of_mem x hz
  have hRctx : ∀ z ∈ ((c :: Δ) ++ Δ₁) ++ (c :: Δ), z ∈ y :: c :: Δ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_cons_of_mem y hz
      · exact List.mem_cons_of_mem y (List.mem_cons_of_mem c (hΔ₁Δ z hz))
    · exact List.mem_cons_of_mem y hz
  let W : SDer true (x :: Γ) (y :: c :: Δ) := SDer.mono V2 hLctx hRctx
  have hV1k : scrk V1 ≤ k := by
    have h : scrk V1 = max (max (scrk A) (scrk Q)) (rank x) := by
      simp only [V1, scrk_merge, A', scrk_mono]
    omega
  have hV1'k : scrk V1' ≤ k := by
    have h : scrk V1' = scrk V1 := by simp only [V1', scrk_congr]
    omega
  have hBk' : scrk B' ≤ k := by
    have h : scrk B' = scrk B := by simp only [B', scrk_mono]
    omega
  have hV2k : scrk V2 ≤ k := by
    have h : scrk V2 = max (max (scrk V1') (scrk B')) (rank y) := scrk_merge V1' B'
    omega
  have hWk : scrk W ≤ k := by
    have h : scrk W = scrk V2 := by simp only [W, scrk_mono]
    omega
  have hV1cl : SatCl V1 := by
    refine (satCl_merge_iff A' Q).mpr ⟨?_, ?_, hQcl⟩
    · intro b hb
      have hbA : b ∈ sub a := by rw [ha]; exact sub_imp_left hb
      exact ⟨(noCopy_mono_iff (a := b) A hΓ₁Γ (fun z hz => hz)).mpr
          ((noCopy_sImpL_iff (a := b)).mp ((hsubA b hbA).2.1) |>.2.1),
        ((noCopy_sImpR_iff (a := b)).mp ((hsubA b hbA).1)).2⟩
    · exact (satCl_mono_iff A hΓ₁Γ (fun z hz => hz)).mpr hAcl
  have hV1'cl : SatCl V1' :=
    (satCl_congr_iff V1 (fun z => Iff.rfl) (fun z => mem_append_cons_cons z)).mpr hV1cl
  have hncV2 : ∀ (b : Formula), NoCopy b A → NoCopy b Q → NoCopy b B → NoCopy b V2 := by
    intro b hbA hbQ hbB
    have hA' : NoCopy b A' :=
      (noCopy_mono_iff (a := b) A hΓ₁Γ (fun z hz => hz)).mpr hbA
    have hV1b : NoCopy b V1 := (noCopy_merge_iff A' Q).mpr ⟨hA', hbQ⟩
    have hV1'b : NoCopy b V1' :=
      (noCopy_congr_iff V1 (fun z => Iff.rfl) (fun z => mem_append_cons_cons z)).mpr hV1b
    have hB'b : NoCopy b B' :=
      (noCopy_mono_iff (a := b) B hΓ₂ (fun z hz => hz)).mpr hbB
    exact (noCopy_merge_iff V1' B').mpr ⟨hV1'b, hB'b⟩
  have hV2cl : SatCl V2 := by
    refine (satCl_merge_iff V1' B').mpr ⟨?_, hV1'cl, ?_⟩
    · intro b hb
      have hbA : b ∈ sub a := by rw [ha]; exact sub_imp_right hb
      have hn1 := (hsubA b hbA).2.1
      exact ⟨(noCopy_congr_iff V1 (fun z => Iff.rfl)
          (fun z => mem_append_cons_cons z)).mpr
          ((noCopy_merge_iff A' Q).mpr
            ⟨(noCopy_mono_iff (a := b) A hΓ₁Γ (fun z hz => hz)).mpr
                ((noCopy_sImpL_iff (a := b)).mp hn1).2.1,
              ((noCopy_sImpR_iff (a := b)).mp ((hsubA b hbA).1)).2⟩),
        (noCopy_mono_iff (a := b) B hΓ₂ (fun z hz => hz)).mpr
          ((noCopy_sImpL_iff (a := b)).mp hn1).2.2⟩
    · exact (satCl_mono_iff B hΓ₂ (fun z hz => hz)).mpr hBcl
  refine ⟨W, hWk, (satCl_mono_iff V2 hLctx hRctx).mpr hV2cl, ?_, ?_, ?_⟩
  · intro b hb
    have hbR1 := hsubC b hb
    exact (noCopy_mono_iff (a := b) V2 hLctx hRctx).mpr (hncV2 b
      ((noCopy_sImpL_iff (a := b)).mp hbR1.1 |>.2.1)
      (hq b hb)
      ((noCopy_sImpL_iff (a := b)).mp hbR1.1 |>.2.2))
  · intro b hb
    have hb1 := (hsubA b hb).1
    have hb2 := (hsubA b hb).2.1
    exact (noCopy_mono_iff (a := b) V2 hLctx hRctx).mpr (hncV2 b
      ((noCopy_sImpL_iff (a := b)).mp hb2 |>.2.1)
      ((noCopy_sImpR_iff (a := b)).mp hb1 |>.2)
      ((noCopy_sImpL_iff (a := b)).mp hb2 |>.2.2))
  · refine (noCopyAll_mono_iff V2 hLctx hRctx).mpr ?_
    refine (noCopyAll_merge_iff V1' B').mpr ⟨?_, ?_⟩
    · refine (noCopyAll_congr_iff V1 (fun z => Iff.rfl)
        (fun z => mem_append_cons_cons z)).mpr ?_
      exact (noCopyAll_merge_iff A' Q).mpr
        ⟨(noCopyAll_mono_iff A hΓ₁Γ (fun z hz => hz)).mpr hnA, hnQ⟩
    · exact (noCopyAll_mono_iff B hΓ₂ (fun z hz => hz)).mpr hnB

/-- **The right branch by composing `A2`, `Q`, `B2`** (dual).  The retained
subformula cuts are again on `x` and `y`; the closure demands are
`NoCopy b Q` for `b ∈ sub c` (and the row's own `sub a` data). -/
theorem rightBranch_of_q_closure {S : List Formula} {k : Nat}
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
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    RightBranch S k Γ Δ a c x y := by
  obtain ⟨hclL, -, hclR2, hnL, -, hnR2, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hQk : scrk Q ≤ k := by simpa using hL
  have hR2k : scrk (SDer.sImpL hm₂ hsub₂ A2 B2) ≤ k := by
    have h := hR; rw [scrk_sCut] at h; omega
  have hA2k : scrk A2 ≤ k := by
    have h := hR2k; rw [scrk_sImpL] at h; omega
  have hB2k : scrk B2 ≤ k := by
    have h := hR2k; rw [scrk_sImpL] at h; omega
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ ha hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ ha hrank
  have hnaΓ₂ : a ∉ Γ₂ := ((noCopy_sImpL_iff (a := a)).mp
    ((hsubA a (self_mem_sub a)).2.2)).1
  have hΓ₂ : ∀ z ∈ Γ₂, z ∈ c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp (hsub₂ z hz) with heq | hz'
    · exact heq.symm ▸ List.mem_cons_self
    · rcases List.mem_cons.mp hz' with heq | hz''
      · exact absurd (heq ▸ hz) hnaΓ₂
      · exact List.mem_cons_of_mem c hz''
  have hΔ₁Δ : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub
    (not_mem_tail_of_row (R1 := R1) (R2 := SDer.sImpL hm₂ hsub₂ A2 B2) hS)
  have hA2cl : SatCl A2 := ((satCl_sImpL).mp hclR2).1
  have hB2cl : SatCl B2 := ((satCl_sImpL).mp hclR2).2
  have hQcl : SatCl Q := (satCl_sImpR).mp hclL
  have hnA2 : NoCopyAll S A2 :=
    fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnR2 z hz)).2.1
  have hnB2 : NoCopyAll S B2 :=
    fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnR2 z hz)).2.2
  have hnQ : NoCopyAll S Q :=
    fun z hz => ((noCopy_sImpR_iff (a := z)).mp (hnL z hz)).2
  let A2' : SDer true (c :: Γ) (x :: Δ) := SDer.mono A2 hΓ₂ (fun z hz => hz)
  let V1 : SDer true ((c :: Γ) ++ Γ) (Δ ++ (y :: Δ₁)) := SDer.merge A2' Q
  let V1' : SDer true ((c :: Γ) ++ Γ) (y :: (Δ ++ Δ₁)) :=
    SDer.congr V1 (fun z => Iff.rfl) (fun z => mem_append_cons_cons z)
  have hΓ₂' : ∀ z ∈ y :: Γ₂, z ∈ y :: ((c :: Γ) ++ Γ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_append_left _ (hΓ₂ z hz))
  let B2' : SDer true (y :: ((c :: Γ) ++ Γ)) Δ := SDer.mono B2 hΓ₂' (fun z hz => hz)
  let V2 : SDer true (((c :: Γ) ++ Γ) ++ ((c :: Γ) ++ Γ)) ((Δ ++ Δ₁) ++ Δ) :=
    SDer.merge V1' B2'
  have hLctx : ∀ z ∈ ((c :: Γ) ++ Γ) ++ ((c :: Γ) ++ Γ), z ∈ x :: c :: Γ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz <;>
      rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_cons_of_mem x hz
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)
    · exact List.mem_cons_of_mem x hz
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)
  have hRctx : ∀ z ∈ (Δ ++ Δ₁) ++ Δ, z ∈ y :: Δ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_cons_of_mem y hz
      · exact List.mem_cons_of_mem y (hΔ₁Δ z hz)
    · exact List.mem_cons_of_mem y hz
  let W : SDer true (x :: c :: Γ) (y :: Δ) := SDer.mono V2 hLctx hRctx
  have hV1k : scrk V1 ≤ k := by
    have h : scrk V1 = max (max (scrk A2) (scrk Q)) (rank x) := by
      simp only [V1, scrk_merge, A2', scrk_mono]
    omega
  have hV1'k : scrk V1' ≤ k := by
    have h : scrk V1' = scrk V1 := by simp only [V1', scrk_congr]
    omega
  have hB2k' : scrk B2' ≤ k := by
    have h : scrk B2' = scrk B2 := by simp only [B2', scrk_mono]
    omega
  have hV2k : scrk V2 ≤ k := by
    have h : scrk V2 = max (max (scrk V1') (scrk B2')) (rank y) := scrk_merge V1' B2'
    omega
  have hWk : scrk W ≤ k := by
    have h : scrk W = scrk V2 := by simp only [W, scrk_mono]
    omega
  have hV1cl : SatCl V1 := by
    refine (satCl_merge_iff A2' Q).mpr ⟨?_, ?_, hQcl⟩
    · intro b hb
      have hbA : b ∈ sub a := by rw [ha]; exact sub_imp_left hb
      exact ⟨(noCopy_mono_iff (a := b) A2 hΓ₂ (fun z hz => hz)).mpr
          ((noCopy_sImpL_iff (a := b)).mp ((hsubA b hbA).2.2) |>.2.1),
        ((noCopy_sImpR_iff (a := b)).mp ((hsubA b hbA).1)).2⟩
    · exact (satCl_mono_iff A2 hΓ₂ (fun z hz => hz)).mpr hA2cl
  have hV1'cl : SatCl V1' :=
    (satCl_congr_iff V1 (fun z => Iff.rfl) (fun z => mem_append_cons_cons z)).mpr hV1cl
  have hncV2 : ∀ (b : Formula), NoCopy b A2 → NoCopy b Q → NoCopy b B2 → NoCopy b V2 := by
    intro b hbA hbQ hbB
    have hA2' : NoCopy b A2' :=
      (noCopy_mono_iff (a := b) A2 hΓ₂ (fun z hz => hz)).mpr hbA
    have hV1b : NoCopy b V1 := (noCopy_merge_iff A2' Q).mpr ⟨hA2', hbQ⟩
    have hV1'b : NoCopy b V1' :=
      (noCopy_congr_iff V1 (fun z => Iff.rfl) (fun z => mem_append_cons_cons z)).mpr hV1b
    have hB2'b : NoCopy b B2' :=
      (noCopy_mono_iff (a := b) B2 hΓ₂' (fun z hz => hz)).mpr hbB
    exact (noCopy_merge_iff V1' B2').mpr ⟨hV1'b, hB2'b⟩
  have hV2cl : SatCl V2 := by
    refine (satCl_merge_iff V1' B2').mpr ⟨?_, hV1'cl, ?_⟩
    · intro b hb
      have hbA : b ∈ sub a := by rw [ha]; exact sub_imp_right hb
      have hn2 := (hsubA b hbA).2.2
      exact ⟨(noCopy_congr_iff V1 (fun z => Iff.rfl)
          (fun z => mem_append_cons_cons z)).mpr
          ((noCopy_merge_iff A2' Q).mpr
            ⟨(noCopy_mono_iff (a := b) A2 hΓ₂ (fun z hz => hz)).mpr
                ((noCopy_sImpL_iff (a := b)).mp hn2).2.1,
              ((noCopy_sImpR_iff (a := b)).mp ((hsubA b hbA).1)).2⟩),
        (noCopy_mono_iff (a := b) B2 hΓ₂' (fun z hz => hz)).mpr
          ((noCopy_sImpL_iff (a := b)).mp hn2).2.2⟩
    · exact (satCl_mono_iff B2 hΓ₂' (fun z hz => hz)).mpr hB2cl
  refine ⟨W, hWk, (satCl_mono_iff V2 hLctx hRctx).mpr hV2cl, ?_, ?_, ?_⟩
  · intro b hb
    have hbR2 := (hsubC b hb).2
    exact (noCopy_mono_iff (a := b) V2 hLctx hRctx).mpr (hncV2 b
      ((noCopy_sImpL_iff (a := b)).mp hbR2 |>.2.1)
      (hq b hb)
      ((noCopy_sImpL_iff (a := b)).mp hbR2 |>.2.2))
  · intro b hb
    have hb1 := (hsubA b hb).1
    have hb2 := (hsubA b hb).2.2
    exact (noCopy_mono_iff (a := b) V2 hLctx hRctx).mpr (hncV2 b
      ((noCopy_sImpL_iff (a := b)).mp hb2 |>.2.1)
      ((noCopy_sImpR_iff (a := b)).mp hb1 |>.2)
      ((noCopy_sImpL_iff (a := b)).mp hb2 |>.2.2))
  · refine (noCopyAll_mono_iff V2 hLctx hRctx).mpr ?_
    refine (noCopyAll_merge_iff V1' B2').mpr ⟨?_, ?_⟩
    · refine (noCopyAll_congr_iff V1 (fun z => Iff.rfl)
        (fun z => mem_append_cons_cons z)).mpr ?_
      exact (noCopyAll_merge_iff A2' Q).mpr
        ⟨(noCopyAll_mono_iff A2 hΓ₂ (fun z hz => hz)).mpr hnA2, hnQ⟩
    · exact (noCopyAll_mono_iff B2 hΓ₂' (fun z hz => hz)).mpr hnB2

/-! ## 4. The composed fold theorems: the branch pair closes the row shape -/

/-- **The fold at rank `k` when `y` is an atom of the left context.**  Both
branches are initial sequents with empty tails, so the row's fold holds for
every component. -/
theorem cutFold_of_atom_mem {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {q : Nat}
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
    (hrank : rank a = k + 1) (hy : y = Formula.atom q)
    (hq : Formula.atom q ∈ Γ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_ax hy (List.mem_cons_of_mem x hq))
    (rightBranch_of_ax hy (List.mem_cons_of_mem x (List.mem_cons_of_mem c hq)))

/-- **The fold at rank `k` when `x = y = atom p`**: the cut formula is the
reflexive `p → p`, and both branches are the initial sequent on `p`. -/
theorem cutFold_of_atom_eq {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {p : Nat}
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
    (hrank : rank a = k + 1) (hx : x = Formula.atom p) (hy : y = Formula.atom p) :
    CutFold S k Γ Δ c := by
  refine cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank ?_ ?_
  · refine leftBranch_of_ax hy ?_
    rw [hx]; exact List.mem_cons_self
  · refine rightBranch_of_ax hy ?_
    rw [hx]; exact List.mem_cons_self

/-- **The fold at rank `k` when `⊥` is in `Γ`**: both branches are `⊥L`. -/
theorem cutFold_of_bot_mem {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hb : Formula.bot ∈ Γ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_botL (List.mem_cons_of_mem x hb))
    (rightBranch_of_botL (List.mem_cons_of_mem x (List.mem_cons_of_mem c hb)))

/-- **The fold at rank `k` when `Δ` contains a reflexivity implication.**  Both
branches re-fire `→R` at `p → p` over the initial sequent `p ⊢ p` with empty
tails; no closure hypothesis on `Q` is consumed. -/
theorem cutFold_of_selfImp_mem {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {p : Nat}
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
    (hp : Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_selfImp (k := k) (List.mem_cons_of_mem c hp))
    (rightBranch_of_selfImp (k := k) hp)

/-- **The fold at rank `k` from the composition route**: the literal `Q`-tail
closure (over all of `sub c`, not only off `sub a`) yields the fold.  The proof
composes the two retained subformula cuts of §3; by
`q_closure_iff_off_sub` this hypothesis is the same datum as the off-`sub a`
closure. -/
theorem cutFold_of_q_closure {S : List Formula} {k : Nat}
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
    (hq : ∀ b ∈ sub c, NoCopy b Q) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_q_closure ha hm hsub Q hm₁ hsub₁ A B
      (SDer.sImpL hm₂ hsub₂ A2 B2) hS hL hR hrank hq)
    (rightBranch_of_q_closure ha hm hsub Q (SDer.sImpL hm₁ hsub₁ A B)
      hm₂ hsub₂ A2 B2 hS hL hR hrank hq)

/-! ### One fresh branch suffices -/

/-- The fold from a given left branch when the right branch is initial. -/
theorem cutFold_of_leftBranch_of_atom_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {q : Nat}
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
    (hrank : rank a = k + 1) (hbrL : LeftBranch S k Γ Δ a c x y)
    (hy : y = Formula.atom q) (hq : Formula.atom q ∈ Γ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank hbrL
    (rightBranch_of_ax hy (List.mem_cons_of_mem x (List.mem_cons_of_mem c hq)))

/-- The fold from a given left branch when the right branch re-fires a
reflexivity implication of `Δ`. -/
theorem cutFold_of_leftBranch_of_selfImp_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {p : Nat}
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
    (hrank : rank a = k + 1) (hbrL : LeftBranch S k Γ Δ a c x y)
    (hp : Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank hbrL (rightBranch_of_selfImp (k := k) hp)

/-- The fold from a given left branch when the right branch is `⊥L`. -/
theorem cutFold_of_leftBranch_of_bot_right {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hbrL : LeftBranch S k Γ Δ a c x y)
    (hb : Formula.bot ∈ x :: c :: Γ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank hbrL (rightBranch_of_botL hb)

/-- The fold from a given right branch when the left branch is initial. -/
theorem cutFold_of_rightBranch_of_atom_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {q : Nat}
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
    (hrank : rank a = k + 1) (hbrR : RightBranch S k Γ Δ a c x y)
    (hy : y = Formula.atom q) (hq : Formula.atom q ∈ x :: Γ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_ax hy hq) hbrR

/-- The fold from a given right branch when the left branch re-fires a
reflexivity implication of `c :: Δ`. -/
theorem cutFold_of_rightBranch_of_selfImp_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {p : Nat}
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
    (hrank : rank a = k + 1) (hbrR : RightBranch S k Γ Δ a c x y)
    (hp : Formula.imp (Formula.atom p) (Formula.atom p) ∈ c :: Δ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_selfImp (k := k) hp) hbrR

/-- The fold from a given right branch when the left branch is `⊥L`. -/
theorem cutFold_of_rightBranch_of_bot_left {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hbrR : RightBranch S k Γ Δ a c x y)
    (hb : Formula.bot ∈ x :: Γ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_botL hb) hbrR

/-! ### The mixed shape: one inner premise at `→L`, the other passive -/

/-- The mixed row closes at rank `k` when `⊥ ∈ x :: Γ` (`→L` premise used, the
other passive). -/
theorem cutFold_of_notUses_right_of_bot {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hb : Formula.bot ∈ x :: Γ)
    (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_botL hb) hnot

/-- The mixed row closes at rank `k` when `y` is an atom of `x :: Γ`. -/
theorem cutFold_of_notUses_right_of_atom {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula} {q : Nat}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1) (hy : y = Formula.atom q)
    (hq : Formula.atom q ∈ x :: Γ) (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_ax hy hq) hnot

/-- The mixed row closes at rank `k` when `c :: Δ` contains a reflexivity
implication.  This is the frontier instance's shape, uniformly. -/
theorem cutFold_of_notUses_right_of_selfImp {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula} {p : Nat}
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
    (hp : Formula.imp (Formula.atom p) (Formula.atom p) ∈ c :: Δ)
    (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_selfImp (k := k) hp) hnot

/-- Dual mixed row: the right inner premise at `→L`, `⊥ ∈ x :: c :: Γ`. -/
theorem cutFold_of_notUses_left_of_bot {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hb : Formula.bot ∈ x :: c :: Γ)
    (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hR hrank
    (rightBranch_of_botL hb) hnot

/-- Dual mixed row: the right inner premise at `→L`, `y` an atom of
`x :: c :: Γ`. -/
theorem cutFold_of_notUses_left_of_atom {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula} {q : Nat}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1) (hy : y = Formula.atom q)
    (hq : Formula.atom q ∈ x :: c :: Γ) (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hR hrank
    (rightBranch_of_ax hy hq) hnot

/-- Dual mixed row: the right inner premise at `→L`, `Δ` contains a reflexivity
implication. -/
theorem cutFold_of_notUses_left_of_selfImp {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula} {p : Nat}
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
    (hp : Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ)
    (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hR hrank
    (rightBranch_of_selfImp (k := k) hp) hnot

/-! ### The frontier instance through the uniform route -/

/-- The frontier instance's reflexivity principal `P = atom 2 → atom 2` lies in
`esΔ`. -/
theorem esP_mem : Formula.imp (Formula.atom 2) (Formula.atom 2) ∈ esΔ := by
  simp [esΔ, esP]

/-- **The frontier instance's left branch through the uniformity**, not the
hand-built `esW1`. -/
theorem es_leftBranch_selfImp : LeftBranch [] 1 esΓ esΔ esA esC esX esY :=
  leftBranch_of_selfImp (S := []) (k := 1) (Γ := esΓ) (Δ := esΔ) (a := esA)
    (c := esC) (x := esX) (y := esY) (p := 2) (by simp [esP, esC, esΔ])

/-- **The frontier instance's right branch through the uniformity.** -/
theorem es_rightBranch_selfImp : RightBranch [] 1 esΓ esΔ esA esC esX esY :=
  rightBranch_of_selfImp (S := []) (k := 1) (Γ := esΓ) (Δ := esΔ) (a := esA)
    (c := esC) (x := esX) (y := esY) (p := 2) esP_mem

/-- **The frontier instance's fold at the row's rank `= 1`, with no `Uses`
hypothesis and no hand-built closure.**  The inner right premise is passive
(`es_notUses_R2`), and the left branch is the uniform reflexivity route. -/
theorem es_cutFold_selfImp : CutFold [] 1 esΓ esΔ esC :=
  cutFold_of_notUses_right_of_selfImp
    (ha := rfl) (hm := by simp [esA, esΔ])
    (hsub := by simp [esA, esΔ, esΔ₁, esP])
    (Q := esQ) (hm₁ := by simp [esA]) (hsub₁ := by simp)
    (A := esR1Q1) (B := esR1Q2) (R2 := esR2)
    (hS := es_satClS)
    (hR := by show scrk esR ≤ 1; rw [es_scrk_R]; omega)
    (hrank := es_rank) (p := 2)
    (hp := by simp [esP, esC, esΔ])
    (hnot := es_notUses_R2)

/-! ## 5. The obstruction audit: what the routes pay, and what no row can witness -/

/-- A context permutation lemma for the mutual cut of the two branches. -/
theorem mem_cons_swap_branch {a b : Formula} {L : List Formula} (z : Formula) :
    (z ∈ a :: b :: L) ↔ (z ∈ b :: a :: L) := by
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | hz)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hz)
  · rintro (rfl | rfl | hz)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hz)

/-- **The composition route's hypothesis is exactly the off-`sub a` closure.**
On the row's data, `NoCopy b Q` for all `b ∈ sub c` is *the same datum* as the
off-`sub a` closure: the `sub a` part is supplied by the row
(`noCopy_Q_of_mem_sub_a`).  So no construction through `Q` can weaken it, and
§5's frontier instance shows the datum is not implied by the row. -/
theorem q_closure_iff_off_sub {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2))) :
    (∀ b ∈ sub c, NoCopy b Q) ↔ (∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) := by
  constructor
  · intro h b hb _
    exact h b hb
  · intro h b hb
    by_cases hba : b ∈ sub a
    · exact noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hba
    · exact h b hb hba

/-- **The mutual cut of the two branches pays `rank c`.**  Cutting the left
branch against the right branch on `c` produces `x :: Γ ⊢ y :: Δ` at cut rank
`max (max (scrk W1) (scrk W2)) (rank c)`, so the composition is at the row's rank
`k` only if `rank c ≤ k`.  The two branches at rank `k` do not compose there in
general. -/
theorem scrk_cut_branches_ge {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (W1 : SDer true (x :: Γ) (y :: c :: Δ))
    (W2 : SDer true (x :: c :: Γ) (y :: Δ)) :
    rank c ≤ scrk (SDer.sCut rfl
      (SDer.congr W1 (fun z => Iff.rfl) (fun z => mem_cons_swap_branch z))
      (SDer.congr W2 (fun z => mem_cons_swap_branch z) (fun z => Iff.rfl))) := by
  rw [scrk_sCut]
  omega

/-- **The kernel-checked `NoCopy` refutation at rank zero, on the branch
sequent.**  If `x` is the atom `0`, `y` the atom `1`, the left context consists of
`atom 0` and `atom 0 → atom 1`, and the right context is atom-or-`⊥` with `atom 1`
in it and `atom 0` out, then *every* rank-zero derivation copies `atom 0` into
some explicit tail.  Since `atom 0` is a subformula of `a = atom 0 → atom 1`, no
left branch at rank `0` exists in that shape. -/
theorem not_leftBranch_distinguished {S : List Formula} {Γ Δ : List Formula}
    {c : Formula}
    (hΓ : ∀ z ∈ Formula.atom 0 :: Γ,
      z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1))
    (hΔ : ∀ z ∈ Formula.atom 1 :: c :: Δ,
      (∃ p, z = Formula.atom p) ∨ z = Formula.bot)
    (h0 : Formula.atom 0 ∉ Formula.atom 1 :: c :: Δ) :
    ¬ LeftBranch S 0 Γ Δ (Formula.imp (Formula.atom 0) (Formula.atom 1)) c
      (Formula.atom 0) (Formula.atom 1) := by
  intro h
  obtain ⟨W, hk, -, -, hna, -⟩ := h
  have hk0 : scrk W = 0 := by omega
  have hmem : Formula.atom 0 ∈ sub (Formula.imp (Formula.atom 0) (Formula.atom 1)) := by
    simp [sub]
  exact (noCopy_atom0_of_atom1_mem W hΓ hΔ hk0 List.mem_cons_self h0) (hna _ hmem)

/-- **The obstruction shape is not a row.**  At `a = atom 0 → atom 1` (where the
row's rank is `k = 0`), if the `→R` premise's left context `atom 0 :: Γ` consists
of `atom 0` and `atom 0 → atom 1`, and `Δ` is atom-or-`⊥` without `atom 0`, then
`SatClS` is *impossible*: the row's own `sub a` closure forces `NoCopy (atom 0) Q`,
and every rank-zero derivation of `Q`'s sequent copies `atom 0`.  Hence the known
`NoCopy` refutation cannot be realized as an inhabited row. -/
theorem not_satClS_distinguished {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {c : Formula}
    (hΓ : ∀ z ∈ Γ, z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1))
    (hΔ : ∀ z ∈ Δ, (∃ p, z = Formula.atom p) ∨ z = Formula.bot)
    (hΔ0 : Formula.atom 0 ∉ Δ)
    (hm : Formula.imp (Formula.atom 0) (Formula.atom 1)
      ∈ Formula.imp (Formula.atom 0) (Formula.atom 1) :: Δ)
    (hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp (Formula.atom 0) (Formula.atom 1) :: Δ)
    (Q : SDer true (Formula.atom 0 :: Γ) (Formula.atom 1 :: Δ₁))
    (R1 : SDer true (Formula.imp (Formula.atom 0) (Formula.atom 1) :: Γ) (c :: Δ))
    (R2 : SDer true (c :: Formula.imp (Formula.atom 0) (Formula.atom 1) :: Γ) Δ)
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q) (SDer.sCut rfl R1 R2)))
    (hrank : rank (Formula.imp (Formula.atom 0) (Formula.atom 1)) = k + 1) :
    False := by
  have hnaΔ₁ : Formula.imp (Formula.atom 0) (Formula.atom 1) ∉ Δ₁ :=
    not_mem_tail_of_row (R1 := R1) (R2 := R2) hS
  have hΔ₁Δ : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub hnaΔ₁
  have hΔ₁ : ∀ z ∈ Δ₁, (∃ p, z = Formula.atom p) ∨ z = Formula.bot :=
    fun z hz => hΔ z (hΔ₁Δ z hz)
  obtain ⟨-, -, -, -, -, -, hsubA, -⟩ := cutRoot_invariants hS
  have hncL : NoCopy (Formula.atom 0)
      (SDer.sImpR hm hsub Q) := (hsubA _ (by simp [sub])).1
  have hncQ : NoCopy (Formula.atom 0) Q :=
    ((noCopy_sImpR_iff (a := Formula.atom 0)).mp hncL).2
  have h0 : Formula.atom 0 ∉ Δ₁ :=
    ((noCopy_sImpR_iff (a := Formula.atom 0)).mp hncL).1
  have hQk : scrk Q ≤ k := by simpa using hL
  have hk0 : k = 0 := by
    have h1 : rank (Formula.imp (Formula.atom 0) (Formula.atom 1)) = 1 := by simp
    omega
  have hQk0 : scrk Q = 0 := by omega
  have hΓ' : ∀ z ∈ Formula.atom 0 :: Γ,
      z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl rfl
    · rcases hΓ z hz with heq | heq
      · exact Or.inl heq
      · exact Or.inr heq
  have hΔ' : ∀ z ∈ Formula.atom 1 :: Δ₁,
      (∃ p, z = Formula.atom p) ∨ z = Formula.bot := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl ⟨1, rfl⟩
    · exact hΔ₁ z hz
  have hmem0 : Formula.atom 0 ∉ Formula.atom 1 :: Δ₁ := by
    intro hz
    rcases List.mem_cons.mp hz with heq | hz
    · cases heq
    · exact h0 hz
  exact (noCopy_atom0_of_atom1_mem Q hΓ' hΔ' hQk0 List.mem_cons_self hmem0) hncQ

/-- **The frontier instance fails the composition route's hypothesis** while
satisfying both branches: its `Q` copies `esC` (an `atom 5`, not a subformula of
`esA`) into an explicit tail. -/
theorem es_offSub_fails :
    ¬ (∀ b ∈ sub esC, b ∉ sub esA → NoCopy b esQ) := by
  intro h
  have h1 : NoCopy esC esQ := h esC (self_mem_sub esC) es_c_not_sub_a
  simp [NoCopy, esQ, esLeaf25, esP, esC, esΔ₁] at h1

/-- **The composition route's extra hypothesis is not determined by the row
data.**  At the frontier instance the hypothess fails, yet both branches (and the
fold) hold at the row's rank. -/
theorem es_frontier_selfImp :
    ¬ (∀ b ∈ sub esC, b ∉ sub esA → NoCopy b esQ) ∧
      LeftBranch [] 1 esΓ esΔ esA esC esX esY ∧
      RightBranch [] 1 esΓ esΔ esA esC esX esY ∧
      CutFold [] 1 esΓ esΔ esC :=
  ⟨es_offSub_fails, es_leftBranch_selfImp, es_rightBranch_selfImp, es_cutFold_selfImp⟩


/-! ### The dual initial sequent: the atom of `x` in the right context -/

/-- `mem_cons_of_mem_cons_of_mem`: membership in `a :: Δ` lifts to `a :: c :: Δ`. -/
theorem mem_cons_of_mem_cons_of_mem {a c z : Formula} {Δ : List Formula}
    (h : z ∈ a :: Δ) : z ∈ a :: c :: Δ := by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem a (List.mem_cons_of_mem c h)

/-- **The left branch when `x` is the atom `p` and `p` occurs on the right.**
The initial sequent `p ⊢ p` closes both sides; its explicit tails are empty. -/
theorem leftBranch_of_ax_right {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat} (hx : x = Formula.atom p)
    (hp : Formula.atom p ∈ y :: c :: Δ) : LeftBranch S k Γ Δ a c x y := by
  subst hx
  refine ⟨SDer.ax (p := p) List.mem_cons_self hp, by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **The right branch when `x` is the atom `p` and `p` occurs in `y :: Δ`.** -/
theorem rightBranch_of_ax_right {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat} (hx : x = Formula.atom p)
    (hp : Formula.atom p ∈ y :: Δ) : RightBranch S k Γ Δ a c x y := by
  subst hx
  refine ⟨SDer.ax (p := p) List.mem_cons_self hp, by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **The fold at rank `k` when `x` is the atom `p` and `p ∈ y :: Δ`** (the dual
of `cutFold_of_atom_mem`): both branches are the initial sequent on `p`. -/
theorem cutFold_of_atom_right_mem {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {p : Nat}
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
    (hrank : rank a = k + 1) (hx : x = Formula.atom p)
    (hp : Formula.atom p ∈ y :: Δ) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_ax_right hx (mem_cons_of_mem_cons_of_mem hp))
    (rightBranch_of_ax_right hx hp)

/-- **The left branch from a boxed `⊥` in its left context**: `T` at `□⊥` over
the explosive premiss, with the empty tail. -/
theorem leftBranch_of_sT_bot {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (hb : Formula.box Formula.bot ∈ x :: Γ) :
    LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sT (b := Formula.bot) (Γ := x :: Γ) (Δ := y :: c :: Δ) (Γ₁ := [])
    hb (by simp) (SDer.botL (Γ := [Formula.bot]) (Δ := y :: c :: Δ) (by simp)),
    by simp, by simp [SatCl], ?_, ?_, ?_⟩
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-- **The right branch from a boxed `⊥` in its left context.** -/
theorem rightBranch_of_sT_bot {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (hb : Formula.box Formula.bot ∈ x :: c :: Γ) :
    RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sT (b := Formula.bot) (Γ := x :: c :: Γ) (Δ := y :: Δ) (Γ₁ := [])
    hb (by simp) (SDer.botL (Γ := [Formula.bot]) (Δ := y :: Δ) (by simp)),
    by simp, by simp [SatCl], ?_, ?_, ?_⟩
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-- **The fold at rank `k` when `□⊥` is in `Γ`** (fifth context shape). -/
theorem cutFold_of_sT_bot_mem {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hb : Formula.box Formula.bot ∈ x :: Γ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_sT_bot hb)
    (rightBranch_of_sT_bot (mem_cons_of_mem_cons_of_mem hb))

end Scripture.Vedic.GbMDLBranchBuild
