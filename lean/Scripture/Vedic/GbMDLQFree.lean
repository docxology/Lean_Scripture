import Scripture.Vedic.GbMDLBranchBuild

/-!
# Layer 3 — GbMDL: further `Q`-free branch shapes and the off-`sub a` boundary

`GbMDLBranchBuild` reduced the `→L`-root fold to its two branch obligations,
closed the fold on six context shapes without ever touching the `→R` premise
`Q` (`⊥ ∈ Γ`, `y = atom q ∈ Γ`, `x = atom p ∈ y :: Δ`, `□⊥ ∈ Γ`,
`x = y = atom p`, and a reflexivity implication in `Δ`), and proved that
**every** route through `Q` consumes exactly the off-`sub a` closure
`∀ b ∈ sub c, b ∉ sub a → NoCopy b Q` (`q_closure_iff_off_sub`), a datum the row
does not determine (`es_offSub_fails`, while the branches and fold hold at the
frontier instance).  This module extends the census further and pins the
off-universe boundary exactly.

## What is proved

### §1. Further `Q`-free context shapes, with empty explicit tails

Every construction below is a derivation of the branch sequents whose explicit
tails are *empty* (or, in one case, a single formula constrained to avoid the
whole closure universe), so it consumes no `NoCopy` hypothesis at all and never
inspects `Q`.

* **Shared atom**: the same atom occurs in the branch's left and right contexts
  — the initial sequent.  This needs neither `x` nor `y` to be that atom
  (`leftBranch_of_shared_atom`, `rightBranch_of_shared_atom`).
* **Implication into an atom of the left context**: `Δ ∋ u → atom r` with
  `atom r` in the left context; `→R` over the initial sequent
  (`leftBranch_of_delta_imp_atom`, `rightBranch_of_delta_imp_atom`).
* **Box/atom**: `□(atom p)` in the left context and `atom p` in the right
  context; `T` over the initial sequent (`leftBranch_of_box_atom`,
  `rightBranch_of_box_atom`).
* **Box/reflexivity**: `□(p → p)` in the right context; `4` over the `→R` of
  the initial sequent `p ⊢ p` (`leftBranch_of_box_selfImp`,
  `rightBranch_of_box_selfImp`).
* **Double implication**: `Δ ∋ (p → q) → q` with `atom p` in the left context;
  `→R` followed by `→L` on the shifted antecedent, two initial sequents.  The
  single explicit tail `[atom p]` must avoid `sub c ∪ sub a ∪ S`, the new
  obstruction this shape exposes (`leftBranch_of_doubleImp`,
  `rightBranch_of_doubleImp`).
* **Right principal at `y`**: `y` is at the head of *both* branch right
  contexts, so a rule may fire at `y` for free.  Five families:
  `y = u → atom r` with `atom r` in the left context; `y = ⊥ → v`; `y = □(p → p)`;
  `y = □(⊥ → v)`; `y = O(atom p/atom q)` with `O(atom p/atom q)` in the left
  context (`leftBranch_of_y_imp`, `..._y_impBot`, `..._y_box_selfImp`,
  `..._y_box_impBot`, `..._y_ob`, and their right-branch duals).  In particular
  `Δ` *mentioning* `y` adds nothing: the head occurrence is the whole content.
* **`c` atomic**: `c = atom p` with `atom p` in the left context makes the left
  branch initial (the right context contains `c` at its second position), and
  dually `atom p` in the right context makes the right branch initial
  (`leftBranch_of_c_atom`, `rightBranch_of_c_atom`).
* **The `x = c` / `y = c` degeneracies, from the row**: `x = c` implies
  `c ∈ sub a`, hence `sub c ⊆ sub a` (`sub_subset_of_mem_sub`), so the row's own
  closure supplies the whole branch closure; `Q` widened to the branch sequent
  is a left branch — **with no off-closure and no fresh construction**
  (`leftBranch_of_x_eq_c`).  Dually `y = c` gives the right branch
  (`rightBranch_of_y_eq_c`).

### §2. The composed folds

Each fresh shape composes with `cutFold_of_sImpL_root_of_branch` (both inner
premises at `→L` at `a`) or with the mixed one-sided theorems, giving the fold
at rank `k` for every component:

`cutFold_of_shared_atom`, `cutFold_of_delta_imp_atom`,
`cutFold_of_box_atom_mem`, `cutFold_of_box_selfImp_mem`,
`cutFold_of_doubleImp_mem`, `cutFold_of_c_atom_of_notUses_right`,
`cutFold_of_c_atom_of_notUses_left`, the five `cutFold_of_y_...` theorems,
`cutFold_of_x_eq_c_of_notUses_right`, `cutFold_of_y_eq_c_of_notUses_left`, and
`cutFold_of_c_eq_both` (both degeneracies at once, no closure hypothesis).

### §3. The `sub a`-versus-`sub c` interaction

* `leftBranch_content_of_sub_subset` / `rightBranch_content_of_sub_subset` —
  when `sub a ⊆ sub c` the branch's `sub a` closure group is redundant: the
  branch is exactly its core plus the `sub c` group.
* `leftBranch_content_of_a_mem_sub_c` / `rightBranch_content_of_a_mem_sub_c` —
  the interaction `a ∈ sub c`, which implies `sub a ⊆ sub c`.

### §4. The off-universe closure at `Q`: the exact boundary

* `offSub_closure_iff_sub_c_closure` — on the row's data, the off-`sub a`
  closure is *the same datum* as the full closure over `sub c`
  (`noCopy_Q_of_mem_sub_a` supplies the on-`sub a` part).
* `offSub_closure_iff_no_witness` — the closure holds exactly when `Q` has no
  off-`sub a` witness in its explicit tails.
* `offSub_boundary` — the packaged boundary: on-`sub a` determined, off part
  equivalent to the full `sub c` closure and to the absence of a witness.
* `offSub_closure_of_all` — a sufficient (strong) condition.
* `branches_of_offSub_closure`, `cutFold_of_offSub_closure` — the off-closure
  is **sufficient**: it gives both branches and the fold at rank `k`.  The
  converse fails: `es_offSub_boundary` records the frontier instance, where the
  off-closure fails while both branches and the fold hold at the row's rank.
* `offSub_closure_independent` — the kernel-checked independence: two *rows with
  the same shape data* `(esΓ, esΔ, esΔ₁, esA, esC, esX, esY)` whose `→R`
  premises differ, one closing against `sub esC` and one failing it.  The
  off-part is a property of `Q` alone; the row data determines only its
  on-`sub a` part.

## What remains, exactly

1. The general branch question is unchanged: no uniform construction and no
   inhabited counterexample.  This module adds fresh families of branch
   constructions (tail-free except the double implication, constrained by its
   avoidance hypothesis), but none of them is uniform in the row's data: each
   needs either a specific context formula or a specific shape of `x`/`y` (the
   `y`-families are read off `y` alone); the residual content is still the tail
   discipline over `sub c \ sub a` at `Q` when no fresh shape applies.
2. The off-closure boundary is now pinned on both sides: it is exactly the full
   `sub c` closure on the row's data, it is sufficient for the branch pair and
   the fold, and it is not necessary.  Its truth value for `b ∈ sub c \ sub a`
   is not a function of the row's shape data (`offSub_closure_independent`).
3. The `doubleImp` shape exposes a second, *non-`Q`* closure axis: fresh
   constructions that must place a formula in an explicit tail inherit the
   avoidance obligation for that formula over `sub c ∪ sub a ∪ S`.  All other
   shapes here are tail-free.  So a fresh construction is not automatically
   closure-free: it is closure-free exactly when its explicit tails are empty or
   avoid the closure universe.

**Frontier sentence.**  The branch pair closes the fold at rank `k` for every
component on the new shapes — shared atom, `Δ ∋ u → atom r`, `□(atom p)` with
`atom p` on the right, `□(p → p) ∈ Δ`, the double implication (modulo the single
avoidance condition `atom s ∉ sub c ∪ sub a ∪ S`), `c` atomic, the five
`y`-principal families, and the `x = c` / `y = c` degeneracies
(`cutFold_of_shared_atom`, `cutFold_of_delta_imp_atom`,
`cutFold_of_box_atom_mem`, `cutFold_of_box_selfImp_mem`,
`cutFold_of_doubleImp_mem`, `cutFold_of_c_atom_of_notUses_right`,
`cutFold_of_c_atom_of_notUses_left`, the five `cutFold_of_y_...`,
`cutFold_of_x_eq_c_of_notUses_right`, `cutFold_of_y_eq_c_of_notUses_left`,
`cutFold_of_c_eq_both`); on the row's data the off-`sub a` closure is exactly the
full `sub c` closure (`offSub_closure_iff_sub_c_closure`), determined on
`sub a` (`noCopy_Q_of_mem_sub_a`), sufficient for the branch pair and the fold
(`branches_of_offSub_closure`, `cutFold_of_offSub_closure`) but not necessary
(`es_offSub_boundary`), and not a function of the row's shape data
(`offSub_closure_independent`); so the general branch question remains exactly
the tail discipline over `sub c \ sub a` at `Q`, now with a strict sufficiency
boundary and a kernel-checked independence witness.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]` (the classical
choice enters through `Classical.byContradiction` in
`offSub_closure_iff_no_witness` and through imported completeness results).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLQFree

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

/-! ## 1. Further `Q`-free context shapes -/

/-! ### 1a. The shared atom: the initial sequent on an atom of both contexts -/

/-- **Shared atom, left branch.**  The same atom occurs in the branch's left and
right contexts; the branch is the initial sequent with both explicit tails
empty.  Neither `x` nor `y` need be that atom. -/
theorem leftBranch_of_shared_atom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hΓ : Formula.atom p ∈ x :: Γ) (hΔ : Formula.atom p ∈ y :: c :: Δ) :
    LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.ax (p := p) hΓ hΔ, by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **Shared atom, right branch.** -/
theorem rightBranch_of_shared_atom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hΓ : Formula.atom p ∈ x :: c :: Γ) (hΔ : Formula.atom p ∈ y :: Δ) :
    RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.ax (p := p) hΓ hΔ, by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-! ### 1b. An implication into an atom of the left context -/

/-- **Implication into an atom, left branch.**  `u → atom r` is in the branch's
right context and `atom r` is in its left context; `→R` over the initial
sequent, empty tail.  The antecedent `u` is arbitrary. -/
theorem leftBranch_of_delta_imp_atom {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {u : Formula} {r : Nat}
    (hm : Formula.imp u (Formula.atom r) ∈ y :: c :: Δ)
    (hr : Formula.atom r ∈ x :: Γ) : LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sImpR (x := u) (y := Formula.atom r) (Γ := x :: Γ)
    (Δ := y :: c :: Δ) (Δ₁ := []) hm (by simp)
    (SDer.ax (p := r) (List.mem_cons_of_mem u hr) (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **Implication into an atom, right branch.** -/
theorem rightBranch_of_delta_imp_atom {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {u : Formula} {r : Nat}
    (hm : Formula.imp u (Formula.atom r) ∈ y :: Δ)
    (hr : Formula.atom r ∈ x :: c :: Γ) : RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sImpR (x := u) (y := Formula.atom r) (Γ := x :: c :: Γ)
    (Δ := y :: Δ) (Δ₁ := []) hm (by simp)
    (SDer.ax (p := r) (List.mem_cons_of_mem u hr) (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-! ### 1c. Box/atom: `T` over the initial sequent -/

/-- **Box/atom, left branch.**  `□(atom p)` in the left context and `atom p` in
the right context; `T` with the empty explicit tail. -/
theorem leftBranch_of_box_atom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hb : Formula.box (Formula.atom p) ∈ x :: Γ)
    (hp : Formula.atom p ∈ y :: c :: Δ) : LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sT (b := Formula.atom p) (Γ := x :: Γ) (Δ := y :: c :: Δ)
    (Γ₁ := []) hb (by simp) (SDer.ax (p := p) (by simp) hp),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-- **Box/atom, right branch.** -/
theorem rightBranch_of_box_atom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hb : Formula.box (Formula.atom p) ∈ x :: c :: Γ)
    (hp : Formula.atom p ∈ y :: Δ) : RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sT (b := Formula.atom p) (Γ := x :: c :: Γ) (Δ := y :: Δ)
    (Γ₁ := []) hb (by simp) (SDer.ax (p := p) (by simp) hp),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-! ### 1d. Box/reflexivity: `4` over the `→R` of `p ⊢ p` -/

/-- **Box/reflexivity, left branch.**  `□(p → p)` in the right context; `4`
over `→R` at the reflexivity principal and the initial sequent `p ⊢ p`, with the
empty `4`-tail (so no boxed-context membership is needed). -/
theorem leftBranch_of_box_selfImp {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {p : Nat}
    (hb : Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))
      ∈ y :: c :: Δ) : LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sFour (b := Formula.imp (Formula.atom p) (Formula.atom p))
    (Γ := x :: Γ) (Δ := y :: c :: Δ) (Γ₁ := []) hb (by simp)
    (SDer.sImpR (x := Formula.atom p) (y := Formula.atom p) (Γ := [])
      (Δ := [Formula.imp (Formula.atom p) (Formula.atom p)]) (Δ₁ := [])
      (by simp) (by simp) (SDer.ax (p := p) (by simp) (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-- **Box/reflexivity, right branch.** -/
theorem rightBranch_of_box_selfImp {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {p : Nat}
    (hb : Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))
      ∈ y :: Δ) : RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sFour (b := Formula.imp (Formula.atom p) (Formula.atom p))
    (Γ := x :: c :: Γ) (Δ := y :: Δ) (Γ₁ := []) hb (by simp)
    (SDer.sImpR (x := Formula.atom p) (y := Formula.atom p) (Γ := [])
      (Δ := [Formula.imp (Formula.atom p) (Formula.atom p)]) (Δ₁ := [])
      (by simp) (by simp) (SDer.ax (p := p) (by simp) (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-! ### 1e. The double implication `(p → q) → q` and its avoidance tail -/

/-- **Double implication, left branch.**  `(atom s → atom r) → atom r` is in the
branch's right context and `atom s` is in its left context: `→R` at the double
implication, then `→L` on the shifted antecedent `atom s → atom r`, closed by
the two initial sequents `atom s ⊢ atom s` and `atom r ⊢ atom r`.  The single
explicit tail `[atom s]` forces the new avoidance condition
`atom s ∉ sub c ∪ sub a ∪ S`. -/
theorem leftBranch_of_doubleImp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {s r : Nat}
    (hm : Formula.imp (Formula.imp (Formula.atom s) (Formula.atom r))
      (Formula.atom r) ∈ y :: c :: Δ)
    (hs : Formula.atom s ∈ x :: Γ)
    (havC : Formula.atom s ∉ sub c) (havA : Formula.atom s ∉ sub a)
    (havS : Formula.atom s ∉ S) : LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sImpR (x := Formula.imp (Formula.atom s) (Formula.atom r))
    (y := Formula.atom r) (Γ := x :: Γ) (Δ := y :: c :: Δ) (Δ₁ := [])
    hm (by simp)
    (SDer.sImpL (x := Formula.atom s) (y := Formula.atom r)
      (Γ := Formula.imp (Formula.atom s) (Formula.atom r) :: x :: Γ)
      (Δ := [Formula.atom r]) (Γ₁ := [Formula.atom s])
      List.mem_cons_self
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_of_mem
            (Formula.imp (Formula.atom s) (Formula.atom r)) hs
        · simp at hz)
      (SDer.ax (p := s) (by simp) (by simp))
      (SDer.ax (p := r) (by simp) (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb
    refine (noCopy_sImpR_iff (a := b)).mpr ⟨by simp, ?_⟩
    refine (noCopy_sImpL_iff (a := b)).mpr ⟨?_, ?_, ?_⟩
    · intro hbs
      exact havC ((List.mem_singleton.mp hbs) ▸ hb)
    · simp [NoCopy]
    · simp [NoCopy]
  · intro b hb
    refine (noCopy_sImpR_iff (a := b)).mpr ⟨by simp, ?_⟩
    refine (noCopy_sImpL_iff (a := b)).mpr ⟨?_, ?_, ?_⟩
    · intro hbs
      exact havA ((List.mem_singleton.mp hbs) ▸ hb)
    · simp [NoCopy]
    · simp [NoCopy]
  · intro b hb
    refine (noCopy_sImpR_iff (a := b)).mpr ⟨by simp, ?_⟩
    refine (noCopy_sImpL_iff (a := b)).mpr ⟨?_, ?_, ?_⟩
    · intro hbs
      exact havS ((List.mem_singleton.mp hbs) ▸ hb)
    · simp [NoCopy]
    · simp [NoCopy]

/-- **Double implication, right branch.** -/
theorem rightBranch_of_doubleImp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {s r : Nat}
    (hm : Formula.imp (Formula.imp (Formula.atom s) (Formula.atom r))
      (Formula.atom r) ∈ y :: Δ)
    (hs : Formula.atom s ∈ x :: c :: Γ)
    (havC : Formula.atom s ∉ sub c) (havA : Formula.atom s ∉ sub a)
    (havS : Formula.atom s ∉ S) : RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.sImpR (x := Formula.imp (Formula.atom s) (Formula.atom r))
    (y := Formula.atom r) (Γ := x :: c :: Γ) (Δ := y :: Δ) (Δ₁ := [])
    hm (by simp)
    (SDer.sImpL (x := Formula.atom s) (y := Formula.atom r)
      (Γ := Formula.imp (Formula.atom s) (Formula.atom r) :: x :: c :: Γ)
      (Δ := [Formula.atom r]) (Γ₁ := [Formula.atom s])
      List.mem_cons_self
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_of_mem
            (Formula.imp (Formula.atom s) (Formula.atom r)) hs
        · simp at hz)
      (SDer.ax (p := s) (by simp) (by simp))
      (SDer.ax (p := r) (by simp) (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb
    refine (noCopy_sImpR_iff (a := b)).mpr ⟨by simp, ?_⟩
    refine (noCopy_sImpL_iff (a := b)).mpr ⟨?_, ?_, ?_⟩
    · intro hbs
      exact havC ((List.mem_singleton.mp hbs) ▸ hb)
    · simp [NoCopy]
    · simp [NoCopy]
  · intro b hb
    refine (noCopy_sImpR_iff (a := b)).mpr ⟨by simp, ?_⟩
    refine (noCopy_sImpL_iff (a := b)).mpr ⟨?_, ?_, ?_⟩
    · intro hbs
      exact havA ((List.mem_singleton.mp hbs) ▸ hb)
    · simp [NoCopy]
    · simp [NoCopy]
  · intro b hb
    refine (noCopy_sImpR_iff (a := b)).mpr ⟨by simp, ?_⟩
    refine (noCopy_sImpL_iff (a := b)).mpr ⟨?_, ?_, ?_⟩
    · intro hbs
      exact havS ((List.mem_singleton.mp hbs) ▸ hb)
    · simp [NoCopy]
    · simp [NoCopy]

/-! ### 1f. The right principal at `y` -/

/-- **`y` is an implication into an atom of the left context.**  `y` sits at the
head of the branch's right context, so no `Δ`-membership is needed: `→R` at `y`
over the initial sequent. -/
theorem leftBranch_of_y_imp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {u : Formula} {r : Nat}
    (hy : y = Formula.imp u (Formula.atom r))
    (hr : Formula.atom r ∈ x :: Γ) : LeftBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sImpR (x := u) (y := Formula.atom r) (Γ := x :: Γ)
    (Δ := Formula.imp u (Formula.atom r) :: c :: Δ) (Δ₁ := [])
    List.mem_cons_self (by simp)
    (SDer.ax (p := r) (List.mem_cons_of_mem u hr) (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y` is an implication into an atom, right branch.** -/
theorem rightBranch_of_y_imp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {u : Formula} {r : Nat}
    (hy : y = Formula.imp u (Formula.atom r))
    (hr : Formula.atom r ∈ x :: c :: Γ) : RightBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sImpR (x := u) (y := Formula.atom r) (Γ := x :: c :: Γ)
    (Δ := Formula.imp u (Formula.atom r) :: Δ) (Δ₁ := [])
    List.mem_cons_self (by simp)
    (SDer.ax (p := r) (List.mem_cons_of_mem u hr) (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y = ⊥ → v`.**  `→R` at `y` over the explosive premise `⊥ ⊢ v`, empty
tail, no side condition. -/
theorem leftBranch_of_y_impBot {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {v : Formula}
    (hy : y = Formula.imp Formula.bot v) : LeftBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sImpR (x := Formula.bot) (y := v) (Γ := x :: Γ)
    (Δ := Formula.imp Formula.bot v :: c :: Δ) (Δ₁ := [])
    List.mem_cons_self (by simp) (SDer.botL (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y = ⊥ → v`, right branch.** -/
theorem rightBranch_of_y_impBot {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {v : Formula}
    (hy : y = Formula.imp Formula.bot v) : RightBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sImpR (x := Formula.bot) (y := v) (Γ := x :: c :: Γ)
    (Δ := Formula.imp Formula.bot v :: Δ) (Δ₁ := [])
    List.mem_cons_self (by simp) (SDer.botL (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y = □(p → p)`.**  `4` at `y` over `→R` of `p ⊢ p`, empty tail.  `y`'s
head occurrence in the branch's right context is the whole hypothesis. -/
theorem leftBranch_of_y_box_selfImp {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {p : Nat}
    (hy : y = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))) :
    LeftBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sFour (b := Formula.imp (Formula.atom p) (Formula.atom p))
    (Γ := x :: Γ) (Δ := Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))
      :: c :: Δ) (Γ₁ := []) List.mem_cons_self (by simp)
    (SDer.sImpR (x := Formula.atom p) (y := Formula.atom p) (Γ := [])
      (Δ := [Formula.imp (Formula.atom p) (Formula.atom p)]) (Δ₁ := [])
      (by simp) (by simp) (SDer.ax (p := p) (by simp) (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y = □(p → p)`, right branch.** -/
theorem rightBranch_of_y_box_selfImp {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {p : Nat}
    (hy : y = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))) :
    RightBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sFour (b := Formula.imp (Formula.atom p) (Formula.atom p))
    (Γ := x :: c :: Γ) (Δ := Formula.box (Formula.imp (Formula.atom p)
      (Formula.atom p)) :: Δ) (Γ₁ := []) List.mem_cons_self (by simp)
    (SDer.sImpR (x := Formula.atom p) (y := Formula.atom p) (Γ := [])
      (Δ := [Formula.imp (Formula.atom p) (Formula.atom p)]) (Δ₁ := [])
      (by simp) (by simp) (SDer.ax (p := p) (by simp) (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y = □(⊥ → v)`.**  `4` at `y` over `→R` of `⊥ ⊢ v` (closed by `⊥L`),
empty tail. -/
theorem leftBranch_of_y_box_impBot {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {v : Formula}
    (hy : y = Formula.box (Formula.imp Formula.bot v)) :
    LeftBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sFour (b := Formula.imp Formula.bot v) (Γ := x :: Γ)
    (Δ := Formula.box (Formula.imp Formula.bot v) :: c :: Δ) (Γ₁ := [])
    List.mem_cons_self (by simp)
    (SDer.sImpR (x := Formula.bot) (y := v) (Γ := [])
      (Δ := [Formula.imp Formula.bot v]) (Δ₁ := [])
      (by simp) (by simp) (SDer.botL (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y = □(⊥ → v)`, right branch.** -/
theorem rightBranch_of_y_box_impBot {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {v : Formula}
    (hy : y = Formula.box (Formula.imp Formula.bot v)) :
    RightBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sFour (b := Formula.imp Formula.bot v) (Γ := x :: c :: Γ)
    (Δ := Formula.box (Formula.imp Formula.bot v) :: Δ) (Γ₁ := [])
    List.mem_cons_self (by simp)
    (SDer.sImpR (x := Formula.bot) (y := v) (Γ := [])
      (Δ := [Formula.imp Formula.bot v]) (Δ₁ := [])
      (by simp) (by simp) (SDer.botL (by simp))),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`y = O(atom p/atom q)` with the same obligation in the left context.**
`Mon` at `y` over the three initial sequents `atom p ⊢ atom p`,
`atom q ⊢ atom q`, `atom q ⊢ atom q`, empty boxed tail. -/
theorem leftBranch_of_y_ob {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p q : Nat}
    (hy : y = Formula.ob (Formula.atom p) (Formula.atom q))
    (hb : Formula.ob (Formula.atom p) (Formula.atom q) ∈ x :: Γ) :
    LeftBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sMon (φ := Formula.atom p) (ψ := Formula.atom q)
    (θ := Formula.atom p) (χ := Formula.atom q) (Γ := x :: Γ)
    (Δ := Formula.ob (Formula.atom p) (Formula.atom q) :: c :: Δ)
    (Γ₁ := []) hb List.mem_cons_self (by simp)
    (SDer.ax (p := p) (by simp) (by simp))
    (SDer.ax (p := q) (by simp) (by simp))
    (SDer.ax (p := q) (by simp) (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-- **`y = O(atom p/atom q)`, right branch.** -/
theorem rightBranch_of_y_ob {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p q : Nat}
    (hy : y = Formula.ob (Formula.atom p) (Formula.atom q))
    (hb : Formula.ob (Formula.atom p) (Formula.atom q) ∈ x :: c :: Γ) :
    RightBranch S k Γ Δ a c x y := by
  subst hy
  refine ⟨SDer.sMon (φ := Formula.atom p) (ψ := Formula.atom q)
    (θ := Formula.atom p) (χ := Formula.atom q) (Γ := x :: c :: Γ)
    (Δ := Formula.ob (Formula.atom p) (Formula.atom q) :: Δ)
    (Γ₁ := []) hb List.mem_cons_self (by simp)
    (SDer.ax (p := p) (by simp) (by simp))
    (SDer.ax (p := q) (by simp) (by simp))
    (SDer.ax (p := q) (by simp) (by simp)),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]
  · intro b hb'; simp [NoCopy]

/-! ### 1g. The degeneracies `c = atom p`, `x = c`, `y = c` -/

/-- **`c` atomic, left branch.**  The left branch's right context contains `c`
at its second position; if `c = atom p` and `atom p` is in the left context, the
branch is the initial sequent. -/
theorem leftBranch_of_c_atom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hc : c = Formula.atom p) (hp : Formula.atom p ∈ x :: Γ) :
    LeftBranch S k Γ Δ a c x y := by
  refine ⟨SDer.ax (p := p) hp (by
    rw [hc]; exact List.mem_cons_of_mem y List.mem_cons_self),
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **`c` atomic, right branch.**  The right branch's left context contains `c`
at its second position, so `c = atom p` with `atom p` in the right context
closes the initial sequent. -/
theorem rightBranch_of_c_atom {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {p : Nat}
    (hc : c = Formula.atom p) (hp : Formula.atom p ∈ y :: Δ) :
    RightBranch S k Γ Δ a c x y := by
  refine ⟨SDer.ax (p := p) (by
    rw [hc]; exact List.mem_cons_of_mem x List.mem_cons_self) hp,
    by simp, ?_, ?_, ?_, ?_⟩
  · simp [SatCl]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]
  · intro b hb; simp [NoCopy]

/-- **The `x = c` degeneracy: the left branch from the row, with no closure.**
`x = c` puts `c` in `sub a` (as the antecedent of `a = x → y`), hence
`sub c ⊆ sub a`; the row's own closure `noCopy_Q_of_mem_sub_a` then supplies the
whole branch closure, and `Q` widened to `x :: Γ ⊢ y :: c :: Δ` is a left
branch.  The `Q`-tail itself is never inspected beyond the row's `sub a`
closure. -/
theorem leftBranch_of_x_eq_c {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (ha : a = Formula.imp x y) (hxc : x = c) :
    LeftBranch S k Γ Δ a c x y := by
  obtain ⟨hclL, -, -, hnL, -, -, hsubA, -⟩ := cutRoot_invariants hS
  have hca : c ∈ sub a := by
    rw [ha, ← hxc]
    exact sub_imp_left (self_mem_sub x)
  have hsca : ∀ b ∈ sub c, b ∈ sub a := sub_subset_of_mem_sub a c hca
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
  refine ⟨SDer.mono Q (fun z hz => hz) hΔy, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact hQk
  · exact (satCl_mono_iff Q (fun z hz => hz) hΔy).mpr hQsat
  · intro b hb
    exact (noCopy_mono_iff (a := b) Q (fun z hz => hz) hΔy).mpr
      (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b (hsca b hb))
  · intro b hb
    exact (noCopy_mono_iff (a := b) Q (fun z hz => hz) hΔy).mpr
      (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hb)
  · exact (noCopyAll_mono_iff Q (fun z hz => hz) hΔy).mpr hQns

/-- **The `y = c` degeneracy: the right branch from the row, with no closure.**
Dual to `leftBranch_of_x_eq_c`. -/
theorem rightBranch_of_y_eq_c {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (ha : a = Formula.imp x y) (hyc : y = c) :
    RightBranch S k Γ Δ a c x y := by
  obtain ⟨hclL, -, -, hnL, -, -, hsubA, -⟩ := cutRoot_invariants hS
  have hca : c ∈ sub a := by
    rw [ha, ← hyc]
    exact sub_imp_right (self_mem_sub y)
  have hsca : ∀ b ∈ sub c, b ∈ sub a := sub_subset_of_mem_sub a c hca
  have hQk : scrk Q ≤ k := by simpa using hL
  have hQsat : SatCl Q := (satCl_sImpR).mp hclL
  have hQns : NoCopyAll S Q := fun b hb =>
    ((noCopy_sImpR_iff (a := b)).mp (hnL b hb)).2
  have hnaΔ₁ : a ∉ Δ₁ :=
    ((noCopy_sImpR_iff (a := a)).mp (hsubA a (self_mem_sub a)).1).1
  have hΔ : ∀ z ∈ y :: Δ₁, z ∈ y :: Δ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_of_sub_cons_of_not_mem hsub hnaΔ₁ z hz)
  refine ⟨SDer.mono Q (fun z hz => mem_cons_of_mem_cons_of_mem hz) hΔ,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono]; exact hQk
  · exact (satCl_mono_iff Q (fun z hz => mem_cons_of_mem_cons_of_mem hz) hΔ).mpr hQsat
  · intro b hb
    exact (noCopy_mono_iff (a := b) Q (fun z hz => mem_cons_of_mem_cons_of_mem hz) hΔ).mpr
      (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b (hsca b hb))
  · intro b hb
    exact (noCopy_mono_iff (a := b) Q (fun z hz => mem_cons_of_mem_cons_of_mem hz) hΔ).mpr
      (noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hb)
  · exact (noCopyAll_mono_iff Q (fun z hz => mem_cons_of_mem_cons_of_mem hz) hΔ).mpr hQns

/-! ## 2. The composed folds -/

/-- **Shared atom: the fold at rank `k` for every component.** -/
theorem cutFold_of_shared_atom {S : List Formula} {k : Nat}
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
    (hΓ : Formula.atom p ∈ x :: Γ) (hΔ : Formula.atom p ∈ y :: Δ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_shared_atom hΓ (mem_cons_of_mem_cons_of_mem hΔ))
    (rightBranch_of_shared_atom (mem_cons_of_mem_cons_of_mem hΓ) hΔ)

/-- **An implication into an atom: the fold at rank `k`.** -/
theorem cutFold_of_delta_imp_atom {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {u : Formula} {r : Nat}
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
    (hB : Formula.imp u (Formula.atom r) ∈ Δ)
    (hr : Formula.atom r ∈ x :: Γ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_delta_imp_atom
      (List.mem_cons_of_mem y (List.mem_cons_of_mem c hB)) hr)
    (rightBranch_of_delta_imp_atom (List.mem_cons_of_mem y hB)
      (mem_cons_of_mem_cons_of_mem hr))

/-- **Box/atom: the fold at rank `k`.** -/
theorem cutFold_of_box_atom_mem {S : List Formula} {k : Nat}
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
    (hb : Formula.box (Formula.atom p) ∈ Γ)
    (hp : Formula.atom p ∈ y :: Δ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_box_atom (List.mem_cons_of_mem x hb)
      (mem_cons_of_mem_cons_of_mem hp))
    (rightBranch_of_box_atom
      (List.mem_cons_of_mem x (List.mem_cons_of_mem c hb)) hp)

/-- **Box/reflexivity: the fold at rank `k`.** -/
theorem cutFold_of_box_selfImp_mem {S : List Formula} {k : Nat}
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
    (hb : Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)) ∈ Δ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_box_selfImp (List.mem_cons_of_mem y (List.mem_cons_of_mem c hb)))
    (rightBranch_of_box_selfImp (List.mem_cons_of_mem y hb))

/-- **Double implication: the fold at rank `k`, with the avoidance tail
condition.** -/
theorem cutFold_of_doubleImp_mem {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {s r : Nat}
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
    (hB : Formula.imp (Formula.imp (Formula.atom s) (Formula.atom r))
      (Formula.atom r) ∈ Δ)
    (hs : Formula.atom s ∈ x :: Γ)
    (havC : Formula.atom s ∉ sub c) (havA : Formula.atom s ∉ sub a)
    (havS : Formula.atom s ∉ S) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_doubleImp
      (List.mem_cons_of_mem y (List.mem_cons_of_mem c hB)) hs havC havA havS)
    (rightBranch_of_doubleImp (List.mem_cons_of_mem y hB)
      (mem_cons_of_mem_cons_of_mem hs) havC havA havS)

/-! ### The `y`-principal folds -/

/-- **`y` an implication into an atom: the fold at rank `k`.** -/
theorem cutFold_of_y_imp {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {u : Formula} {r : Nat}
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
    (hy : y = Formula.imp u (Formula.atom r))
    (hr : Formula.atom r ∈ x :: Γ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_y_imp hy hr)
    (rightBranch_of_y_imp hy (mem_cons_of_mem_cons_of_mem hr))

/-- **`y = ⊥ → v`: the fold at rank `k`, with no side condition.** -/
theorem cutFold_of_y_impBot {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {v : Formula}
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
    (hy : y = Formula.imp Formula.bot v) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_y_impBot hy) (rightBranch_of_y_impBot hy)

/-- **`y = □(p → p)`: the fold at rank `k`, with no side condition.** -/
theorem cutFold_of_y_box_selfImp {S : List Formula} {k : Nat}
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
    (hy : y = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_y_box_selfImp hy) (rightBranch_of_y_box_selfImp hy)

/-- **`y = □(⊥ → v)`: the fold at rank `k`, with no side condition.** -/
theorem cutFold_of_y_box_impBot {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {v : Formula}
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
    (hy : y = Formula.box (Formula.imp Formula.bot v)) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_y_box_impBot hy) (rightBranch_of_y_box_impBot hy)

/-- **`y = O(atom p/atom q)` with the same obligation in the left context: the
fold at rank `k`.** -/
theorem cutFold_of_y_ob {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {p q : Nat}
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
    (hy : y = Formula.ob (Formula.atom p) (Formula.atom q))
    (hb : Formula.ob (Formula.atom p) (Formula.atom q) ∈ x :: Γ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_y_ob hy hb)
    (rightBranch_of_y_ob hy (mem_cons_of_mem_cons_of_mem hb))

/-! ### The degenerate and mixed folds -/

/-- **`c` atomic and the inner right premise passive: the fold at rank `k`
from the fresh left branch.** -/
theorem cutFold_of_c_atom_of_notUses_right {S : List Formula} {k : Nat}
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
    (hc : c = Formula.atom p) (hp : Formula.atom p ∈ x :: Γ)
    (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2
    hS hR hrank (leftBranch_of_c_atom hc hp) hnot

/-- **`c` atomic and the inner left premise passive: the fold at rank `k`
from the fresh right branch.** -/
theorem cutFold_of_c_atom_of_notUses_left {S : List Formula} {k : Nat}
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
    (hc : c = Formula.atom p) (hp : Formula.atom p ∈ y :: Δ)
    (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_atom hc hp) hnot

/-- **The `x = c` degeneracy with the inner right premise passive: the fold at
rank `k`, with no closure hypothesis at all.** -/
theorem cutFold_of_x_eq_c_of_notUses_right {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hxc : x = c)
    (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2
    hS hR hrank (leftBranch_of_x_eq_c Q hS hL ha hxc) hnot

/-- **The `y = c` degeneracy with the inner left premise passive: the fold at
rank `k`, with no closure hypothesis at all.** -/
theorem cutFold_of_y_eq_c_of_notUses_left {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hyc : y = c)
    (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_y_eq_c Q hS hL ha hyc) hnot

/-- **Both degeneracies at once: `x = c = y` closes the fold at rank `k` from
the two branches the row itself provides, with no closure hypothesis.** -/
theorem cutFold_of_c_eq_both {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hxc : x = c) (hyc : y = c) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_x_eq_c Q hS hL ha hxc)
    (rightBranch_of_y_eq_c Q hS hL ha hyc)

/-! ## 3. The `sub a`-versus-`sub c` interaction -/

/-- **When `sub a ⊆ sub c`, the left branch's `sub a` closure group is
redundant.**  The branch is exactly its core plus the `sub c` group; the `sub a`
group is implied.  In particular this holds whenever `a ∈ sub c`
(`leftBranch_content_of_a_mem_sub_c`). -/
theorem leftBranch_content_of_sub_subset {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (hsub : ∀ b ∈ sub a, b ∈ sub c) :
    LeftBranch S k Γ Δ a c x y ↔
      ∃ W : SDer true (x :: Γ) (y :: c :: Δ), scrk W ≤ k ∧ SatCl W ∧
        (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W := by
  constructor
  · rintro ⟨W, h1, h2, hnc, -, hnS⟩
    exact ⟨W, h1, h2, hnc, hnS⟩
  · rintro ⟨W, h1, h2, hnc, hnS⟩
    exact ⟨W, h1, h2, hnc, fun b hb => hnc b (hsub b hb), hnS⟩

/-- **The dual redundancy for the right branch.** -/
theorem rightBranch_content_of_sub_subset {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (hsub : ∀ b ∈ sub a, b ∈ sub c) :
    RightBranch S k Γ Δ a c x y ↔
      ∃ W : SDer true (x :: c :: Γ) (y :: Δ), scrk W ≤ k ∧ SatCl W ∧
        (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W := by
  constructor
  · rintro ⟨W, h1, h2, hnc, -, hnS⟩
    exact ⟨W, h1, h2, hnc, hnS⟩
  · rintro ⟨W, h1, h2, hnc, hnS⟩
    exact ⟨W, h1, h2, hnc, fun b hb => hnc b (hsub b hb), hnS⟩

/-- **The `a ∈ sub c` interaction**: `a`'s own subformulas are then subformulas
of `c` (`sub_subset_of_mem_sub`), so the branch's closure is exactly its
`sub c` group. -/
theorem leftBranch_content_of_a_mem_sub_c {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} (ha : a ∈ sub c) :
    LeftBranch S k Γ Δ a c x y ↔
      ∃ W : SDer true (x :: Γ) (y :: c :: Δ), scrk W ≤ k ∧ SatCl W ∧
        (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W :=
  leftBranch_content_of_sub_subset
    (fun b hb => sub_subset_of_mem_sub c a ha b hb)

/-- **The dual `a ∈ sub c` interaction.** -/
theorem rightBranch_content_of_a_mem_sub_c {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} (ha : a ∈ sub c) :
    RightBranch S k Γ Δ a c x y ↔
      ∃ W : SDer true (x :: c :: Γ) (y :: Δ), scrk W ≤ k ∧ SatCl W ∧
        (∀ b ∈ sub c, NoCopy b W) ∧ NoCopyAll S W :=
  rightBranch_content_of_sub_subset
    (fun b hb => sub_subset_of_mem_sub c a ha b hb)

/-! ## 4. The off-`sub a` closure at `Q`: the exact boundary -/

/-- **On the row's data, the off-`sub a` closure is exactly the full closure
over `sub c`.**  Forward: the on-`sub a` part is the row's own closure
(`noCopy_Q_of_mem_sub_a`).  Backward: drop the exclusion.  So no construction can
weaken the composition route's demand to less than the full `sub c` closure. -/
theorem offSub_closure_iff_sub_c_closure {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2))) :
    (∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) ↔ (∀ b ∈ sub c, NoCopy b Q) := by
  constructor
  · intro h b hb
    by_cases hba : b ∈ sub a
    · exact noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS b hba
    · exact h b hb hba
  · intro h b hb _
    exact h b hb

/-- **The off-`sub a` closure holds exactly when `Q` has no witness**: no
formula of `sub c \ sub a` occurs in any explicit tail of `Q`. -/
theorem offSub_closure_iff_no_witness {c a : Formula} {Γ Δ : List Formula}
    {Q : SDer true Γ Δ} :
    (∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) ↔
      ¬ ∃ b, b ∈ sub c ∧ b ∉ sub a ∧ ¬ NoCopy b Q := by
  constructor
  · rintro h ⟨b, hb, hba, hnb⟩
    exact hnb (h b hb hba)
  · intro h b hb hba
    apply Classical.byContradiction
    intro hnb
    exact h ⟨b, hb, hba, hnb⟩

/-- **The packed boundary of §4.**  On the row's data:
* `NoCopy b Q` is *determined* for every `b ∈ sub a` (the row's closure);
* the off-`sub a` part is *equivalent* to the full closure over `sub c`;
* the off-`sub a` part is *equivalent* to the absence of an off-`sub a` witness
  in `Q`'s explicit tails. -/
theorem offSub_boundary {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2))) :
    (∀ b ∈ sub a, NoCopy b Q) ∧
      ((∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) ↔ (∀ b ∈ sub c, NoCopy b Q)) ∧
      ((∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) ↔
        ¬ ∃ b, b ∈ sub c ∧ b ∉ sub a ∧ ¬ NoCopy b Q) :=
  ⟨noCopy_Q_of_mem_sub_a Q (R1 := R1) (R2 := R2) hS,
    offSub_closure_iff_sub_c_closure hS, offSub_closure_iff_no_witness⟩

/-- **A sufficient condition**: if `Q` avoids *every* formula in all its
explicit tails, the off-`sub a` closure holds. -/
theorem offSub_closure_of_all {c a : Formula} {Γ Δ : List Formula}
    {Q : SDer true Γ Δ} (h : ∀ b, NoCopy b Q) :
    ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q :=
  fun b _ _ => h b

/-- **The off-closure is sufficient for the branch pair.**  From the row's data
and the off-`sub a` closure, `Q` widened to the two branch sequents is both
branches (`leftBranch_of_off_sub`, `rightBranch_of_off_sub`); no rank equation
and no `→L` decomposition of the inner premises is consumed. -/
theorem branches_of_offSub_closure {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hq : ∀ b ∈ sub c, b ∉ sub a → NoCopy b Q) :
    LeftBranch S k Γ Δ a c x y ∧ RightBranch S k Γ Δ a c x y :=
  ⟨leftBranch_of_off_sub hm hsub Q hS hL hq,
    rightBranch_of_off_sub hm hsub Q hS hL hq⟩

/-- **The off-closure is sufficient for the fold at rank `k`** (both inner
premises at `→L` at `a`); this is `GbMDLEssentialRoot`'s off-`sub a` endpoint,
restated as the sufficiency half of the boundary. -/
theorem cutFold_of_offSub_closure {S : List Formula} {k : Nat}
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
  cutFold_of_sImpL_root_of_off_sub ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hL hR hrank hq

/-- **The branch pair is sufficient for the fold with no closure hypothesis.**
Restated from `GbMDLEssentialRoot.cutFold_of_sImpL_root_of_branch`: when both
branches are constructed from the contexts themselves (as in §1–§2), no
`NoCopy` datum over `Q` is consumed at all.  So the off-`sub a` closure is never
*needed* when the branches hold by other means; it is only one route. -/
theorem cutFold_of_branchPair_no_closure {S : List Formula} {k : Nat}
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
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank hbrL hbrR

/-- **The off-closure is not necessary.**  At the frontier instance it fails,
while both branches and the fold hold at the row's rank.  This is the
kernel-checked strictness of the sufficiency direction
(`branches_of_offSub_closure`, `cutFold_of_offSub_closure`). -/
theorem es_offSub_boundary :
    ¬ (∀ b ∈ sub esC, b ∉ sub esA → NoCopy b esQ) ∧
      LeftBranch [] 1 esΓ esΔ esA esC esX esY ∧
      RightBranch [] 1 esΓ esΔ esA esC esX esY ∧
      CutFold [] 1 esΓ esΔ esC :=
  ⟨es_offSub_fails, es_leftBranch_selfImp, es_rightBranch_selfImp, es_cutFold_selfImp⟩

/-! ## 5. Independence: the off-closure is not a function of the row's shape -/

/-- The subformulas of `esA` avoid `esΔ₁` (the outer `→R` node's explicit tail):
`esΔ₁ = [P, atom 5]` and `sub esA = [esA, atom 2 → atom 3, atom 2, atom 3, atom 0]`. -/
theorem esSubA_not_mem_delta1 : ∀ b ∈ sub esA, b ∉ esΔ₁ := by
  intro b hb
  have hb' : b = esA ∨ b = Formula.imp (Formula.atom 2) (Formula.atom 3) ∨
      b = Formula.atom 2 ∨ b = Formula.atom 3 ∨ b = Formula.atom 0 := by
    simpa [esA, sub] using hb
  rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    simp [esA, esΔ₁, esP]

/-- **The frontier sequent with an empty explicit tail** — the same
`x :: Γ ⊢ y :: Δ₁` as `esQ`, but with the `→R` node's tail empty instead of
`[atom 5]`.  It derives the same sequent, so the row's shape is unchanged. -/
abbrev esQT : SDer true [Formula.imp (Formula.atom 2) (Formula.atom 3)]
    (Formula.atom 0 :: esΔ₁) :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2)
    (Γ := [Formula.imp (Formula.atom 2) (Formula.atom 3)])
    (Δ := Formula.atom 0 :: esΔ₁) (Δ₁ := [])
    (by simp [esP, esΔ₁]) (by simp)
    (SDer.ax (p := 2) (by simp) (by simp))

/-- The empty-tail `→R` premise avoids every formula. -/
theorem esQT_noCopy (b : Formula) : NoCopy b esQT := by
  simp [NoCopy, esQT]

/-- The empty-tail `→R` premise is saturated. -/
theorem esQT_satCl : SatCl esQT := by
  simp [SatCl, esQT]

/-- The empty-tail `→R` premise is cut-free. -/
theorem esQT_scrk : scrk esQT = 0 := by
  simp [esQT]

/-- `esQ` is cut-free. -/
theorem esQ_scrk : scrk esQ = 0 :=
  es_scrk_L

/-- The row's outer `→R` node at `esA`, over any `→R` premise of the same
sequent as `esQ`.  All other row data is fixed (`esR1`, `esR2`, the contexts,
and the shape `(esΓ, esΔ, esΔ₁, esA, esC, esX, esY)`). -/
abbrev esL_of (Q : SDer true [Formula.imp (Formula.atom 2) (Formula.atom 3)]
    (Formula.atom 0 :: esΔ₁)) : SDer true esΓ (esA :: esΔ) :=
  SDer.sImpR (x := Formula.imp (Formula.atom 2) (Formula.atom 3))
    (y := Formula.atom 0) (Γ := esΓ) (Δ := esA :: esΔ) (Δ₁ := esΔ₁)
    (by simp [esA, esΔ]) (by simp [esA, esΔ, esΔ₁, esP]) Q

/-- The outer node has the premise's cut rank. -/
theorem esL_of_scrk (Q : SDer true [Formula.imp (Formula.atom 2) (Formula.atom 3)]
    (Formula.atom 0 :: esΔ₁)) : scrk (esL_of Q) = scrk Q := by
  simp [esL_of]

/-- The outer `→R` node over a saturated premise is saturated. -/
theorem esL_of_satCl (Q : SDer true [Formula.imp (Formula.atom 2) (Formula.atom 3)]
    (Formula.atom 0 :: esΔ₁)) (hQcl : SatCl Q) : SatCl (esL_of Q) :=
  (satCl_sImpR).mpr hQcl

/-- The outer `→R` node inherits the row's `sub esA` closure whenever its
premise does (the tail `esΔ₁` avoids `sub esA`). -/
theorem esL_of_noCopy_of_subA (Q : SDer true [Formula.imp (Formula.atom 2)
      (Formula.atom 3)] (Formula.atom 0 :: esΔ₁))
    (hQnc : ∀ b ∈ sub esA, NoCopy b Q) :
    ∀ b ∈ sub esA, NoCopy b (esL_of Q) := by
  intro b hb
  exact (noCopy_sImpR_iff (a := b)).mpr ⟨esSubA_not_mem_delta1 b hb, hQnc b hb⟩

/-- The inner cut `esR = esR1 – esR2` is saturated: its closure over `sub esC`
at both premises is the instance's, as is their saturation. -/
theorem esRSatCl : SatCl (SDer.sCut rfl esR1 esR2) :=
  (satCl_cut rfl esR1 esR2).mpr
    ⟨fun b hb => ⟨es_nc_R1_of_subC b hb, es_nc_R2_of_subC b hb⟩,
      es_satClR1, es_satClR2⟩

/-- **The row is inhabited over either `→R` premise.**  Any saturated `→R`
premise of `esQ`'s sequent with the row's `sub esA` closure extends to a full
row (`SatClS`) at the same shape data. -/
theorem esRow_satClS_of (Q : SDer true [Formula.imp (Formula.atom 2)
      (Formula.atom 3)] (Formula.atom 0 :: esΔ₁))
    (hQcl : SatCl Q) (hQnc : ∀ b ∈ sub esA, NoCopy b Q) :
    SatClS [] (SDer.sCut rfl (esL_of Q) (SDer.sCut rfl esR1 esR2)) := by
  refine ⟨?_, fun z hz => by simp at hz⟩
  exact (satCl_cut rfl (esL_of Q) (SDer.sCut rfl esR1 esR2)).mpr
    ⟨fun b hb => ⟨esL_of_noCopy_of_subA Q hQnc b hb,
        (noCopy_sCut_iff rfl esR1 esR2).mpr
          ⟨es_nc_R1_of_subA b hb, es_nc_R2_of_subA b hb⟩⟩,
      esL_of_satCl Q hQcl, esRSatCl⟩

/-- `esQ` is saturated. -/
theorem esQ_satCl : SatCl esQ :=
  (satCl_sImpR).mp es_satClL

/-- `esQ` inherits the row's `sub esA` closure. -/
theorem esQ_noCopy_of_subA : ∀ b ∈ sub esA, NoCopy b esQ := by
  intro b hb
  exact ((noCopy_sImpR_iff (a := b)).mp (es_nc_L_of_subA b hb)).2

/-- The empty-tail premise passes the off-`sub a` closure. -/
theorem esShape_offSub_holds :
    ∀ b ∈ sub esC, b ∉ sub esA → NoCopy b esQT :=
  fun b _ _ => esQT_noCopy b

/-- **The off-`sub a` closure is not determined by the row's shape data.**  On
the *same* `(S, Γ, Δ, Δ₁, a, c, x, y)` as the frontier instance, both of these
hold:

* a row (`SatClS`) over `esQT` — the empty-tail `→R` premise — which satisfies
  the off-`sub a` closure;
* a row (`SatClS`) over `esQ` — the tail-copying `→R` premise — which fails it.

So the off-part of the closure is a property of `Q` alone; the row data
determines only its `sub a` part (`offSub_boundary`). -/
theorem offSub_closure_independent :
    (∃ Q : SDer true [Formula.imp (Formula.atom 2) (Formula.atom 3)]
        (Formula.atom 0 :: esΔ₁),
      SatClS [] (SDer.sCut rfl (esL_of Q) (SDer.sCut rfl esR1 esR2)) ∧
        scrk (esL_of Q) ≤ 1 ∧
        (∀ b ∈ sub esC, b ∉ sub esA → NoCopy b Q)) ∧
    (∃ Q : SDer true [Formula.imp (Formula.atom 2) (Formula.atom 3)]
        (Formula.atom 0 :: esΔ₁),
      SatClS [] (SDer.sCut rfl (esL_of Q) (SDer.sCut rfl esR1 esR2)) ∧
        scrk (esL_of Q) ≤ 1 ∧
        ¬ (∀ b ∈ sub esC, b ∉ sub esA → NoCopy b Q)) := by
  constructor
  · refine ⟨esQT, esRow_satClS_of esQT esQT_satCl (fun b _ => esQT_noCopy b), ?_, ?_⟩
    · rw [esL_of_scrk, esQT_scrk]; omega
    · exact esShape_offSub_holds
  · refine ⟨esQ, esRow_satClS_of esQ esQ_satCl esQ_noCopy_of_subA, ?_, ?_⟩
    · rw [esL_of_scrk, esQ_scrk]; omega
    · exact es_offSub_fails

end Scripture.Vedic.GbMDLQFree
