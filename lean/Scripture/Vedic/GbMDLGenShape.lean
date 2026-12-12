import Scripture.Vedic.GbMDLQFree
import Scripture.Vedic.GbMDLStripeSix

/-!
# Layer 3 — GbMDL: the general-shape stripe — the compound-`c` census of the
`Cut`-root fold, the next weight band, and the box-atom frontier

`GbMDLCutEssential` decided the `Cut`-root fold `CutFold S k Γ Δ c` on the
passive shape, on `c = a`, on `c ∈ sub a` (at `k + 1`, and at `k` in the
`→L`-root shape) and on the contraction side, and identified the essential
obligation with its essential restriction.  `GbMDLBranchBuild` and `GbMDLQFree`
closed the fold on eighteen shape families without inspecting the `→R` premise
`Q`, and pinned the residual content of every route through `Q` to the tail
discipline over `sub c \ sub a`.  Every one of those families quantifies over the
inner cut formula `c`, but the *census* that motivates them — the stripe
ladder's `GbMDLStripeSix.atom_case` — was taken at **atom** cut formulas.

This module opens the general-shape stripe: it censuses the compound-`c`
territory, proves the c-principal fresh shapes, composes the census with the
essential dichotomy, lifts the stripe ladder's next weight band
(`premise sum ≤ 4`) to compound cut formulas, and kernel-checks the first
compound frontier instance.

## What is proved

### §0. The inherited closed forms (the census baseline)

The census is stated over the five closures of the `Cut` root that the earlier
modules already provide, none of which is reproved here:

* `GbMDLCutRoot.cutFold_of_passive` — the passive inner cut: fold at rank `k`;
* `GbMDLCutRoot.cutFold_of_inner_eq` — `c = a`: fold at rank `k`;
* `GbMDLCutRoot.cutFold_succ_of_sub` — `c ∈ sub a`: fold at rank `k + 1`;
* `GbMDLCutEssential.cutFold_of_both_sImpL_roots_of_mem_sub` — `c ∈ sub a` and
  both inner premises rooted at `→L` at `a`: fold at rank `k`;
* `GbMDLCutEssential.cutFold_of_mem_left` — the contraction side `a ∈ Γ`: fold
  at rank `k`.

The essential obligation is *exactly* its essential restriction
(`GbMDLCutEssential.cutFoldObligation_iff_essential`), and the branch pair is
necessary in every root shape (`GbMDLBranchBuild.leftTail_of_cutFold`,
`rightTail_of_cutFold`); the rank axis is not the branch obstruction
(`leftBranchCore_nil`).  So the only remaining content in each shape is the
tail discipline, and the census below removes that content on the named fresh
shapes.

### §1. The compound predicate and the c-generic branch criteria

* `NonAtom c` — `c` is not an atom; `nonAtom_iff_cases` decomposes it into the
  four compound constructors (`⊥`, `→`, `□`, `O`).
* `leftBranch_of_cutfree_emptyTails`, `rightBranch_of_cutfree_emptyTails` —
  **a cut-free derivation whose explicit tails are all empty is a branch for
  every component, every rank and every inner cut formula.**  This is the exact
  sense in which a Q-free construction is `c`-generic: it reads only the
  context membership that closes its leaves.

### §2. The eighteen-family census

The eighteen Q-free families of `GbMDLBranchBuild` split into three groups.

* **Six context shapes** (the `x`/`y`/`Γ`/`Δ` leaves): `y = atom q ∈ Γ`,
  `x = atom p ∈ y :: Δ`, `x = y = atom p`, `⊥ ∈ Γ`, `□⊥ ∈ Γ`, and a reflexivity
  implication in `Δ`.  These are collected into one disjunction `ContextShape`
  and one fold theorem `cutFold_of_contextShape`; no branch construction
  inspects `c`, so the collection holds verbatim at compound `c`.
* **Six one-sided shapes** and **six mixed shapes** are compositions: a fresh
  branch from a context shape against a given branch / a passive inner premise.
  Their statements quantify over `c` universally, so they too apply verbatim at
  compound `c`; the two `c`-inspecting degenerate families of `GbMDLQFree`
  (`cutFold_of_c_atom_of_notUses_right/left`, which require `c = atom p`) are
  exactly the part of the census that is *not* available at compound `c`.
* The two generic composition interfaces
  (`cutFold_of_leftBranch_of_notUses_right`,
  `cutFold_of_rightBranch_of_notUses_left`) and the branch-pair interface
  (`cutFold_of_sImpL_root_of_branch`) are the only gates the census uses.

### §3. New compound-specific branch families

These are the shapes in which the *inner cut formula itself* is the principal of
a rule in the branch sequent — the c-principal families.  All are fresh (no `Q`
datum is consumed).

Left (`c` in the branch's right context):
* `leftBranch_of_c_eq_bot_imp` — `c = ⊥ → c₂`: `→R` over the explosive premise.
* `leftBranch_of_c_eq_imp_atom` — `c = c₁ → atom r` with `atom r ∈ c₁ :: x :: Γ`:
  `→R` over the initial sequent on `atom r`.
* `leftBranch_of_c_eq_box_selfImp` — `c = □(p → p)`: rule `4` over `p ⊢ p`.
* `leftBranch_of_c_eq_box_impBot` — `c = □(⊥ → v)`: rule `4` over `⊥ ⊢ v`.
* `leftBranch_of_c_eq_ob` — `c = O(atom p/atom q)` with the same obligation in
  `x :: Γ`: `Mon` over three initial sequents.

Right (`c` in the branch's left context):
* `rightBranch_of_c_eq_bot` — `c = ⊥`: `⊥L`.
* `rightBranch_of_c_eq_box_bot` — `c = □⊥`: `T` over `⊥L`.
* `rightBranch_of_c_eq_box_atom_of_y_atom` — `c = □(atom r)`, `y = atom r`:
  `T` over the initial sequent.
* `rightBranch_of_c_eq_box_selfImp_of_y` — `c = □(p → p)`, `y = p → p`:
  `T` over `→R` of the initial sequent.
* `rightBranch_of_c_eq_box_impBot_of_y` — `c = □(⊥ → v)`, `y = ⊥ → v`:
  `T` over `→R` of the explosive premise.
* `rightBranch_of_c_eq_ob_bot` — `c = O(⊥/c₂)`: `D₁` over `⊥L`.
* `rightBranch_of_c_eq_atom_imp_of_fresh` — `c = atom r → c₂` with a **fresh
  atom `q`** shared by `x :: Γ` and `y :: Δ` and avoiding `sub c`, `sub a`, `S`.
  This is the exact correction forced by the branch's tail discipline: the
  `→L`-at-`c` row must put an atom in its explicit tail, and that atom cannot be
  a subformula of `c` (which already contains the antecedent/consequent), so the
  witness must be foreign.  In particular `c = y → y` with `y` atomic is *not*
  a free both-branch shape; it needs the foreign witness.
* `rightBranch_of_c_eq_ob_of_y` — `c = y = O(atom p/atom q)`: `Mon` at `c` as
  the left principal and `y` as the right principal.

### §4. The new compound folds

The left families compose with `cutFold_of_leftBranch_of_notUses_right`
(`cutFold_of_c_eq_bot_imp_of_notUses_right`, `..._imp_atom_...`,
`..._box_selfImp_...`, `..._box_impBot_...`, `..._ob_...`); the right families
compose with `cutFold_of_rightBranch_of_notUses_left`
(`cutFold_of_c_eq_bot_of_notUses_left`, `..._box_bot_...`, `..._box_atom_...`,
`..._box_selfImp_of_y_...`, `..._box_impBot_of_y_...`,
`..._atom_imp_of_fresh_...`, `..._ob_bot_...`); and the both-branch families
compose with `cutFold_of_sImpL_root_of_branch`
(`cutFold_of_c_eq_atom_imp_atom_of_fresh`, `cutFold_of_c_eq_box_selfImp_of_y`,
`cutFold_of_c_eq_box_impBot_of_y`, `cutFold_of_c_eq_ob_of_y_ob`).  All are at the
row's own rank `k`, with no rank step.

### §5. Coverage: the compound census and the essential dichotomy

* `LeftCompoundShape`, `RightCompoundShape` — the census as two disjunctions of
  the fresh shapes; `leftBranch_of_leftCompoundShape` and
  `rightBranch_of_rightCompoundShape` turn either into the corresponding branch.
* `cutFold_of_leftCompoundShape_of_notUses_right`,
  `cutFold_of_rightCompoundShape_of_notUses_left`,
  `cutFold_of_compoundShape_pair` — the fold at rank `k` from the left census
  (inner right premise passive), from the right census (inner left premise
  passive), and from both censuses at once (no passivity hypothesis).
* `compound_census_coverage` — the packaged coverage statement: the two censuses
  give the two branches, and every row has the exact dichotomy
  `CutFold ∨ Uses a (sCut R1 R2)` (`cutFold_or_essential`).

### §6. The next weight band at compound cut formulas

The stripe ladder's rung is stated at premise-weight sum `≤ 4`.  At **compound**
cut formulas the surviving family `ObstructedFive` is uniformly settled by
`GbMDLStripeSix`'s four constructor assemblies, so the rung becomes
unconditional on the compound side:

* `settled_of_obstructedFive_of_nonAtom` — every `ObstructedFive` member whose
  cut formula is not an atom is settled (case split on the constructor).
* `settled_of_premise_sum_le_four_of_nonAtom` — **the next band at compound cut
  formulas**: every cut whose premise weights sum to at most `4` and whose cut
  formula is not an atom is `Settled`.
* `settled_of_weight_le_ten_of_nonAtom` — the weight form (weight at most `10`).
* `cutResidual_atom_of_weight_le_ten` — hence every residual of weight at most
  `10` has an **atom** cut formula.  This is the sharpened boundary: the
  unresolved part of the weight-ten boundary is exactly the atom territory that
  `atom_case`/`HardShape` describes.
* `cutResidual_weight_ge_eleven_of_nonAtom` — the moved floor at compound cut
  formulas: a compound-headed residual has weight at least `11`.
* `nextBand_compound_census` — the assembly of the band, its weight form, the
  atom conclusion at weight `10`, and the `11` floor.

### §7. The first compound frontier instance

`gsA = (atom 2 → atom 3) → atom 0`, `gsC = □(atom 5)`, `gsΓ = [□⊥]`,
`gsΔ = [gsA, gsP, atom 5]` with `gsP = atom 2 → atom 2`.  The row is
kernel-checked: `gsL` (outer `→R` over `gsQ`), `gsR1` (`4` at `gsC` with the
tail `[□⊥]`), `gsR2` (`T` at `□⊥`), the inner cut and the full `SatClS` row data
(`gs_satClS`), the rank bounds and the rank equation (`gs_row_data`).  In this
row:

* `gsC ∉ sub gsA` and `gsC` is compound (`gsC_not_atom`);
* both inner premises are **passive** in the outer cut formula
  (`gs_passive`), so the fold at the row's rank holds by
  `cutFold_of_passive` as well as directly (`gs_cutFold`);
* the off-`sub a` closure **fails** (`gs_offSub_fails`): `atom 5 ∈ sub gsC`,
  `atom 5 ∉ sub gsA`, and `gsQ`'s explicit `→R` tail is `[atom 5]`;
* none of the fresh c-principal shapes applies to `gsC = □(atom 5)`:
  `boxAtom_not_fresh`.

So `□(atom p)` is the first named compound shape outside the fresh census; the
instance shows that its fold is not obstructed by the closure failure (the
passive closure supplies it) and pins the general essential frontier to the
tail discipline, exactly as for atom cut formulas.

## What remains, exactly

1. **The essential compound shape is open.**  For `c` compound, `c ∉ sub a`,
   essential use of `a`, and no fresh c-principal shape, nothing here decides
   the fold at rank `k`.  The rank route is not available
   (`scrk_cut_route_eq_of_rank_succ`: the canonical route through the cut on
   `a` has rank exactly `k + 1`), and the construction route through `Q`
   consumes the full `sub c` closure (`offSub_closure_iff_sub_c_closure`),
   which the row determines only on `sub a`.  The frontier member is the
   box-atom shape `c = □(atom p)` with `y ≠ atom p`, `c ∉ sub a`, plus the
   analogous `O(c₁/c₂)` shapes with `c₁ ≠ ⊥` and no matching left principal;
   `gbMDLGenShape_frontier_instance` below inhabits the passive side of that
   shape but not the essential side.
2. **The next band is not closed beyond compound cut formulas.**  At atom cut
   formulas the weight-ten boundary is `HardShape`, whose settled/residual split
   is the open question of `GbMDLStripeSix`/`GbMDLStripeSeven`; §6 shows that no
   residual below weight `11` can be compound-headed, so the remaining boundary
   is exactly the atom-headed one.
3. **Freshness is a real hypothesis.**  The `→L`-at-`c` right branch needs a
   foreign shared atom (`rightBranch_of_c_eq_atom_imp_of_fresh`); the naive
   both-branch shape `c = y → y` with `y` atomic is *not* closure-free, because
   the `→L` tail would have to carry the subformula `atom r` of `c`.  A
   freshness-free construction of these shapes would need a device that closes
   the `→L` premises without putting a formula of `sub c` in the tail — none is
   known.
4. **The general branch question is unchanged.**  The census adds the fresh
   c-principal families; the residual content of every route through `Q` remains
   the tail discipline over `sub c \ sub a` at `Q`
   (`q_closure_iff_off_sub`, `offSub_closure_independent`).

**Frontier sentence.**  Every one of the eighteen Q-free families is
`c`-generic and applies verbatim at compound `c`; the compound-specific
c-principal census adds five left, eight right and four both-branch fresh
shapes, with the exact freshness condition forced by the `→L`-at-`c` tail
discipline; the essential dichotomy is unchanged; at the next weight band
(premise sum `≤ 4`) compound cut formulas are uniformly settled, so every
residual of weight at most `10` has an atom cut formula and a compound-headed
residual has weight at least `11`; the remaining frontier is the essential
compound shape with no fresh principal, first inhabited on the passive side by
`□(atom 5)` where the off-`sub a` closure fails while the fold holds.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]`; the classical
choice enters through the stripe ladder's classical case splits
(`Classical.byContradiction` in `cutResidual_atom_of_weight_le_ten` and in the
imported `settled_or_obstructedFive_of_premise_sum_le_four`).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLGenShape

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLOpenCut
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
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLStripeFour
open Scripture.Vedic.GbMDLStripeFive
open Scripture.Vedic.GbMDLStripeSix

/-! ## 1. The compound predicate and the c-generic branch criteria -/

/-- A formula is *non-atomic* — the general-shape territory — when it is not an
atom.  Its constructors are exactly `⊥`, `→`, `□` and `O`. -/
def NonAtom (c : Formula) : Prop := ∀ p, c ≠ Formula.atom p

/-- The compound constructors. -/
theorem nonAtom_iff_cases {c : Formula} :
    NonAtom c ↔ c = Formula.bot ∨ (∃ x y, c = Formula.imp x y) ∨
      (∃ b, c = Formula.box b) ∨ (∃ φ ψ, c = Formula.ob φ ψ) := by
  constructor
  · intro h
    cases c with
    | atom p => exact absurd rfl (h p)
    | bot => exact Or.inl rfl
    | imp x y => exact Or.inr (Or.inl ⟨x, y, rfl⟩)
    | box b => exact Or.inr (Or.inr (Or.inl ⟨b, rfl⟩))
    | ob φ ψ => exact Or.inr (Or.inr (Or.inr ⟨φ, ψ, rfl⟩))
  · rintro (rfl | ⟨x, y, rfl⟩ | ⟨b, rfl⟩ | ⟨φ, ψ, rfl⟩) p
    · exact fun he => GbMDLStripeFour.atom_ne_bot he.symm
    · exact GbMDLStripeFour.imp_ne_atom
    · exact GbMDLStripeFour.box_ne_atom
    · exact GbMDLStripeFour.ob_ne_atom

theorem nonAtom_of_eq_bot {c : Formula} (h : c = Formula.bot) : NonAtom c :=
  fun p => h ▸ (fun he => GbMDLStripeFour.atom_ne_bot he.symm)

theorem nonAtom_of_eq_imp {c x y : Formula} (h : c = Formula.imp x y) : NonAtom c :=
  fun p => h ▸ GbMDLStripeFour.imp_ne_atom

theorem nonAtom_of_eq_box {c b : Formula} (h : c = Formula.box b) : NonAtom c :=
  fun p => h ▸ GbMDLStripeFour.box_ne_atom

theorem nonAtom_of_eq_ob {c φ ψ : Formula} (h : c = Formula.ob φ ψ) : NonAtom c :=
  fun p => h ▸ GbMDLStripeFour.ob_ne_atom

/-- **The generic left-branch criterion.**  A cut-free derivation whose explicit
tails are all empty is a left branch for every component, every rank and every
inner cut formula: saturation is `satCl_of_cutfree`, every `NoCopy` group and the
component are `emptyTails_noCopyAll`. -/
theorem leftBranch_of_cutfree_emptyTails {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {W : SDer true (x :: Γ) (y :: c :: Δ)}
    (hcut : cutCount W = 0) (htails : EmptyTails W) :
    LeftBranch S k Γ Δ a c x y := by
  refine ⟨W, ?_, satCl_of_cutfree W hcut, ?_, ?_, emptyTails_noCopyAll W htails⟩
  · rw [scrk_eq_zero_of_cutfree W hcut]; omega
  · intro b _
    exact emptyTails_noCopyAll (S := [b]) W htails b (List.mem_singleton_self b)
  · intro b _
    exact emptyTails_noCopyAll (S := [b]) W htails b (List.mem_singleton_self b)

/-- **The generic right-branch criterion.** -/
theorem rightBranch_of_cutfree_emptyTails {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {W : SDer true (x :: c :: Γ) (y :: Δ)}
    (hcut : cutCount W = 0) (htails : EmptyTails W) :
    RightBranch S k Γ Δ a c x y := by
  refine ⟨W, ?_, satCl_of_cutfree W hcut, ?_, ?_, emptyTails_noCopyAll W htails⟩
  · rw [scrk_eq_zero_of_cutfree W hcut]; omega
  · intro b _
    exact emptyTails_noCopyAll (S := [b]) W htails b (List.mem_singleton_self b)
  · intro b _
    exact emptyTails_noCopyAll (S := [b]) W htails b (List.mem_singleton_self b)

/-! ## 2. The eighteen-family census: the six context shapes collected -/

/-- The six context shapes of `GbMDLBranchBuild` §2, as one disjunction.  Each
disjunct closes **both** branches by a fresh, empty-tailed, cut-free
construction; none inspects the inner cut formula `c`. -/
def ContextShape (Γ Δ : List Formula) (x y : Formula) : Prop :=
  (∃ q, y = Formula.atom q ∧ Formula.atom q ∈ Γ) ∨
  (∃ p, x = Formula.atom p ∧ Formula.atom p ∈ y :: Δ) ∨
  (∃ p, x = Formula.atom p ∧ y = Formula.atom p) ∨
  Formula.bot ∈ Γ ∨
  Formula.box Formula.bot ∈ Γ ∨
  (∃ p, Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ)

/-- **The six context shapes give the left branch**, at every inner cut
formula. -/
theorem leftBranch_of_contextShape {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} (h : ContextShape Γ Δ x y) :
    LeftBranch S k Γ Δ a c x y := by
  rcases h with ⟨q, rfl, hq⟩ | ⟨p, rfl, hp⟩ | ⟨p, rfl, rfl⟩ | hb | hb | ⟨p, hp⟩
  · exact leftBranch_of_ax rfl (List.mem_cons_of_mem x hq)
  · exact leftBranch_of_ax_right rfl (mem_cons_of_mem_cons_of_mem hp)
  · exact leftBranch_of_ax rfl List.mem_cons_self
  · exact leftBranch_of_botL (List.mem_cons_of_mem x hb)
  · exact leftBranch_of_sT_bot (List.mem_cons_of_mem x hb)
  · exact leftBranch_of_selfImp (List.mem_cons_of_mem c hp)

/-- **The six context shapes give the right branch**, at every inner cut
formula. -/
theorem rightBranch_of_contextShape {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} (h : ContextShape Γ Δ x y) :
    RightBranch S k Γ Δ a c x y := by
  rcases h with ⟨q, rfl, hq⟩ | ⟨p, rfl, hp⟩ | ⟨p, rfl, rfl⟩ | hb | hb | ⟨p, hp⟩
  · exact rightBranch_of_ax rfl
      (List.mem_cons_of_mem x (List.mem_cons_of_mem c hq))
  · exact rightBranch_of_ax_right rfl hp
  · exact rightBranch_of_ax rfl List.mem_cons_self
  · exact rightBranch_of_botL (List.mem_cons_of_mem x (List.mem_cons_of_mem c hb))
  · exact rightBranch_of_sT_bot (List.mem_cons_of_mem x (List.mem_cons_of_mem c hb))
  · exact rightBranch_of_selfImp hp

/-- **The six context families, collected**: the branch pair and hence the fold
at rank `k`, for every component and every inner cut formula — in particular
every compound one.  This is the context half of the eighteen-family census in
one statement. -/
theorem cutFold_of_contextShape {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hctx : ContextShape Γ Δ x y) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_contextShape hctx)
    (rightBranch_of_contextShape hctx)

/-! ## 3. The compound-specific left branch families -/

/-- Left branch, `c = ⊥ → c₂`: `→R` at `c` over the explosive premise, empty
tails throughout. -/
theorem leftBranch_of_c_eq_bot_imp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} {c₂ : Formula} (hc : c = Formula.imp Formula.bot c₂) :
    LeftBranch S k Γ Δ a c x y := by
  subst c
  exact leftBranch_of_cutfree_emptyTails
    (W := (SDer.sImpR (x := Formula.bot) (y := c₂)
      (Γ := x :: Γ) (Δ := y :: Formula.imp Formula.bot c₂ :: Δ) (Δ₁ := [])
      (by simp) (fun z hz => by simp at hz)
      (SDer.botL (Γ := Formula.bot :: x :: Γ) (Δ := c₂ :: []) (by simp))
      : SDer true (x :: Γ) (y :: Formula.imp Formula.bot c₂ :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Left branch, `c = c₁ → atom r` with `atom r ∈ c₁ :: x :: Γ`: `→R` over the
initial sequent on `atom r`, empty tails. -/
theorem leftBranch_of_c_eq_imp_atom {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {c₁ : Formula} {r : Nat}
    (hc : c = Formula.imp c₁ (Formula.atom r))
    (hr : Formula.atom r ∈ c₁ :: x :: Γ) : LeftBranch S k Γ Δ a c x y := by
  subst c
  exact leftBranch_of_cutfree_emptyTails
    (W := (SDer.sImpR (x := c₁) (y := Formula.atom r)
      (Γ := x :: Γ) (Δ := y :: Formula.imp c₁ (Formula.atom r) :: Δ) (Δ₁ := [])
      (by simp) (fun z hz => by simp at hz)
      (SDer.ax (p := r) hr (by simp))
      : SDer true (x :: Γ) (y :: Formula.imp c₁ (Formula.atom r) :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Left branch, `c = □(p → p)`: rule `4` over `→R` of the initial sequent
`p ⊢ p`, empty tails. -/
theorem leftBranch_of_c_eq_box_selfImp {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {p : Nat}
    (hc : c = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))) :
    LeftBranch S k Γ Δ a c x y := by
  subst c
  exact leftBranch_of_cutfree_emptyTails
    (W := (SDer.sFour (b := Formula.imp (Formula.atom p) (Formula.atom p))
      (Γ := x :: Γ)
      (Δ := y :: Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)) :: Δ)
      (Γ₁ := []) (by simp) (fun z hz => by simp at hz)
      (SDer.sImpR (x := Formula.atom p) (y := Formula.atom p) (Γ := [])
        (Δ := [Formula.imp (Formula.atom p) (Formula.atom p)]) (Δ₁ := [])
        (by simp) (fun z hz => by simp at hz)
        (SDer.ax (p := p) (by simp) (by simp)))
      : SDer true (x :: Γ)
        (y :: Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)) :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Left branch, `c = □(⊥ → v)`: rule `4` over `→R` of the explosive premise,
empty tails. -/
theorem leftBranch_of_c_eq_box_impBot {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {v : Formula}
    (hc : c = Formula.box (Formula.imp Formula.bot v)) :
    LeftBranch S k Γ Δ a c x y := by
  subst c
  exact leftBranch_of_cutfree_emptyTails
    (W := (SDer.sFour (b := Formula.imp Formula.bot v) (Γ := x :: Γ)
      (Δ := y :: Formula.box (Formula.imp Formula.bot v) :: Δ)
      (Γ₁ := []) (by simp) (fun z hz => by simp at hz)
      (SDer.sImpR (x := Formula.bot) (y := v) (Γ := [])
        (Δ := [Formula.imp Formula.bot v]) (Δ₁ := [])
        (by simp) (fun z hz => by simp at hz) (SDer.botL (by simp)))
      : SDer true (x :: Γ) (y :: Formula.box (Formula.imp Formula.bot v) :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Left branch, `c = O(atom p/atom q)` with the same obligation formula in
`x :: Γ`: `Mon` over three initial sequents, empty tail. -/
theorem leftBranch_of_c_eq_ob {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {p q : Nat}
    (hc : c = Formula.ob (Formula.atom p) (Formula.atom q))
    (hb : Formula.ob (Formula.atom p) (Formula.atom q) ∈ x :: Γ) :
    LeftBranch S k Γ Δ a c x y := by
  subst c
  exact leftBranch_of_cutfree_emptyTails
    (W := (SDer.sMon (φ := Formula.atom p) (ψ := Formula.atom q)
      (θ := Formula.atom p) (χ := Formula.atom q)
      (Γ := x :: Γ) (Δ := y :: Formula.ob (Formula.atom p) (Formula.atom q) :: Δ)
      (Γ₁ := []) hb (by simp) (fun z hz => by simp at hz)
      (SDer.ax (p := p) (by simp) (by simp))
      (SDer.ax (p := q) (by simp) (by simp))
      (SDer.ax (p := q) (by simp) (by simp))
      : SDer true (x :: Γ)
        (y :: Formula.ob (Formula.atom p) (Formula.atom q) :: Δ)))
    (by simp) (by simp [EmptyTails])

/-! ## 4. The compound-specific right branch families -/

/-- Right branch, `c = ⊥`: `⊥L` in the branch's left context. -/
theorem rightBranch_of_c_eq_bot {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (hc : c = Formula.bot) :
    RightBranch S k Γ Δ a c x y := by
  subst c
  exact rightBranch_of_cutfree_emptyTails
    (W := (SDer.botL (Γ := x :: Formula.bot :: Γ) (Δ := y :: Δ) (by simp)
      : SDer true (x :: Formula.bot :: Γ) (y :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Right branch, `c = □⊥`: `T` over `⊥L`, empty tails. -/
theorem rightBranch_of_c_eq_box_bot {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (hc : c = Formula.box Formula.bot) : RightBranch S k Γ Δ a c x y := by
  subst c
  exact rightBranch_of_cutfree_emptyTails
    (W := (SDer.sT (b := Formula.bot)
      (Γ := x :: Formula.box Formula.bot :: Γ) (Δ := y :: Δ) (Γ₁ := [])
      (by simp) (fun z hz => by simp at hz) (SDer.botL (by simp))
      : SDer true (x :: Formula.box Formula.bot :: Γ) (y :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Right branch, `c = □(atom r)` and `y = atom r`: `T` over the initial
sequent, empty tails. -/
theorem rightBranch_of_c_eq_box_atom_of_y_atom {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {r : Nat}
    (hc : c = Formula.box (Formula.atom r)) (hy : y = Formula.atom r) :
    RightBranch S k Γ Δ a c x y := by
  subst c
  subst hy
  exact rightBranch_of_cutfree_emptyTails
    (W := (SDer.sT (b := Formula.atom r)
      (Γ := x :: Formula.box (Formula.atom r) :: Γ) (Δ := Formula.atom r :: Δ)
      (Γ₁ := []) (by simp) (fun z hz => by simp at hz)
      (SDer.ax (p := r) (by simp) (by simp))
      : SDer true (x :: Formula.box (Formula.atom r) :: Γ) (Formula.atom r :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Right branch, `c = □(p → p)` and `y = p → p`: `T` over `→R` of `p ⊢ p`,
empty tails. -/
theorem rightBranch_of_c_eq_box_selfImp_of_y {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {p : Nat}
    (hc : c = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)))
    (hy : y = Formula.imp (Formula.atom p) (Formula.atom p)) :
    RightBranch S k Γ Δ a c x y := by
  subst c
  subst hy
  exact rightBranch_of_cutfree_emptyTails
    (W := (SDer.sT (b := Formula.imp (Formula.atom p) (Formula.atom p))
      (Γ := x :: Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)) :: Γ)
      (Δ := Formula.imp (Formula.atom p) (Formula.atom p) :: Δ) (Γ₁ := [])
      (by simp) (fun z hz => by simp at hz)
      (SDer.sImpR (x := Formula.atom p) (y := Formula.atom p)
        (Γ := Formula.imp (Formula.atom p) (Formula.atom p) :: [])
        (Δ := Formula.imp (Formula.atom p) (Formula.atom p) :: Δ) (Δ₁ := [])
        (by simp) (fun z hz => by simp at hz)
        (SDer.ax (p := p) (by simp) (by simp)))
      : SDer true
        (x :: Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)) :: Γ)
        (Formula.imp (Formula.atom p) (Formula.atom p) :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Right branch, `c = □(⊥ → v)` and `y = ⊥ → v`: `T` over `→R` of the
explosive premise, empty tails. -/
theorem rightBranch_of_c_eq_box_impBot_of_y {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {v : Formula}
    (hc : c = Formula.box (Formula.imp Formula.bot v))
    (hy : y = Formula.imp Formula.bot v) :
    RightBranch S k Γ Δ a c x y := by
  subst c
  subst hy
  exact rightBranch_of_cutfree_emptyTails
    (W := (SDer.sT (b := Formula.imp Formula.bot v)
      (Γ := x :: Formula.box (Formula.imp Formula.bot v) :: Γ)
      (Δ := Formula.imp Formula.bot v :: Δ) (Γ₁ := [])
      (by simp) (fun z hz => by simp at hz)
      (SDer.sImpR (x := Formula.bot) (y := v)
        (Γ := Formula.imp Formula.bot v :: [])
        (Δ := Formula.imp Formula.bot v :: Δ) (Δ₁ := [])
        (by simp) (fun z hz => by simp at hz) (SDer.botL (by simp)))
      : SDer true (x :: Formula.box (Formula.imp Formula.bot v) :: Γ)
        (Formula.imp Formula.bot v :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Right branch, `c = O(⊥/c₂)`: `D₁` over `⊥L`, empty tail. -/
theorem rightBranch_of_c_eq_ob_bot {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {c₂ : Formula}
    (hc : c = Formula.ob Formula.bot c₂) : RightBranch S k Γ Δ a c x y := by
  subst c
  exact rightBranch_of_cutfree_emptyTails
    (W := (SDer.sD1 (φ := Formula.bot) (ψ := c₂)
      (Γ := x :: Formula.ob Formula.bot c₂ :: Γ) (Δ := y :: Δ) (Γ₁ := [])
      (by simp) (fun z hz => by simp at hz) (SDer.botL (by simp))
      : SDer true (x :: Formula.ob Formula.bot c₂ :: Γ) (y :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- Right branch, `c = y = O(atom p/atom q)`: `Mon` at `c` as the left
principal and `y` as the right principal, empty tail. -/
theorem rightBranch_of_c_eq_ob_of_y
    {S : List Formula} {k : Nat} {Γ Δ : List Formula} {a c x y : Formula} {p q : Nat}
    (hc : c = Formula.ob (Formula.atom p) (Formula.atom q))
    (hy : y = Formula.ob (Formula.atom p) (Formula.atom q)) :
    RightBranch S k Γ Δ a c x y := by
  subst c
  subst hy
  exact rightBranch_of_cutfree_emptyTails
    (W := (SDer.sMon (φ := Formula.atom p) (ψ := Formula.atom q)
      (θ := Formula.atom p) (χ := Formula.atom q)
      (Γ := x :: Formula.ob (Formula.atom p) (Formula.atom q) :: Γ)
      (Δ := Formula.ob (Formula.atom p) (Formula.atom q) :: Δ)
      (Γ₁ := []) (by simp) (by simp) (fun z hz => by simp at hz)
      (SDer.ax (p := p) (by simp) (by simp))
      (SDer.ax (p := q) (by simp) (by simp))
      (SDer.ax (p := q) (by simp) (by simp))
      : SDer true (x :: Formula.ob (Formula.atom p) (Formula.atom q) :: Γ)
        (Formula.ob (Formula.atom p) (Formula.atom q) :: Δ)))
    (by simp) (by simp [EmptyTails])

/-- **Right branch for `c = atom r → c₂` needs a foreign witness.**  The
`→L`-at-`c` row has an explicit tail containing the atom that closes both
premises; since `sub c` contains `c`'s antecedent and consequent, the tail must
be a **fresh** atom `q` — one that is in `x :: Γ` and in `y :: Δ`, and avoids
`sub c`, `sub a` and the component `S`.  The construction is the two-premise
`→L` with tail `[atom q]`, both premises initial on `q`. -/
theorem rightBranch_of_c_eq_atom_imp_of_fresh {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {c₂ : Formula} {r q : Nat}
    (hc : c = Formula.imp (Formula.atom r) c₂)
    (hqΓ : Formula.atom q ∈ x :: Γ) (hqΔ : Formula.atom q ∈ y :: Δ)
    (havC : Formula.atom q ∉ sub c) (havA : Formula.atom q ∉ sub a)
    (havS : Formula.atom q ∉ S) : RightBranch S k Γ Δ a c x y := by
  subst c
  refine ⟨(SDer.sImpL (x := Formula.atom r) (y := c₂)
    (Γ := x :: Formula.imp (Formula.atom r) c₂ :: Γ)
    (Δ := y :: Δ) (Γ₁ := [Formula.atom q])
    (by simp)
    (fun z hz => by
      rw [List.mem_singleton] at hz
      subst hz
      exact mem_cons_of_mem_cons_of_mem hqΓ)
    (SDer.ax (p := q) (by simp) (List.mem_cons_of_mem (Formula.atom r) hqΔ))
    (SDer.ax (p := q) (by simp) hqΔ)
    : SDer true (x :: Formula.imp (Formula.atom r) c₂ :: Γ) (y :: Δ)),
    by simp, by simp [SatCl], ?_, ?_, ?_⟩
  · intro b hb
    rw [noCopy_sImpL_iff]
    refine ⟨?_, noCopy_ax.mpr trivial, noCopy_ax.mpr trivial⟩
    intro hbq
    rw [List.mem_singleton] at hbq
    exact havC (hbq ▸ hb)
  · intro b hb
    rw [noCopy_sImpL_iff]
    refine ⟨?_, noCopy_ax.mpr trivial, noCopy_ax.mpr trivial⟩
    intro hbq
    rw [List.mem_singleton] at hbq
    exact havA (hbq ▸ hb)
  · intro b hb
    rw [noCopy_sImpL_iff]
    refine ⟨?_, noCopy_ax.mpr trivial, noCopy_ax.mpr trivial⟩
    intro hbq
    rw [List.mem_singleton] at hbq
    exact havS (hbq ▸ hb)

/-! ## 5. The compound folds, left lane: fresh left branch, passive right
premise -/

theorem cutFold_of_c_eq_bot_imp_of_notUses_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula} {c₂ : Formula}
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
    (hc : c = Formula.imp Formula.bot c₂) (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_c_eq_bot_imp hc) hnot

theorem cutFold_of_c_eq_imp_atom_of_notUses_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c c₁ : Formula} {r : Nat}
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
    (hc : c = Formula.imp c₁ (Formula.atom r))
    (hr : Formula.atom r ∈ c₁ :: x :: Γ)
    (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_c_eq_imp_atom hc hr) hnot

theorem cutFold_of_c_eq_box_selfImp_of_notUses_right {S : List Formula} {k : Nat}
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
    (hc : c = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)))
    (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_c_eq_box_selfImp hc) hnot

theorem cutFold_of_c_eq_box_impBot_of_notUses_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula} {v : Formula}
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
    (hc : c = Formula.box (Formula.imp Formula.bot v))
    (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_c_eq_box_impBot hc) hnot

theorem cutFold_of_c_eq_ob_of_notUses_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula} {p q : Nat}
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
    (hc : c = Formula.ob (Formula.atom p) (Formula.atom q))
    (hb : Formula.ob (Formula.atom p) (Formula.atom q) ∈ x :: Γ)
    (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_c_eq_ob hc hb) hnot

/-! ## 6. The compound folds, right lane: fresh right branch, passive left
premise -/

theorem cutFold_of_c_eq_bot_of_notUses_left {S : List Formula} {k : Nat}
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
    (hc : c = Formula.bot) (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_eq_bot hc) hnot

theorem cutFold_of_c_eq_box_bot_of_notUses_left {S : List Formula} {k : Nat}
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
    (hc : c = Formula.box Formula.bot) (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_eq_box_bot hc) hnot

theorem cutFold_of_c_eq_box_atom_of_notUses_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula} {r : Nat}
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
    (hc : c = Formula.box (Formula.atom r)) (hy : y = Formula.atom r)
    (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_eq_box_atom_of_y_atom hc hy) hnot

theorem cutFold_of_c_eq_box_selfImp_of_y_of_notUses_left {S : List Formula} {k : Nat}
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
    (hc : c = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)))
    (hy : y = Formula.imp (Formula.atom p) (Formula.atom p))
    (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_eq_box_selfImp_of_y hc hy) hnot

theorem cutFold_of_c_eq_box_impBot_of_y_of_notUses_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula} {v : Formula}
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
    (hc : c = Formula.box (Formula.imp Formula.bot v))
    (hy : y = Formula.imp Formula.bot v)
    (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_eq_box_impBot_of_y hc hy) hnot

theorem cutFold_of_c_eq_atom_imp_of_fresh_of_notUses_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c c₂ : Formula} {r q : Nat}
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
    (hc : c = Formula.imp (Formula.atom r) c₂)
    (hqΓ : Formula.atom q ∈ x :: Γ) (hqΔ : Formula.atom q ∈ y :: Δ)
    (havC : Formula.atom q ∉ sub c) (havA : Formula.atom q ∉ sub a)
    (havS : Formula.atom q ∉ S)
    (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_eq_atom_imp_of_fresh hc hqΓ hqΔ havC havA havS)
    hnot

theorem cutFold_of_c_eq_ob_bot_of_notUses_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula} {c₂ : Formula}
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
    (hc : c = Formula.ob Formula.bot c₂) (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hR hrank (rightBranch_of_c_eq_ob_bot hc) hnot

/-! ## 7. The compound folds, both lanes: no passivity hypothesis -/

/-- Both branches for `c = atom r₁ → atom r₂` with `atom r₂ ∈ atom r₁ :: x :: Γ`
(the left branch) and a fresh atom `q` (the right branch).  This is the
freshness-corrected form of the `c = y → y` shape. -/
theorem cutFold_of_c_eq_atom_imp_atom_of_fresh {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula} {r₁ r₂ q : Nat}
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
    (hc : c = Formula.imp (Formula.atom r₁) (Formula.atom r₂))
    (hr : Formula.atom r₂ ∈ Formula.atom r₁ :: x :: Γ)
    (hqΓ : Formula.atom q ∈ x :: Γ) (hqΔ : Formula.atom q ∈ y :: Δ)
    (havC : Formula.atom q ∉ sub c) (havA : Formula.atom q ∉ sub a)
    (havS : Formula.atom q ∉ S) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_c_eq_imp_atom hc hr)
    (rightBranch_of_c_eq_atom_imp_of_fresh hc hqΓ hqΔ havC havA havS)

/-- Both branches for `c = □(p → p)` with `y = p → p`. -/
theorem cutFold_of_c_eq_box_selfImp_of_y {S : List Formula} {k : Nat}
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
    (hc : c = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)))
    (hy : y = Formula.imp (Formula.atom p) (Formula.atom p)) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_c_eq_box_selfImp hc)
    (rightBranch_of_c_eq_box_selfImp_of_y hc hy)

/-- Both branches for `c = □(⊥ → v)` with `y = ⊥ → v`. -/
theorem cutFold_of_c_eq_box_impBot_of_y {S : List Formula} {k : Nat}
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
    (hc : c = Formula.box (Formula.imp Formula.bot v))
    (hy : y = Formula.imp Formula.bot v) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_c_eq_box_impBot hc)
    (rightBranch_of_c_eq_box_impBot_of_y hc hy)

/-- Both branches for `c = y = O(atom p/atom q)` with the same obligation in
`x :: Γ`. -/
theorem cutFold_of_c_eq_ob_of_y_ob {S : List Formula} {k : Nat}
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
    (hc : c = Formula.ob (Formula.atom p) (Formula.atom q))
    (hy : y = Formula.ob (Formula.atom p) (Formula.atom q))
    (hb : Formula.ob (Formula.atom p) (Formula.atom q) ∈ x :: Γ) :
    CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank
    (leftBranch_of_c_eq_ob hc hb)
    (rightBranch_of_c_eq_ob_of_y hc hy)

/-! ## 8. Coverage: the compound census and the essential dichotomy -/

/-- The left-census disjunction: the five fresh left-branch shapes. -/
def LeftCompoundShape (c x : Formula) (Γ : List Formula) : Prop :=
  (∃ c₂, c = Formula.imp Formula.bot c₂) ∨
  (∃ c₁ r, c = Formula.imp c₁ (Formula.atom r) ∧
    Formula.atom r ∈ c₁ :: x :: Γ) ∨
  (∃ p, c = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p))) ∨
  (∃ v, c = Formula.box (Formula.imp Formula.bot v)) ∨
  (∃ p q, c = Formula.ob (Formula.atom p) (Formula.atom q) ∧
    Formula.ob (Formula.atom p) (Formula.atom q) ∈ x :: Γ)

/-- The right-census disjunction: the eight fresh right-branch shapes
(including the fresh-atom `→L`-at-`c` family and the `O`/`y` family). -/
def RightCompoundShape (a c x y : Formula) (Γ Δ S : List Formula) : Prop :=
  c = Formula.bot ∨
  c = Formula.box Formula.bot ∨
  (∃ r, c = Formula.box (Formula.atom r) ∧ y = Formula.atom r) ∨
  (∃ p, c = Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)) ∧
    y = Formula.imp (Formula.atom p) (Formula.atom p)) ∨
  (∃ v, c = Formula.box (Formula.imp Formula.bot v) ∧
    y = Formula.imp Formula.bot v) ∨
  (∃ c₂ r q, c = Formula.imp (Formula.atom r) c₂ ∧
    Formula.atom q ∈ x :: Γ ∧ Formula.atom q ∈ y :: Δ ∧
    Formula.atom q ∉ sub c ∧ Formula.atom q ∉ sub a ∧ Formula.atom q ∉ S) ∨
  (∃ c₂, c = Formula.ob Formula.bot c₂) ∨
  (∃ p q, c = Formula.ob (Formula.atom p) (Formula.atom q) ∧
    y = Formula.ob (Formula.atom p) (Formula.atom q))

/-- **The left census**: every compound left shape gives the left branch. -/
theorem leftBranch_of_leftCompoundShape {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : LeftCompoundShape c x Γ) : LeftBranch S k Γ Δ a c x y := by
  rcases h with ⟨c₂, hc⟩ | ⟨c₁, r, hc, hr⟩ | ⟨p, hc⟩ | ⟨v, hc⟩ | ⟨p, q, hc, hb⟩
  · exact leftBranch_of_c_eq_bot_imp hc
  · exact leftBranch_of_c_eq_imp_atom hc hr
  · exact leftBranch_of_c_eq_box_selfImp hc
  · exact leftBranch_of_c_eq_box_impBot hc
  · exact leftBranch_of_c_eq_ob hc hb

/-- **The right census**: every compound right shape gives the right branch. -/
theorem rightBranch_of_rightCompoundShape {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : RightCompoundShape a c x y Γ Δ S) : RightBranch S k Γ Δ a c x y := by
  rcases h with hc | hc | ⟨r, hc, hy⟩ | ⟨p, hc, hy⟩ | ⟨v, hc, hy⟩ |
    ⟨c₂, r, q, hc, hqΓ, hqΔ, havC, havA, havS⟩ | ⟨c₂, hc⟩ | ⟨p, q, hc, hy⟩
  · exact rightBranch_of_c_eq_bot hc
  · exact rightBranch_of_c_eq_box_bot hc
  · exact rightBranch_of_c_eq_box_atom_of_y_atom hc hy
  · exact rightBranch_of_c_eq_box_selfImp_of_y hc hy
  · exact rightBranch_of_c_eq_box_impBot_of_y hc hy
  · exact rightBranch_of_c_eq_atom_imp_of_fresh hc hqΓ hqΔ havC havA havS
  · exact rightBranch_of_c_eq_ob_bot hc
  · exact rightBranch_of_c_eq_ob_of_y hc hy

/-- **Coverage, left lane**: the left census and a passive inner right premise
give the fold at the row's rank. -/
theorem cutFold_of_leftCompoundShape_of_notUses_right {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (h : LeftCompoundShape c x Γ)
    (hnot : ¬ Uses a R2) : CutFold S k Γ Δ c :=
  cutFold_of_leftBranch_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2 hS hR hrank
    (leftBranch_of_leftCompoundShape h) hnot

/-- **Coverage, right lane**: the right census and a passive inner left premise
give the fold at the row's rank. -/
theorem cutFold_of_rightCompoundShape_of_notUses_left {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (h : RightCompoundShape a c x y Γ Δ S)
    (hnot : ¬ Uses a R1) : CutFold S k Γ Δ c :=
  cutFold_of_rightBranch_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hR hrank
    (rightBranch_of_rightCompoundShape h) hnot

/-- **Coverage, both lanes**: if both censuses apply, the fold at rank `k` holds
with no passivity hypothesis at all (the branch pair route). -/
theorem cutFold_of_compoundShape_pair {S : List Formula} {k : Nat}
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
    (hrank : rank a = k + 1) (hL : LeftCompoundShape c x Γ)
    (hR' : RightCompoundShape a c x y Γ Δ S) : CutFold S k Γ Δ c :=
  cutFold_of_sImpL_root_of_branch ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hR hrank (leftBranch_of_leftCompoundShape hL)
    (rightBranch_of_rightCompoundShape hR')

/-- **The packaged coverage statement.**  The left and right censuses produce the
two branches; the branch pair closes the fold; and the row's exact dichotomy is
`CutFold ∨ Uses a (sCut R1 R2)`.  Nothing here needs `c` atomic. -/
theorem compound_census_coverage {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    {L : SDer true Γ (a :: Δ)}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k) :
    (LeftCompoundShape c x Γ → LeftBranch S k Γ Δ a c x y) ∧
    (RightCompoundShape a c x y Γ Δ S → RightBranch S k Γ Δ a c x y) ∧
    (CutFold S k Γ Δ c ∨ Uses a (SDer.sCut rfl R1 R2)) :=
  ⟨leftBranch_of_leftCompoundShape, rightBranch_of_rightCompoundShape,
    cutFold_or_essential hS hR⟩

/-- **The dichotomy at compound `c`.**  Restated from
`GbMDLCutRoot.cutFold_or_essential`: for a non-atomic inner cut formula the fold
at the row's rank holds, or `a` is used essentially by the inner cut. -/
theorem cutFold_or_essential_of_nonAtom {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k) (hc : NonAtom c) :
    CutFold S k Γ Δ c ∨ Uses a (SDer.sCut rfl R1 R2) :=
  cutFold_or_essential hS hR

/-! ## 9. The next weight band at compound cut formulas -/

/-- **Every `ObstructedFive` member at a non-atomic cut formula is settled.**
Case split on the four compound constructors; the four constructor assemblies of
`GbMDLStripeSix` supply the verdict. -/
theorem settled_of_obstructedFive_of_nonAtom {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (h : ObstructedFive u v) (ha : NonAtom a) :
    Settled (SDer.sCut rfl u v) := by
  cases a with
  | atom p => exact absurd rfl (ha p)
  | bot => exact settled_of_obstructedFive_of_bot h
  | imp x y => exact settled_of_obstructedFive_of_imp h rfl
  | box b => exact settled_of_obstructedFive_of_box h
  | ob φ ψ => exact settled_of_obstructedFive_of_ob h

/-- **The next band for compound cut formulas**: premise-weight sum at most `4`
forces `Settled` — the shrunk family is empty at non-atomic cut formulas. -/
theorem settled_of_premise_sum_le_four_of_nonAtom {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ))
    (v : SDer true (a :: Γ) Δ) (h : weight u + weight v ≤ 4) (ha : NonAtom a) :
    Settled (SDer.sCut hc u v) :=
  (settled_or_obstructedFive_of_premise_sum_le_four u v h).elim id
    (fun ho => settled_of_obstructedFive_of_nonAtom ho ha)

/-- The weight form: every cut of weight at most `10` with a non-atomic cut
formula is settled. -/
theorem settled_of_weight_le_ten_of_nonAtom {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 10) (ha : NonAtom a) :
    Settled (SDer.sCut hc u v) := by
  refine settled_of_premise_sum_le_four_of_nonAtom u v ?_ ha
  rw [weight_sCut hc] at hw
  omega

/-- **Every residual of weight at most `10` has an atom cut formula.**  This is
the sharpened ten-boundary: the unresolved part is exactly the atom territory of
`atom_case`/`HardShape`. -/
theorem cutResidual_atom_of_weight_le_ten {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (hw : weight (SDer.sCut hc u v) ≤ 10) :
    ∃ p, a = Formula.atom p := by
  apply Classical.byContradiction
  intro hno
  have ha : NonAtom a := fun p he => hno ⟨p, he⟩
  exact hR.not_settled (settled_of_weight_le_ten_of_nonAtom hw ha)

/-- **The moved floor at compound cut formulas**: a compound-headed residual has
weight at least `11`. -/
theorem cutResidual_weight_ge_eleven_of_nonAtom {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (ha : NonAtom a) :
    11 ≤ weight (SDer.sCut hc u v) := by
  apply Classical.byContradiction
  intro h
  have hw : weight (SDer.sCut hc u v) ≤ 10 := by omega
  exact hR.not_settled (settled_of_weight_le_ten_of_nonAtom hw ha)

/-- **The next band, assembled.**  Records the band at premise sum `4`, its
weight form, the atom conclusion at weight `10`, and the `11` floor for
compound-headed residuals. -/
theorem nextBand_compound_census :
    (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
      (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ),
      weight u + weight v ≤ 4 → NonAtom a → Settled (SDer.sCut hc u v)) ∧
    (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
      {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
      weight (SDer.sCut hc u v) ≤ 10 → NonAtom a → Settled (SDer.sCut hc u v)) ∧
    (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
      {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
      CutResidual hc u v → weight (SDer.sCut hc u v) ≤ 10 →
        ∃ p, a = Formula.atom p) ∧
    (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
      {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
      CutResidual hc u v → NonAtom a → 11 ≤ weight (SDer.sCut hc u v)) :=
  ⟨fun u v h ha => settled_of_premise_sum_le_four_of_nonAtom u v h ha,
    fun hw ha => settled_of_weight_le_ten_of_nonAtom hw ha,
    fun hR hw => cutResidual_atom_of_weight_le_ten hR hw,
    fun hR ha => cutResidual_weight_ge_eleven_of_nonAtom hR ha⟩

/-! ## 10. The first compound frontier instance: `c = □(atom 5)` -/

/-- The outer cut formula `(atom 2 → atom 3) → atom 0`. -/
abbrev gsA : Formula :=
  Formula.imp (Formula.imp (Formula.atom 2) (Formula.atom 3)) (Formula.atom 0)

/-- The antecedent of `gsA`. -/
abbrev gsX : Formula := Formula.imp (Formula.atom 2) (Formula.atom 3)

/-- The consequent of `gsA`. -/
abbrev gsY : Formula := Formula.atom 0

/-- The auxiliary implication `atom 2 → atom 2` (not a subformula of `gsA`). -/
abbrev gsP : Formula := Formula.imp (Formula.atom 2) (Formula.atom 2)

/-- The compound inner cut formula `□(atom 5)`. -/
abbrev gsC : Formula := Formula.box (Formula.atom 5)

/-- The left context `[□⊥]`. -/
abbrev gsΓ : List Formula := [Formula.box Formula.bot]

/-- The right context `[gsA, gsP, atom 5]`. -/
abbrev gsΔ : List Formula := [gsA, gsP, Formula.atom 5]

/-- The outer `→R` premise's right context `[gsP, atom 5]`. -/
abbrev gsΔ₁ : List Formula := [gsP, Formula.atom 5]

/-- The tail-copying `→R` premise: the `→R` at `gsP` has explicit tail
`[atom 5]`, which is the witness of the closure failure. -/
abbrev gsQ : SDer true (gsX :: gsΓ) (gsY :: gsΔ₁) :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2)
    (Γ := gsX :: gsΓ) (Δ := gsY :: gsΔ₁) (Δ₁ := [Formula.atom 5])
    (by simp [gsP, gsY, gsΔ₁]) (by simp)
    (SDer.ax (p := 2) (by simp) (by simp))

/-- The outer left premise: `→R` at `gsA` over `gsQ`. -/
abbrev gsL : SDer true gsΓ (gsA :: gsΔ) :=
  SDer.sImpR (x := gsX) (y := gsY) (Γ := gsΓ) (Δ := gsA :: gsΔ)
    (Δ₁ := gsΔ₁)
    (by simp [gsA, gsΔ]) (by simp [gsA, gsΔ, gsΔ₁, gsP]) gsQ

/-- The shared `4`-premise: `T` at `□⊥` over `⊥L`, deriving `[atom 5]` from the
boxed tail `[□⊥]`. -/
abbrev gsPrem : SDer true [Formula.box Formula.bot] [Formula.atom 5] :=
  SDer.sT (b := Formula.bot) (Γ := [Formula.box Formula.bot])
    (Δ := [Formula.atom 5]) (Γ₁ := []) (by simp) (by simp)
    (SDer.botL (by simp))

/-- The inner left premise: `4` at `gsC` with the boxed tail `[□⊥]`. -/
abbrev gsR1 : SDer true (gsA :: gsΓ) (gsC :: gsΔ) :=
  SDer.sFour (b := Formula.atom 5) (Γ := gsA :: gsΓ) (Δ := gsC :: gsΔ)
    (Γ₁ := [Formula.box Formula.bot]) (by simp [gsC])
    (by
      intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      rw [mem_boxes]
      exact ⟨by simp [gsΓ], rfl⟩) gsPrem

/-- The inner right premise: `T` at `□⊥` over `⊥L`. -/
abbrev gsR2 : SDer true (gsC :: gsA :: gsΓ) gsΔ :=
  SDer.sT (b := Formula.bot) (Γ := gsC :: gsA :: gsΓ) (Δ := gsΔ) (Γ₁ := [])
    (by simp [gsΓ]) (by simp) (SDer.botL (by simp))

/-- The fold's first premise: `4` at `gsC` from `gsΓ`. -/
abbrev gsU1 : SDer true gsΓ (gsC :: gsΔ) :=
  SDer.sFour (b := Formula.atom 5) (Γ := gsΓ) (Δ := gsC :: gsΔ)
    (Γ₁ := [Formula.box Formula.bot]) (by simp [gsC])
    (by
      intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      rw [mem_boxes]
      exact ⟨by simp [gsΓ], rfl⟩) gsPrem

/-- The fold's second premise: `T` at `□⊥` from `gsC :: gsΓ`. -/
abbrev gsU2 : SDer true (gsC :: gsΓ) gsΔ :=
  SDer.sT (b := Formula.bot) (Γ := gsC :: gsΓ) (Δ := gsΔ) (Γ₁ := [])
    (by simp [gsΓ]) (by simp) (SDer.botL (by simp))

/-- The subformulas of `gsC`. -/
theorem gs_sub_c (b : Formula) (hb : b ∈ sub gsC) :
    b = gsC ∨ b = Formula.atom 5 := by
  simpa [gsC, sub] using hb

/-- The subformulas of `gsA`. -/
theorem gs_sub_a (b : Formula) (hb : b ∈ sub gsA) :
    b = gsA ∨ b = gsX ∨ b = Formula.atom 2 ∨ b = Formula.atom 3 ∨
      b = Formula.atom 0 := by
  simpa [gsA, gsX, sub] using hb

theorem gs_nc_U1 : ∀ b ∈ sub gsC, NoCopy b gsU1 := by
  intro b hb
  rcases gs_sub_c b hb with rfl | rfl
  · rw [noCopy_sFour_iff]
    refine ⟨?_, ?_⟩
    · simp [gsC]
    · rw [noCopy_sT_iff]; simp [noCopy_botL]
  · rw [noCopy_sFour_iff]
    refine ⟨?_, ?_⟩
    · simp
    · rw [noCopy_sT_iff]; simp [noCopy_botL]

theorem gs_nc_U2 : ∀ b ∈ sub gsC, NoCopy b gsU2 := by
  intro b hb
  rcases gs_sub_c b hb with rfl | rfl
  · rw [noCopy_sT_iff]; simp [noCopy_botL]
  · rw [noCopy_sT_iff]; simp [noCopy_botL]

theorem gs_nc_R1 : ∀ b ∈ sub gsC, NoCopy b gsR1 := by
  intro b hb
  rcases gs_sub_c b hb with rfl | rfl
  · rw [noCopy_sFour_iff]
    refine ⟨?_, ?_⟩
    · simp [gsC]
    · rw [noCopy_sT_iff]; simp [noCopy_botL]
  · rw [noCopy_sFour_iff]
    refine ⟨?_, ?_⟩
    · simp
    · rw [noCopy_sT_iff]; simp [noCopy_botL]

theorem gs_nc_R2 : ∀ b ∈ sub gsC, NoCopy b gsR2 := by
  intro b hb
  rcases gs_sub_c b hb with rfl | rfl
  · rw [noCopy_sT_iff]; simp [noCopy_botL]
  · rw [noCopy_sT_iff]; simp [noCopy_botL]

/-- **The fold at the row's rank `k = 1`.** -/
theorem gs_cutFold : CutFold [] 1 gsΓ gsΔ gsC := by
  refine ⟨gsU1, gsU2, ?_, ?_, ?_, ?_, fun b hb => ⟨gs_nc_U1 b hb, gs_nc_U2 b hb⟩,
    ?_, ?_⟩
  · simp [gsU1]
  · simp [gsU2]
  · simp [gsU1, gsPrem, SatCl]
  · simp [gsU2, SatCl]
  · intro b hb; simp at hb
  · intro b hb; simp at hb

theorem gs_satCl_L : SatCl gsL := by
  simp [gsL, gsQ, SatCl]

theorem gs_satCl_R1 : SatCl gsR1 := by
  simp [gsR1, gsPrem, SatCl]

theorem gs_satCl_R2 : SatCl gsR2 := by
  simp [gsR2, SatCl]

theorem gs_satCl_inner : SatCl (SDer.sCut rfl gsR1 gsR2) :=
  (satCl_cut rfl gsR1 gsR2).mpr
    ⟨fun b hb => ⟨gs_nc_R1 b hb, gs_nc_R2 b hb⟩, gs_satCl_R1, gs_satCl_R2⟩

/-- Every subformula of `gsA` is avoided by `gsL`'s explicit tail. -/
theorem gs_nc_L_of_subA : ∀ b ∈ sub gsA, NoCopy b gsL := by
  intro b hb
  rw [noCopy_sImpR_iff]
  refine ⟨?_, ?_⟩
  · intro hmem
    rcases gs_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;>
      simp [gsΔ₁, gsA, gsX, gsP] at hmem
  · rw [noCopy_sImpR_iff]
    refine ⟨?_, noCopy_ax.mpr trivial⟩
    intro hmem
    rcases gs_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;> simp at hmem

/-- Every subformula of `gsA` is avoided by the inner cut. -/
theorem gs_nc_inner_of_subA : ∀ b ∈ sub gsA,
    NoCopy b (SDer.sCut rfl gsR1 gsR2) := by
  intro b hb
  rw [noCopy_sCut_iff]
  refine ⟨?_, ?_⟩
  · rw [noCopy_sFour_iff]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases gs_sub_a b hb with rfl | rfl | rfl | rfl | rfl <;> simp at hmem
    · rw [noCopy_sT_iff]; simp [noCopy_botL]
  · rw [noCopy_sT_iff]; simp [noCopy_botL]

/-- **The row's full `SatClS` data.** -/
theorem gs_satClS : SatClS [] (SDer.sCut rfl gsL (SDer.sCut rfl gsR1 gsR2)) := by
  refine ⟨?_, fun b hb => by simp at hb⟩
  exact (satCl_cut rfl gsL (SDer.sCut rfl gsR1 gsR2)).mpr
    ⟨fun b hb => ⟨gs_nc_L_of_subA b hb, gs_nc_inner_of_subA b hb⟩,
      gs_satCl_L, gs_satCl_inner⟩

theorem gs_scrk_L : scrk gsL = 0 := by
  simp [gsL, gsQ]

/-- The inner cut's cut rank is the rank of its cut formula `□(atom 5)`, i.e.
`1`: the inner cut's premises are cut-free but the cut formula still counts. -/
theorem gs_scrk_inner : scrk (SDer.sCut rfl gsR1 gsR2) = 1 := by
  simp [gsR1, gsR2, gsPrem, gsC]

theorem gs_rank : rank gsA = 1 + 1 := by
  simp [gsA, gsX]

/-- **The row data at the compound instance**: the full `SatClS`, both rank
bounds at `k = 1`, and the rank equation. -/
theorem gs_row_data :
    SatClS [] (SDer.sCut rfl gsL (SDer.sCut rfl gsR1 gsR2)) ∧
      scrk gsL ≤ 1 ∧ scrk (SDer.sCut rfl gsR1 gsR2) ≤ 1 ∧
      rank gsA = 1 + 1 :=
  ⟨gs_satClS, by rw [gs_scrk_L]; omega, by rw [gs_scrk_inner]; omega, gs_rank⟩

/-- Both inner premises are passive in the outer cut formula, so the instance is
on the passive side of the dichotomy. -/
theorem gs_passive : ¬ Uses gsA gsR1 ∧ ¬ Uses gsA gsR2 := by
  constructor
  · simp [gsR1, gsPrem, Uses, gsA, gsC]
  · simp [gsR2, Uses, gsA]

/-- **The off-`sub a` closure fails** at the compound instance: `atom 5` is a
subformula of `gsC`, is not a subformula of `gsA`, and is copied by `gsQ`'s
explicit `→R` tail. -/
theorem gs_offSub_fails :
    ¬ (∀ b ∈ sub gsC, b ∉ sub gsA → NoCopy b gsQ) := by
  intro h
  have hmem : Formula.atom 5 ∈ sub gsC := by
    rw [gsC]; simp [sub]
  have hnotA : Formula.atom 5 ∉ sub gsA := by
    simp [gsA, gsX, sub]
  have hnc := h _ hmem hnotA
  rw [noCopy_sImpR_iff] at hnc
  exact hnc.1 (by simp)

theorem gsC_not_atom : ∀ p, gsC ≠ Formula.atom p :=
  nonAtom_of_eq_box rfl

theorem gsC_not_sub_A : gsC ∉ sub gsA := by
  simp [gsA, gsX, gsC, sub]

/-- `□(atom p)` is outside the fresh c-principal shapes of the census. -/
theorem boxAtom_not_fresh (p : Nat) :
    (∀ x y, Formula.box (Formula.atom p) ≠ Formula.imp x y) ∧
      (∀ φ ψ, Formula.box (Formula.atom p) ≠ Formula.ob φ ψ) ∧
      Formula.box (Formula.atom p) ≠ Formula.box Formula.bot ∧
      (∀ q, Formula.box (Formula.atom p) ≠
        Formula.box (Formula.imp (Formula.atom q) (Formula.atom q))) ∧
      (∀ v, Formula.box (Formula.atom p) ≠
        Formula.box (Formula.imp Formula.bot v)) := by
  refine ⟨fun x y => by simp, fun φ ψ => by simp, by simp, fun q => by simp,
    fun v => by simp⟩

/-- **The compound frontier instance, assembled.**  A row with compound inner
cut formula `□(atom 5)` outside `sub gsA`, full `SatClS` data at `k = 1`, both
inner premises passive, the fold at the row's rank, and the off-`sub a` closure
failing.  This is the compound analogue of `es_offSub_boundary`: the closure is
sufficient but not necessary, already at a compound cut formula. -/
theorem gbMDLGenShape_frontier_instance :
    SatClS [] (SDer.sCut rfl gsL (SDer.sCut rfl gsR1 gsR2)) ∧
      scrk gsL ≤ 1 ∧ scrk (SDer.sCut rfl gsR1 gsR2) ≤ 1 ∧
      rank gsA = 1 + 1 ∧
      NonAtom gsC ∧ gsC ∉ sub gsA ∧
      (¬ Uses gsA gsR1 ∧ ¬ Uses gsA gsR2) ∧
      CutFold [] 1 gsΓ gsΔ gsC ∧
      ¬ (∀ b ∈ sub gsC, b ∉ sub gsA → NoCopy b gsQ) :=
  ⟨gs_satClS, by rw [gs_scrk_L]; omega, by rw [gs_scrk_inner]; omega, gs_rank,
    gsC_not_atom, gsC_not_sub_A, gs_passive, gs_cutFold, gs_offSub_fails⟩

end Scripture.Vedic.GbMDLGenShape
