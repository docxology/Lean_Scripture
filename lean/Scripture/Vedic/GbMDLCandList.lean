import Scripture.Vedic.GbMDLBranchTerm

/-!
# Layer 3 — GbMDL: the uniform finite cut-candidate list

`GbMDLBranchBound` proved that every branch closed form `BranchClosed U k Γ Δ`
admits *some* finite cut-candidate list (`branchClosed_iff_exists_branchClosedA`)
and that the bounded recursion `BranchClosedA A U k Γ Δ` is decidable at every
finite `A` (`GbMDLBranchTerm.branchClosedA_decidable`), but it left the gap
between the two: the selection of `A` was derivation-dependent
(`branchClosedA_exists` collects the cut formulas actually occurring in a
derivation), and the exact criterion `BranchClosed`/`LeftBranch` is only decided
once a list `A` *computed from the inputs* works at the instance
(`branchClosed_decidable_of_bound`, `leftBranch_decidable_of_bound`).

This module closes that gap.  The uniform list is

`candList U Γ Δ k = genForms k (endAtoms U Γ Δ ++ [freshAt (endAtoms U Γ Δ)])`

— **every** formula of rank at most `k` over the atoms occurring in `U`, `Γ`, `Δ`
together with one fresh atom.  The key is not a cut-reduction on derivations but
the **collapse of fresh atoms**:

* `substAtom f` is the structural atom substitution; it preserves `rank`
  (`rank_substAtom`) and commutes with the subformula closure (`sub_substAtom`),
  and the atoms of a substituted formula are the substituted atoms of the
  original (`atoms_substAtom`).
* `collapse L r` fixes the atoms of `L` and sends every other atom to `r`; with
  `r ∉ L` it satisfies `collapse L r p ∈ L ↔ p ∈ L` (`collapse_mem_iff`).
  Hence any formula whose atoms all lie in `L` is fixed
  (`substAtom_eq_self_of_atomsIn`), and conversely a substituted formula whose
  atoms lie in `L` came from a formula whose atoms lie in `L`
  (`atomsIn_of_subst`).
* `branchClosedA_map` (**the substitution lemma**): for every state the recursion
  can reach, the only formulas that are *not* fixed by the collapse are
  subformulas of the cut formulas on the branch, hence lie in the accumulated
  forbidden alphabet `U ++ V`.  Consequently the canonical tails commute with
  the substitution (`map_keepNot`), and mapping the whole derivation along
  `substAtom (collapse L r)` yields a bounded witness at the mapped candidate
  list, the same rank and the mapped contexts — with `V = []` at the root.  This
  is where the contravariance of the forbidden alphabet (which refuted the naive
  `alphabet` closure, `GbMDLBranchDecide.not_alphabet_closure`) is *tamed*: the
  alphabet is mapped along with the derivation instead of being grown by the end
  sequent's closure.
* `branchClosedA_candList` — hence any bounded witness is a bounded witness at
  the uniform list, and `branchClosed_uniform`: any `BranchClosed` is a bounded
  witness at the uniform list.
* `branchClosed_iff_candList` and `branchClosed_decidable` — **the exact closed
  form is decidable at every alphabet, rank and context pair**.
* `leftBranch_uniform`, `rightBranch_uniform`, `leftBranch_decidable`,
  `rightBranch_decidable` — the same for both branch obligations of the exact
  cut-elimination criterion, through
  `leftBranch_iff_branchClosed`/`rightBranch_iff_branchClosed`.

**Frontier sentence.**  The uniform finite candidate list is
`candList U Γ Δ k` — every formula of rank at most `k` over the atoms of
`U`, `Γ`, `Δ` plus one fresh atom.  It is computed from the inputs alone and
bounds every closed-form derivation
(`branchClosed_uniform`), so the exact closed form and both branch obligations
of the cut-elimination criterion are decidable at every alphabet, rank and
context pair (`branchClosed_decidable`, `leftBranch_decidable`,
`rightBranch_decidable`).  The derivation-dependent selection
(`GbMDLBranchBound.branchClosedA_exists`) is no longer needed, the
contravariance that refuted the naive `alphabet` closure is absorbed by mapping
the forbidden alphabet along the derivation, and no residual hypothesis is
left in this module.

No `sorry`/`admit`/`axiom`/`native_decide` occurs; every declaration uses only
`propext`, `Quot.sound` and (through the imported counting argument and the
substitution/decision instances) `Classical.choice`.

Layer: **L3**.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLCandList

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLBranchGeneral
open Scripture.Vedic.GbMDLBranchDecide
open Scripture.Vedic.GbMDLBranchTerm
open Scripture.Vedic.GbMDLBranchBound
open Scripture.Vedic.GbMDLLeafSeq4
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLEssentialRoot

/-! ## 1. Structural atom substitution -/

/-- Apply an atom map `f` to a formula, structurally. -/
def substAtom (f : Nat → Nat) : Formula → Formula
  | .atom p => .atom (f p)
  | .bot => .bot
  | .imp a b => .imp (substAtom f a) (substAtom f b)
  | .box a => .box (substAtom f a)
  | .ob a b => .ob (substAtom f a) (substAtom f b)

@[simp] theorem substAtom_atom (f : Nat → Nat) (p : Nat) :
    substAtom f (Formula.atom p) = Formula.atom (f p) := rfl

@[simp] theorem substAtom_bot (f : Nat → Nat) : substAtom f Formula.bot = Formula.bot := rfl

@[simp] theorem substAtom_imp (f : Nat → Nat) (a b : Formula) :
    substAtom f (Formula.imp a b) = Formula.imp (substAtom f a) (substAtom f b) := rfl

@[simp] theorem substAtom_box (f : Nat → Nat) (a : Formula) :
    substAtom f (Formula.box a) = Formula.box (substAtom f a) := rfl

@[simp] theorem substAtom_ob (f : Nat → Nat) (a b : Formula) :
    substAtom f (Formula.ob a b) = Formula.ob (substAtom f a) (substAtom f b) := rfl

/-- Atom substitution preserves the syntactic rank. -/
theorem rank_substAtom (f : Nat → Nat) : ∀ z : Formula, rank (substAtom f z) = rank z
  | .atom p => rfl
  | .bot => rfl
  | .imp a b => by
      simp only [substAtom, rank_imp, rank_substAtom f a, rank_substAtom f b]
  | .box a => by
      simp only [substAtom, rank_box, rank_substAtom f a]
  | .ob a b => by
      simp only [substAtom, rank_ob, rank_substAtom f a, rank_substAtom f b]

/-- Atom substitution commutes with the subformula closure. -/
theorem sub_substAtom (f : Nat → Nat) : ∀ z : Formula,
    sub (substAtom f z) = (sub z).map (substAtom f)
  | .atom p => by simp [sub]
  | .bot => by simp [sub]
  | .imp a b => by
      simp only [substAtom, sub, List.map_cons, List.map_append, sub_substAtom f a,
        sub_substAtom f b]
  | .box a => by
      simp only [substAtom, sub, List.map_cons, sub_substAtom f a]
  | .ob a b => by
      simp only [substAtom, sub, List.map_cons, List.map_append, sub_substAtom f a,
        sub_substAtom f b]

/-- The atoms of a substituted formula are the images of the atoms. -/
theorem atoms_substAtom (f : Nat → Nat) : ∀ z : Formula,
    Formula.atoms (substAtom f z) = (Formula.atoms z).map f
  | .atom p => by simp [Formula.atoms]
  | .bot => by simp [Formula.atoms]
  | .imp a b => by
      simp only [substAtom, Formula.atoms, List.map_append, atoms_substAtom f a,
        atoms_substAtom f b]
  | .box a => by
      simp only [substAtom, Formula.atoms, atoms_substAtom f a]
  | .ob a b => by
      simp only [substAtom, Formula.atoms, List.map_append, atoms_substAtom f a,
        atoms_substAtom f b]

/-- Every atom occurring in a subformula occurs in the formula. -/
theorem atoms_subset_of_mem_sub : ∀ (z y : Formula), y ∈ sub z →
    ∀ p, p ∈ Formula.atoms y → p ∈ Formula.atoms z
  | .atom q, y, hy => by
      simp only [sub, List.mem_singleton] at hy
      subst hy
      intro p hp
      exact hp
  | .bot, y, hy => by
      simp only [sub, List.mem_singleton] at hy
      subst hy
      intro p hp
      exact hp
  | .imp a b, y, hy => by
      simp only [sub, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · intro p hp
        simpa [Formula.atoms] using hp
      · intro p hp
        have := atoms_subset_of_mem_sub a y hy p hp
        simp only [Formula.atoms, List.mem_append]
        exact Or.inl this
      · intro p hp
        have := atoms_subset_of_mem_sub b y hy p hp
        simp only [Formula.atoms, List.mem_append]
        exact Or.inr this
  | .box a, y, hy => by
      simp only [sub, List.mem_cons] at hy
      rcases hy with rfl | hy
      · intro p hp
        exact hp
      · intro p hp
        have := atoms_subset_of_mem_sub a y hy p hp
        simpa [Formula.atoms] using this
  | .ob a b, y, hy => by
      simp only [sub, List.mem_cons, List.mem_append] at hy
      rcases hy with rfl | hy | hy
      · intro p hp
        simpa [Formula.atoms] using hp
      · intro p hp
        have := atoms_subset_of_mem_sub a y hy p hp
        simp only [Formula.atoms, List.mem_append]
        exact Or.inl this
      · intro p hp
        have := atoms_subset_of_mem_sub b y hy p hp
        simp only [Formula.atoms, List.mem_append]
        exact Or.inr this

/-- `AtomsIn A z`: every atom occurring in `z` lies in `A`. -/
def AtomsIn (A : List Nat) (z : Formula) : Prop := ∀ p ∈ Formula.atoms z, p ∈ A

/-- The atoms of a kid are atoms of the principal. -/
theorem atomsIn_kid {A : List Nat} {z y : Formula} (hz : AtomsIn A z)
    (hy : y ∈ sub z) : AtomsIn A y :=
  fun p hp => hz p (atoms_subset_of_mem_sub z y hy p hp)

theorem AtomsIn.imp_left {A : List Nat} {x y : Formula} (h : AtomsIn A (Formula.imp x y)) :
    AtomsIn A x :=
  fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inl hp)

theorem AtomsIn.imp_right {A : List Nat} {x y : Formula} (h : AtomsIn A (Formula.imp x y)) :
    AtomsIn A y :=
  fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inr hp)

theorem AtomsIn.box {A : List Nat} {b : Formula} (h : AtomsIn A (Formula.box b)) :
    AtomsIn A b :=
  fun p hp => h p (by simpa only [Formula.atoms] using hp)

theorem AtomsIn.ob_left {A : List Nat} {x y : Formula} (h : AtomsIn A (Formula.ob x y)) :
    AtomsIn A x :=
  fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inl hp)

theorem AtomsIn.ob_right {A : List Nat} {x y : Formula} (h : AtomsIn A (Formula.ob x y)) :
    AtomsIn A y :=
  fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inr hp)

/-! ## 2. The finite rank-bounded enumeration -/

/-- All formulas of rank at most `k` whose atoms lie in `as`. -/
def genForms : Nat → List Nat → List Formula
  | 0, as => Formula.bot :: as.map Formula.atom
  | k + 1, as =>
      let F := genForms k as
      F ++ F.flatMap (fun a => F.map (fun b => Formula.imp a b))
        ++ F.map Formula.box
        ++ F.flatMap (fun a => F.map (fun b => Formula.ob a b))

/-- The one-step unfolding of the enumeration, by definition. -/
theorem genForms_succ (k : Nat) (as : List Nat) :
    genForms (k + 1) as =
      genForms k as
        ++ (genForms k as).flatMap
            (fun a => (genForms k as).map (fun b => Formula.imp a b))
        ++ (genForms k as).map Formula.box
        ++ (genForms k as).flatMap
            (fun a => (genForms k as).map (fun b => Formula.ob a b)) := rfl

theorem genForms_zero (as : List Nat) :
    genForms 0 as = Formula.bot :: as.map Formula.atom := rfl

/-- A member of the rank-`k` enumeration embeds into the rank-`k+1` one. -/
theorem genForms_mono {k : Nat} {as : List Nat} {z : Formula}
    (h : z ∈ genForms k as) : z ∈ genForms (k + 1) as := by
  rw [genForms_succ]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

/-- Membership of an implication over two members of the enumeration. -/
theorem mem_genForms_imp {k : Nat} {as : List Nat} {a b : Formula}
    (ha : a ∈ genForms k as) (hb : b ∈ genForms k as) :
    Formula.imp a b ∈ genForms (k + 1) as := by
  rw [genForms_succ]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)))

/-- Membership of a box over a member of the enumeration. -/
theorem mem_genForms_box {k : Nat} {as : List Nat} {a : Formula}
    (ha : a ∈ genForms k as) : Formula.box a ∈ genForms (k + 1) as := by
  rw [genForms_succ]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-- Membership of an obligation over two members of the enumeration. -/
theorem mem_genForms_ob {k : Nat} {as : List Nat} {a b : Formula}
    (ha : a ∈ genForms k as) (hb : b ∈ genForms k as) :
    Formula.ob a b ∈ genForms (k + 1) as := by
  rw [genForms_succ]
  exact List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩)

/-- Atom-level membership in the zero-rank enumeration. -/
theorem mem_genForms_zero {as : List Nat} {z : Formula} :
    z ∈ genForms 0 as ↔ z = Formula.bot ∨ ∃ p ∈ as, z = Formula.atom p := by
  rw [genForms_zero, List.mem_cons, List.mem_map]
  constructor
  · rintro (h | ⟨q, hq, hzq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, hzq.symm⟩
  · rintro (h | ⟨q, hq, hzq⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, hq, hzq.symm⟩

/-- **Soundness of the enumeration**: every generated formula has rank at most
`k` and atoms in `as`. -/
theorem genForms_sound : ∀ {k : Nat} {as : List Nat} {z : Formula},
    z ∈ genForms k as → rank z ≤ k ∧ AtomsIn as z := by
  intro k
  induction k with
  | zero =>
      intro as z hz
      rcases mem_genForms_zero.mp hz with rfl | ⟨q, hq, rfl⟩
      · exact ⟨by simp, fun p hp => by simp [Formula.atoms] at hp⟩
      · exact ⟨by simp, fun p hp => by
          simp only [Formula.atoms, List.mem_singleton] at hp
          subst hp
          exact hq⟩
  | succ k ih =>
      intro as z hz
      rw [genForms_succ] at hz
      simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hz
      rcases hz with ((hF | ⟨a, ha, b, hb, rfl⟩) | hB) | ⟨a, ha, b, hb, rfl⟩
      · exact ⟨Nat.le_succ_of_le (ih hF).1, (ih hF).2⟩
      · obtain ⟨hra, hAa⟩ := ih ha
        obtain ⟨hrb, hAb⟩ := ih hb
        exact ⟨by simp only [rank_imp]; omega, fun p hp => by
          simp only [Formula.atoms, List.mem_append] at hp
          rcases hp with hp | hp
          · exact hAa p hp
          · exact hAb p hp⟩
      · obtain ⟨a, ha, rfl⟩ := hB
        obtain ⟨hra, hAa⟩ := ih ha
        exact ⟨by simp only [rank_box]; omega, hAa⟩
      · obtain ⟨hra, hAa⟩ := ih ha
        obtain ⟨hrb, hAb⟩ := ih hb
        exact ⟨by simp only [rank_ob]; omega, fun p hp => by
          simp only [Formula.atoms, List.mem_append] at hp
          rcases hp with hp | hp
          · exact hAa p hp
          · exact hAb p hp⟩

/-- **Completeness of the enumeration**: every formula of rank at most `k` over
the atoms `as` is generated. -/
theorem genForms_complete : ∀ {k : Nat} {as : List Nat} {z : Formula},
    rank z ≤ k → AtomsIn as z → z ∈ genForms k as := by
  intro k
  induction k with
  | zero =>
      intro as z hr hA
      have h0 : rank z = 0 := by omega
      rcases (rank_eq_zero_iff z).mp h0 with rfl | ⟨p, rfl⟩
      · exact mem_genForms_zero.mpr (Or.inl rfl)
      · exact mem_genForms_zero.mpr (Or.inr ⟨p, hA p (by simp [Formula.atoms]), rfl⟩)
  | succ k ih =>
      intro as z hr hA
      cases z with
      | atom p =>
          exact genForms_mono (ih (Nat.zero_le k) hA)
      | bot =>
          exact genForms_mono (ih (Nat.zero_le k) hA)
      | imp a b =>
          have hr' : rank a ≤ k ∧ rank b ≤ k := by
            simp only [rank_imp] at hr
            omega
          exact mem_genForms_imp (ih hr'.1 hA.imp_left) (ih hr'.2 hA.imp_right)
      | box a =>
          have hr' : rank a ≤ k := by
            simp only [rank_box] at hr
            omega
          exact mem_genForms_box (ih hr' hA.box)
      | ob a b =>
          have hr' : rank a ≤ k ∧ rank b ≤ k := by
            simp only [rank_ob] at hr
            omega
          exact mem_genForms_ob (ih hr'.1 hA.ob_left) (ih hr'.2 hA.ob_right)

/-- **The enumeration is exact.** -/
theorem mem_genForms {k : Nat} {as : List Nat} {φ : Formula} :
    φ ∈ genForms k as ↔ rank φ ≤ k ∧ AtomsIn as φ :=
  ⟨genForms_sound, fun h => genForms_complete h.1 h.2⟩

/-! ## 3. The collapse of fresh atoms -/

/-- Fix the atoms of `L` and collapse every other atom to `r`. -/
def collapse (L : List Nat) (r : Nat) (p : Nat) : Nat :=
  if p ∈ L then p else r

theorem collapse_fixes {L : List Nat} {r p : Nat} (hp : p ∈ L) : collapse L r p = p := by
  simp [collapse, hp]

theorem collapse_out {L : List Nat} {r p : Nat} (hp : p ∉ L) : collapse L r p = r := by
  simp [collapse, hp]

/-- With `r ∉ L`, an atom collapses into `L` exactly when it already lies in
`L`: the fresh atom is genuinely fresh for membership. -/
theorem collapse_mem_iff {L : List Nat} {r : Nat} (hr : r ∉ L) (p : Nat) :
    collapse L r p ∈ L ↔ p ∈ L := by
  by_cases hp : p ∈ L
  · rw [collapse_fixes hp]
  · rw [collapse_out hp]; exact ⟨fun h => absurd h hr, fun h => absurd h hp⟩

/-- Formulas whose atoms all lie in `L` are fixed by the collapse. -/
theorem substAtom_eq_self_of_atomsIn {L : List Nat} {r : Nat} :
    ∀ z : Formula, AtomsIn L z → substAtom (collapse L r) z = z
  | .atom p, h => by
      simp only [substAtom]
      rw [collapse_fixes (h p (by simp [Formula.atoms]))]
  | .bot, _ => rfl
  | .imp a b, h => by
      simp only [substAtom]
      rw [substAtom_eq_self_of_atomsIn a
            (fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inl hp)),
          substAtom_eq_self_of_atomsIn b
            (fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inr hp))]
  | .box a, h => by
      simp only [substAtom]
      rw [substAtom_eq_self_of_atomsIn a
        (fun p hp => h p (by simpa only [Formula.atoms] using hp))]
  | .ob a b, h => by
      simp only [substAtom]
      rw [substAtom_eq_self_of_atomsIn a
            (fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inl hp)),
          substAtom_eq_self_of_atomsIn b
            (fun p hp => h p (by simp only [Formula.atoms, List.mem_append]; exact Or.inr hp))]

/-- A substituted formula all of whose atoms lie in `L` comes from a formula all
of whose atoms lie in `L`. -/
theorem atomsIn_of_subst {L : List Nat} {r : Nat} (hr : r ∉ L) {z : Formula}
    (h : AtomsIn L (substAtom (collapse L r) z)) : AtomsIn L z := by
  intro p hp
  have hp' : collapse L r p ∈ Formula.atoms (substAtom (collapse L r) z) := by
    rw [atoms_substAtom]
    exact List.mem_map.mpr ⟨p, hp, rfl⟩
  exact (collapse_mem_iff hr p).mp (h (collapse L r p) hp')


/-! ## 4. The canonical tails commute with the collapse -/

/-- Substitution commutes with the subformula closure (symmetric form). -/
theorem map_sub (f : Nat → Nat) (a : Formula) :
    (sub a).map (substAtom f) = sub (substAtom f a) :=
  (sub_substAtom f a).symm

/-- Substitution commutes with the boxed context. -/
theorem map_boxes (f : Nat → Nat) (Γ : List Formula) :
    (boxes Γ).map (substAtom f) = boxes (Γ.map (substAtom f)) := by
  rw [boxes, boxes, List.filter_map]
  congr 1
  exact List.filter_congr (fun z _ => by cases z <;> rfl)

/-- The left kid of an implication is a subformula. -/
theorem kid_imp_left (x y : Formula) : x ∈ sub (Formula.imp x y) := by
  simp [sub, self_mem_sub]

/-- The right kid of an implication is a subformula. -/
theorem kid_imp_right (x y : Formula) : y ∈ sub (Formula.imp x y) := by
  simp [sub, self_mem_sub]

/-- The kid of a box is a subformula. -/
theorem kid_box (b : Formula) : b ∈ sub (Formula.box b) := by
  simp [sub, self_mem_sub]

/-- The left kid of an obligation is a subformula. -/
theorem kid_ob_left (x y : Formula) : x ∈ sub (Formula.ob x y) := by
  simp [sub, self_mem_sub]

/-- The right kid of an obligation is a subformula. -/
theorem kid_ob_right (x y : Formula) : y ∈ sub (Formula.ob x y) := by
  simp [sub, self_mem_sub]

/-- The state invariant of the substitution lemma: every context formula is
either already fixed by the collapse (all its atoms in `L`) or lies in the
accumulated alphabet `V`. -/
theorem good_keepNot {L : List Nat} {W V Γ : List Formula} (hVW : ∀ z ∈ V, z ∈ W)
    (hΓ : ∀ z ∈ Γ, AtomsIn L z ∨ z ∈ V) :
    ∀ z ∈ keepNot W Γ, AtomsIn L z ∨ z ∈ V := by
  intro z hz
  have hzΓ : z ∈ Γ := keepNot_sub hz
  have hzW : z ∉ W := keepNot_not_mem hz
  rcases hΓ z hzΓ with h | h
  · exact Or.inl h
  · exact absurd (hVW z h) hzW

/-- Consing a kid of a principal whose atoms are settled preserves the
invariant. -/
theorem good_cons {L : List Nat} {V X : List Formula} {p x : Formula}
    (hV : ∀ z ∈ V, ∀ y ∈ sub z, y ∈ V)
    (hX : ∀ z ∈ X, AtomsIn L z ∨ z ∈ V)
    (hp : AtomsIn L p ∨ p ∈ V) (hx : x ∈ sub p) :
    ∀ z ∈ x :: X, AtomsIn L z ∨ z ∈ V := by
  intro z hz
  rcases List.mem_cons.mp hz with hzx | hzX
  · rw [hzx]
    rcases hp with h | h
    · exact Or.inl (atomsIn_kid h hx)
    · exact Or.inr (hV p h x hx)
  · exact hX z hzX

/-- The singleton invariant. -/
theorem good_singleton {L : List Nat} {V : List Formula} {p : Formula}
    (hp : AtomsIn L p ∨ p ∈ V) :
    ∀ z ∈ [p], AtomsIn L z ∨ z ∈ V := by
  intro z hz
  rw [List.mem_singleton] at hz
  rw [hz]
  exact hp

/-- The empty invariant. -/
theorem good_nil {L : List Nat} {V : List Formula} :
    ∀ z ∈ ([] : List Formula), AtomsIn L z ∨ z ∈ V := by
  intro z hz
  exact absurd hz List.not_mem_nil

/-- **The canonical tails commute with the collapse**, provided every context
formula either has its atoms in `L` or lies in the accumulated alphabet.  This is
the step that tames the contravariance of the forbidden alphabet: the mapped
alphabet `W.map σ` is mapped along with the derivation, and membership in it has
the same preimages on the context. -/
theorem map_keepNot {L : List Nat} {r : Nat} (hr : r ∉ L)
    {W V X : List Formula} (hVW : ∀ z ∈ V, z ∈ W)
    (hX : ∀ z ∈ X, AtomsIn L z ∨ z ∈ V) :
    (keepNot W X).map (substAtom (collapse L r)) =
      keepNot (W.map (substAtom (collapse L r)))
        (X.map (substAtom (collapse L r))) := by
  rw [keepNot, keepNot, List.filter_map]
  congr 1
  refine List.filter_congr (fun z hz => ?_)
  refine decide_eq_decide.mpr ?_
  constructor
  · intro hzW hmem
    obtain ⟨w, hw, hwz⟩ := List.mem_map.mp hmem
    have hA : AtomsIn L z := by
      rcases hX z hz with h | h
      · exact h
      · exact absurd (hVW z h) hzW
    have hzfix : substAtom (collapse L r) z = z := substAtom_eq_self_of_atomsIn z hA
    have hwA : AtomsIn L w := by
      apply atomsIn_of_subst hr
      rw [hwz, hzfix]
      exact hA
    have hwfix : substAtom (collapse L r) w = w := substAtom_eq_self_of_atomsIn w hwA
    have hzw : z = w := by rw [← hzfix, ← hwz, hwfix]
    exact hzW (hzw ▸ hw)
  · intro h hzW
    exact h (List.mem_map.mpr ⟨z, hzW, rfl⟩)

/-- A context all of whose formulas have their atoms in `L` is fixed by the
collapse. -/
theorem map_subst_eq_self {L : List Nat} {r : Nat} {X : List Formula}
    (hX : ∀ z ∈ X, AtomsIn L z) :
    X.map (substAtom (collapse L r)) = X := by
  induction X with
  | nil => rfl
  | cons a t ih =>
      rw [List.map_cons, substAtom_eq_self_of_atomsIn a (hX a List.mem_cons_self),
        ih (fun z hz => hX z (List.mem_cons_of_mem _ hz))]

/-! ## 5. The substitution lemma for the bounded recursion -/

/-- **The substitution lemma.**  Mapping the whole bounded derivation along the
collapse `σ = substAtom (collapse L r)` produces a bounded derivation at the
mapped candidate list, the mapped alphabet and the mapped contexts, *provided*
the alphabet is split as `U ++ V` with `U`'s atoms in `L` and every context
formula either having its atoms in `L` or lying in `V`.

The proof is the structural induction; the cut constructor maps its formula `a`
to `σ a` and its accumulated alphabet `V` to `V ++ sub a`. -/
theorem branchClosedA_map {L : List Nat} {r : Nat} (hr : r ∉ L) {A : List Formula} :
    ∀ {W : List Formula} {k : Nat} {Γ Δ : List Formula},
      BranchClosedA A W k Γ Δ →
      ∀ {U V : List Formula}, W = U ++ V →
      (∀ z ∈ V, ∀ y ∈ sub z, y ∈ V) →
      (∀ z ∈ U, AtomsIn L z) →
      (∀ z ∈ Γ, AtomsIn L z ∨ z ∈ V) →
      (∀ z ∈ Δ, AtomsIn L z ∨ z ∈ V) →
      BranchClosedA (A.map (substAtom (collapse L r)))
        (W.map (substAtom (collapse L r))) k
        (Γ.map (substAtom (collapse L r))) (Δ.map (substAtom (collapse L r))) := by
  intro W k Γ Δ h
  induction h with
  | bot hb =>
      intro U V hW hV hU hΓ hΔ
      exact .bot (List.mem_map.mpr ⟨Formula.bot, hb, rfl⟩)
  | ax hp hq =>
      rename_i Uc kc Gc Dc p
      intro U V hW hV hU hΓ hΔ
      exact .ax (List.mem_map.mpr ⟨Formula.atom p, hp, rfl⟩)
        (List.mem_map.mpr ⟨Formula.atom p, hq, rfl⟩)
  | impL hm h1 h2 ih1 ih2 =>
      rename_i Uc kc Gc Dc x y
      intro U V hW hV hU hΓ hΔ
      have hVW : ∀ z ∈ V, z ∈ Uc := fun z hz => hW.symm ▸ List.mem_append_right U hz
      refine .impL (List.mem_map.mpr ⟨Formula.imp x y, hm, rfl⟩) ?_ ?_
      · have hΓ₁ : ∀ z ∈ keepNot Uc Gc, AtomsIn L z ∨ z ∈ V := good_keepNot hVW hΓ
        have hΔ₁ : ∀ z ∈ x :: Dc, AtomsIn L z ∨ z ∈ V :=
          good_cons hV hΔ (hΓ (Formula.imp x y) hm) (kid_imp_left x y)
        have hres := ih1 (U := U) (V := V) hW hV hU hΓ₁ hΔ₁
        rw [map_keepNot hr hVW hΓ] at hres
        exact hres
      · have hΓ₂ : ∀ z ∈ keepNot Uc Gc, AtomsIn L z ∨ z ∈ V := good_keepNot hVW hΓ
        have hΔ₂ : ∀ z ∈ y :: keepNot Uc Gc, AtomsIn L z ∨ z ∈ V :=
          good_cons hV hΓ₂ (hΓ (Formula.imp x y) hm) (kid_imp_right x y)
        have hres := ih2 (U := U) (V := V) hW hV hU hΔ₂ hΔ
        simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hΓ] at hres
        exact hres
  | impR hm h0 ih0 =>
      rename_i Uc kc Gc Dc x y
      intro U V hW hV hU hΓ hΔ
      have hVW : ∀ z ∈ V, z ∈ Uc := fun z hz => hW.symm ▸ List.mem_append_right U hz
      refine .impR (List.mem_map.mpr ⟨Formula.imp x y, hm, rfl⟩) ?_
      have hΓ₀ : ∀ z ∈ x :: Gc, AtomsIn L z ∨ z ∈ V :=
        good_cons hV hΓ (hΔ (Formula.imp x y) hm) (kid_imp_left x y)
      have hΔ₀ : ∀ z ∈ keepNot Uc Dc, AtomsIn L z ∨ z ∈ V := good_keepNot hVW hΔ
      have hΔ₁ : ∀ z ∈ y :: keepNot Uc Dc, AtomsIn L z ∨ z ∈ V :=
        good_cons hV hΔ₀ (hΔ (Formula.imp x y) hm) (kid_imp_right x y)
      have hres := ih0 (U := U) (V := V) hW hV hU hΓ₀ hΔ₁
      simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hΔ] at hres
      exact hres
  | four hm h0 ih0 =>
      rename_i Uc kc Gc Dc b
      intro U V hW hV hU hΓ hΔ
      have hVW : ∀ z ∈ V, z ∈ Uc := fun z hz => hW.symm ▸ List.mem_append_right U hz
      have hboxes : ∀ z ∈ boxes Gc, AtomsIn L z ∨ z ∈ V :=
        fun z hz => hΓ z (mem_boxes.mp hz).1
      refine .four (List.mem_map.mpr ⟨Formula.box b, hm, rfl⟩) ?_
      have hΓ₀ : ∀ z ∈ keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
        good_keepNot hVW hboxes
      have hΔ₀ : ∀ z ∈ [b], AtomsIn L z ∨ z ∈ V :=
        good_cons hV good_nil (hΔ (Formula.box b) hm) (kid_box b)
      have hres := ih0 (U := U) (V := V) hW hV hU hΓ₀ hΔ₀
      simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
      rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
      exact hres
  | t hm h0 ih0 =>
      rename_i Uc kc Gc Dc b
      intro U V hW hV hU hΓ hΔ
      have hVW : ∀ z ∈ V, z ∈ Uc := fun z hz => hW.symm ▸ List.mem_append_right U hz
      refine .t (List.mem_map.mpr ⟨Formula.box b, hm, rfl⟩) ?_
      have hΓ₀ : ∀ z ∈ keepNot Uc Gc, AtomsIn L z ∨ z ∈ V := good_keepNot hVW hΓ
      have hΓ₁ : ∀ z ∈ b :: keepNot Uc Gc, AtomsIn L z ∨ z ∈ V :=
        good_cons hV hΓ₀ (hΓ (Formula.box b) hm) (kid_box b)
      have hres := ih0 (U := U) (V := V) hW hV hU hΓ₁ hΔ
      simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hΓ] at hres
      exact hres
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      rename_i Uc kc Gc Dc φ ψ θ χ
      intro U V hW hV hU hΓ hΔ
      have hVW : ∀ z ∈ V, z ∈ Uc := fun z hz => hW.symm ▸ List.mem_append_right U hz
      have hboxes : ∀ z ∈ boxes Gc, AtomsIn L z ∨ z ∈ V :=
        fun z hz => hΓ z (mem_boxes.mp hz).1
      refine .mon (List.mem_map.mpr ⟨Formula.ob φ ψ, h1, rfl⟩)
        (List.mem_map.mpr ⟨Formula.ob θ χ, h2, rfl⟩) ?_ ?_ ?_
      · have hG : ∀ z ∈ φ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
          good_cons hV (good_keepNot hVW hboxes) (hΓ (Formula.ob φ ψ) h1) (kid_ob_left φ ψ)
        have hD : ∀ z ∈ [θ], AtomsIn L z ∨ z ∈ V :=
          good_cons hV good_nil (hΔ (Formula.ob θ χ) h2) (kid_ob_left θ χ)
        have hres := ih1 (U := U) (V := V) hW hV hU hG hD
        simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
        rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
        exact hres
      · have hG : ∀ z ∈ ψ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
          good_cons hV (good_keepNot hVW hboxes) (hΓ (Formula.ob φ ψ) h1) (kid_ob_right φ ψ)
        have hD : ∀ z ∈ [χ], AtomsIn L z ∨ z ∈ V :=
          good_cons hV good_nil (hΔ (Formula.ob θ χ) h2) (kid_ob_right θ χ)
        have hres := ih2 (U := U) (V := V) hW hV hU hG hD
        simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
        rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
        exact hres
      · have hG : ∀ z ∈ χ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
          good_cons hV (good_keepNot hVW hboxes) (hΔ (Formula.ob θ χ) h2) (kid_ob_right θ χ)
        have hD : ∀ z ∈ [ψ], AtomsIn L z ∨ z ∈ V :=
          good_cons hV good_nil (hΓ (Formula.ob φ ψ) h1) (kid_ob_right φ ψ)
        have hres := ih3 (U := U) (V := V) hW hV hU hG hD
        simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
        rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
        exact hres
  | d1 h1 h0 ih0 =>
      rename_i Uc kc Gc Dc φ ψ
      intro U V hW hV hU hΓ hΔ
      have hVW : ∀ z ∈ V, z ∈ Uc := fun z hz => hW.symm ▸ List.mem_append_right U hz
      have hboxes : ∀ z ∈ boxes Gc, AtomsIn L z ∨ z ∈ V :=
        fun z hz => hΓ z (mem_boxes.mp hz).1
      refine .d1 (List.mem_map.mpr ⟨Formula.ob φ ψ, h1, rfl⟩) ?_
      have hG : ∀ z ∈ φ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
        good_cons hV (good_keepNot hVW hboxes) (hΓ (Formula.ob φ ψ) h1) (kid_ob_left φ ψ)
      have hres := ih0 (U := U) (V := V) hW hV hU hG good_nil
      simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
      rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
      exact hres
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      rename_i Uc kc Gc Dc φ ψ θ χ
      intro U V hW hV hU hΓ hΔ
      have hVW : ∀ z ∈ V, z ∈ Uc := fun z hz => hW.symm ▸ List.mem_append_right U hz
      have hboxes : ∀ z ∈ boxes Gc, AtomsIn L z ∨ z ∈ V :=
        fun z hz => hΓ z (mem_boxes.mp hz).1
      refine .d2 (List.mem_map.mpr ⟨Formula.ob φ ψ, h1, rfl⟩)
        (List.mem_map.mpr ⟨Formula.ob θ χ, h2, rfl⟩) ?_ ?_ ?_
      · have hθ : ∀ z ∈ θ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
          good_cons hV (good_keepNot hVW hboxes) (hΓ (Formula.ob θ χ) h2) (kid_ob_left θ χ)
        have hG : ∀ z ∈ φ :: θ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
          good_cons hV hθ (hΓ (Formula.ob φ ψ) h1) (kid_ob_left φ ψ)
        have hres := ih0 (U := U) (V := V) hW hV hU hG good_nil
        simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
        rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
        exact hres
      · have hG : ∀ z ∈ ψ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
          good_cons hV (good_keepNot hVW hboxes) (hΓ (Formula.ob φ ψ) h1) (kid_ob_right φ ψ)
        have hD : ∀ z ∈ [χ], AtomsIn L z ∨ z ∈ V :=
          good_cons hV good_nil (hΓ (Formula.ob θ χ) h2) (kid_ob_right θ χ)
        have hres := ih1 (U := U) (V := V) hW hV hU hG hD
        simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
        rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
        exact hres
      · have hG : ∀ z ∈ χ :: keepNot Uc (boxes Gc), AtomsIn L z ∨ z ∈ V :=
          good_cons hV (good_keepNot hVW hboxes) (hΓ (Formula.ob θ χ) h2) (kid_ob_right θ χ)
        have hD : ∀ z ∈ [ψ], AtomsIn L z ∨ z ∈ V :=
          good_cons hV good_nil (hΓ (Formula.ob φ ψ) h1) (kid_ob_right φ ψ)
        have hres := ih2 (U := U) (V := V) hW hV hU hG hD
        simp only [List.map_cons] at hres; rw [map_keepNot hr hVW hboxes] at hres
        rw [show (boxes Gc).map (substAtom (collapse L r)) = boxes (Gc.map (substAtom (collapse L r))) from map_boxes _ _] at hres
        exact hres
  | cut hA hrank h1 h2 ih1 ih2 =>
      rename_i Uc kc Gc Dc a
      intro U V hW hV hU hΓ hΔ
      have hV' : ∀ z ∈ V ++ sub a, ∀ y ∈ sub z, y ∈ V ++ sub a := by
        intro z hz y hy
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (hV z hz y hy)
        · exact List.mem_append_right _ (sub_subset_of_mem_sub a z hz y hy)
      have hΓ₁ : ∀ z ∈ Gc, AtomsIn L z ∨ z ∈ V ++ sub a :=
        fun z hz => (hΓ z hz).imp id (List.mem_append_left _)
      have hΔ₁ : ∀ z ∈ a :: Dc, AtomsIn L z ∨ z ∈ V ++ sub a := by
        intro z hz
        rcases List.mem_cons.mp hz with hza | hz
        · rw [hza]
          exact Or.inr (List.mem_append_right _ (self_mem_sub a))
        · exact (hΔ z hz).imp id (List.mem_append_left _)
      have hΔ₂ : ∀ z ∈ a :: Gc, AtomsIn L z ∨ z ∈ V ++ sub a := by
        intro z hz
        rcases List.mem_cons.mp hz with hza | hz
        · rw [hza]
          exact Or.inr (List.mem_append_right _ (self_mem_sub a))
        · exact (hΓ z hz).imp id (List.mem_append_left _)
      have hW' : Uc ++ sub a = U ++ (V ++ sub a) := by rw [hW, List.append_assoc]
      have h1' := ih1 (U := U) (V := V ++ sub a) hW' hV' hU hΓ₁ hΔ₁
      have h2' := ih2 (U := U) (V := V ++ sub a) hW' hV' hU hΔ₂ (fun z hz => (hΔ z hz).imp id (List.mem_append_left _))
      refine .cut (a := substAtom (collapse L r) a)
        (List.mem_map.mpr ⟨a, hA, rfl⟩) ?_ ?_ ?_
      · show rank (substAtom (collapse L r) a) ≤ kc
        rw [rank_substAtom (collapse L r) a]
        exact hrank
      · rw [List.map_append, map_sub] at h1'
        exact h1'
      · rw [List.map_append, map_sub] at h2'
        exact h2'

/-! ## 6. The uniform candidate list -/

/-- The atoms occurring in the inputs, flattened. -/
def endAtoms (U Γ Δ : List Formula) : List Nat :=
  (U ++ Γ ++ Δ).flatMap Formula.atoms

theorem mem_endAtoms_three {U Γ Δ : List Formula} {z : Formula}
    (hz : z ∈ U ++ Γ ++ Δ) : AtomsIn (endAtoms U Γ Δ) z :=
  fun p hp => List.mem_flatMap.mpr ⟨z, hz, hp⟩

theorem mem_append_U {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ U) :
    z ∈ U ++ Γ ++ Δ :=
  List.mem_append_left _ (List.mem_append_left _ hz)

theorem mem_append_Γ {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ Γ) :
    z ∈ U ++ Γ ++ Δ :=
  List.mem_append_left _ (List.mem_append_right _ hz)

theorem mem_append_Δ {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ Δ) :
    z ∈ U ++ Γ ++ Δ :=
  List.mem_append_right _ hz

/-- The fresh atom above a finite atom list. -/
def freshAt (L : List Nat) : Nat := L.foldr max 0 + 1

theorem le_foldr_max {L : List Nat} {p : Nat} (hp : p ∈ L) : p ≤ L.foldr max 0 := by
  induction L with
  | nil => exact absurd hp List.not_mem_nil
  | cons a t ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp hp with hpa | hp
      · rw [hpa]
        exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hp) (Nat.le_max_right _ _)

theorem freshAt_not_mem (L : List Nat) : freshAt L ∉ L := by
  intro h
  have hb : L.foldr max 0 + 1 ≤ L.foldr max 0 :=
    le_foldr_max (p := L.foldr max 0 + 1) h
  omega

/-- **The uniform finite candidate list**: every formula of rank at most `k` over
the atoms of the inputs together with one fresh atom. -/
def candList (U Γ Δ : List Formula) (k : Nat) : List Formula :=
  genForms k (endAtoms U Γ Δ ++ [freshAt (endAtoms U Γ Δ)])

/-- Only the rank-bounded cut candidates are ever used. -/
theorem branchClosedA_rank_filter {A U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosedA A U k Γ Δ) :
    BranchClosedA (A.filter (fun a => decide (rank a ≤ k))) U k Γ Δ := by
  induction h with
  | bot hb => exact .bot hb
  | ax hp hq => exact .ax hp hq
  | impL hm h1 h2 ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm h0 ih0 => exact .impR hm ih0
  | four hm h0 ih0 => exact .four hm ih0
  | t hm h0 ih0 => exact .t hm ih0
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 h0 ih0 => exact .d1 h1 ih0
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 => exact .d2 h1 h2 ih0 ih1 ih2
  | cut hA hrank h1 h2 ih1 ih2 =>
      refine .cut (List.mem_filter.mpr ⟨hA, by simpa using hrank⟩) hrank ih1 ih2

/-- **Every bounded witness is a bounded witness at the uniform list.** -/
theorem branchClosedA_candList {A U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosedA A U k Γ Δ) :
    BranchClosedA (candList U Γ Δ k) U k Γ Δ := by
  have hr : freshAt (endAtoms U Γ Δ) ∉ endAtoms U Γ Δ := freshAt_not_mem _
  have hf := branchClosedA_rank_filter h
  have hmap := branchClosedA_map
    (L := endAtoms U Γ Δ) (r := freshAt (endAtoms U Γ Δ)) hr
    (A := A.filter (fun a => decide (rank a ≤ k)))
    (W := U) (k := k) (Γ := Γ) (Δ := Δ) hf (U := U) (V := []) (List.append_nil U).symm
    (by intro z hz; exact absurd hz List.not_mem_nil)
    (fun z hz => mem_endAtoms_three (mem_append_U hz))
    (fun z hz => Or.inl (mem_endAtoms_three (mem_append_Γ hz)))
    (fun z hz => Or.inl (mem_endAtoms_three (mem_append_Δ hz)))
  have hU : U.map (substAtom (collapse (endAtoms U Γ Δ) (freshAt (endAtoms U Γ Δ)))) = U :=
    map_subst_eq_self (fun z hz => mem_endAtoms_three (mem_append_U hz))
  have hΓ : Γ.map (substAtom (collapse (endAtoms U Γ Δ) (freshAt (endAtoms U Γ Δ)))) = Γ :=
    map_subst_eq_self (fun z hz => mem_endAtoms_three (mem_append_Γ hz))
  have hΔ : Δ.map (substAtom (collapse (endAtoms U Γ Δ) (freshAt (endAtoms U Γ Δ)))) = Δ :=
    map_subst_eq_self (fun z hz => mem_endAtoms_three (mem_append_Δ hz))
  rw [hU, hΓ, hΔ] at hmap
  refine branchClosedA_mono_A hmap (fun z hz => ?_)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
  obtain ⟨-, hrank⟩ := List.mem_filter.mp ha
  have hrank' : rank a ≤ k := of_decide_eq_true hrank
  show substAtom (collapse (endAtoms U Γ Δ) (freshAt (endAtoms U Γ Δ))) a ∈
    genForms k (endAtoms U Γ Δ ++ [freshAt (endAtoms U Γ Δ)])
  refine mem_genForms.mpr ⟨?_, ?_⟩
  · rw [rank_substAtom (collapse (endAtoms U Γ Δ) (freshAt (endAtoms U Γ Δ))) a]
    exact hrank'
  · intro p hp
    rw [atoms_substAtom] at hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    by_cases hqL : q ∈ endAtoms U Γ Δ
    · rw [collapse_fixes hqL]
      exact List.mem_append_left _ hqL
    · rw [collapse_out hqL]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- **The uniform list works for every closed-form derivation.** -/
theorem branchClosed_uniform {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosed U k Γ Δ) :
    BranchClosedA (candList U Γ Δ k) U k Γ Δ := by
  obtain ⟨A, hA⟩ := branchClosedA_exists h
  exact branchClosedA_candList hA

/-- **The exact closed form is the bounded recursion at the uniform list.** -/
theorem branchClosed_iff_candList {U : List Formula} {k : Nat} {Γ Δ : List Formula} :
    BranchClosed U k Γ Δ ↔ BranchClosedA (candList U Γ Δ k) U k Γ Δ :=
  ⟨branchClosed_uniform, fun h => branchClosed_of_branchClosedA h⟩

/-- **The exact closed form is decidable at every alphabet, rank and context
pair.** -/
def branchClosed_decidable (U : List Formula) (k : Nat) (Γ Δ : List Formula) :
    Decidable (BranchClosed U k Γ Δ) :=
  branchClosed_decidable_of_bound (A := candList U Γ Δ k) (U := U) (k := k)
    (Γ := Γ) (Δ := Δ) branchClosed_iff_candList

/-! ## 7. The exact branch obligations -/

/-- **The uniform list works for the left branch.** -/
theorem leftBranch_uniform {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : LeftBranch S k Γ Δ a c x y) :
    BranchClosedA (candList (branchForbidden S a c) (x :: Γ) (y :: c :: Δ) k)
      (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ) :=
  branchClosed_uniform ((leftBranch_iff_branchClosed).mp h)

/-- **The exact left branch is the bounded recursion at the uniform list.** -/
theorem leftBranch_iff_candList {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} :
    LeftBranch S k Γ Δ a c x y ↔
      BranchClosedA (candList (branchForbidden S a c) (x :: Γ) (y :: c :: Δ) k)
        (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ) :=
  ⟨leftBranch_uniform,
    fun h => (leftBranch_iff_branchClosed).mpr (branchClosed_of_branchClosedA h)⟩

/-- **The exact left branch is decidable** at every rank. -/
def leftBranch_decidable {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} : Decidable (LeftBranch S k Γ Δ a c x y) := by
  haveI : Decidable (BranchClosedA
      (candList (branchForbidden S a c) (x :: Γ) (y :: c :: Δ) k)
      (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)) :=
    branchClosedA_decidable _ _ _ _ _
  exact decidable_of_iff _ leftBranch_iff_candList.symm

/-- **The uniform list works for the right branch.** -/
theorem rightBranch_uniform {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} (h : RightBranch S k Γ Δ a c x y) :
    BranchClosedA (candList (branchForbidden S a c) (x :: c :: Γ) (y :: Δ) k)
      (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ) :=
  branchClosed_uniform ((rightBranch_iff_branchClosed).mp h)

/-- **The exact right branch is the bounded recursion at the uniform list.** -/
theorem rightBranch_iff_candList {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} :
    RightBranch S k Γ Δ a c x y ↔
      BranchClosedA (candList (branchForbidden S a c) (x :: c :: Γ) (y :: Δ) k)
        (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ) :=
  ⟨rightBranch_uniform,
    fun h => (rightBranch_iff_branchClosed).mpr (branchClosed_of_branchClosedA h)⟩

/-- **The exact right branch is decidable** at every rank. -/
def rightBranch_decidable {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c x y : Formula} : Decidable (RightBranch S k Γ Δ a c x y) := by
  haveI : Decidable (BranchClosedA
      (candList (branchForbidden S a c) (x :: c :: Γ) (y :: Δ) k)
      (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ)) :=
    branchClosedA_decidable _ _ _ _ _
  exact decidable_of_iff _ rightBranch_iff_candList.symm

/-! ## 8. The escape instance is covered by the uniform list -/

/-- The uniform list at the `GbMDLBranchBound` escape instance covers its
out-of-alphabet cut formula `freshA = atom 0 → atom 1`: the fresh atom of the
collapse makes the rank-bounded enumeration large enough. -/
theorem freshA_mem_candList : freshA ∈ candList [] freshΓ freshΔ 1 := by
  show freshA ∈ genForms 1 (endAtoms [] freshΓ freshΔ ++ [freshAt (endAtoms [] freshΓ freshΔ)])
  refine mem_genForms.mpr ⟨?_, ?_⟩
  · decide
  · intro p hp
    have hp' : p = 0 ∨ p = 1 := by
      simpa [freshA, Formula.atoms] using hp
    rcases hp' with rfl | rfl
    · exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨Formula.atom 0, mem_append_Γ List.mem_cons_self,
          by simp [Formula.atoms]⟩)
    · exact List.mem_append_left _
        (List.mem_flatMap.mpr ⟨Formula.atom 1, mem_append_Γ (List.mem_cons_of_mem _ List.mem_cons_self),
          by simp [Formula.atoms]⟩)

/-- **The escape instance through the uniform list.**  The kernel-checked
`BranchClosed [] 1 freshΓ freshΔ` whose identity tree cuts on a formula outside
`alphabet [] freshΓ freshΔ` is a bounded witness at the uniform list — no
derivation-dependent selection is needed. -/
theorem branchClosedA_fresh_uniform :
    BranchClosedA (candList [] freshΓ freshΔ 1) [] 1 freshΓ freshΔ :=
  branchClosed_uniform fresh_cut_holds

end Scripture.Vedic.GbMDLCandList
