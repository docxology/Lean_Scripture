import Scripture.Vedic.GbMDLLeafSeq2

/-!
# Layer 3 — GbMDL: the right leaf leaving the atomic fragment, and the
`sImpL`-constrained criterion

`GbMDLLeafSeq2` decided the `HardShape` split over atomic `Γ` with the left
principal `y` anywhere in the one-implication fragment and the right principal
`z` still atomic, and recorded two open rows:

1. the right principal leaving `AtomicF` — the leaf `atom u → atom n, Γ ⊢ atom n`
   is derivable (`→L` at `atom u → atom n` with the *non-empty* tail `[atom u]`),
   so the cut node's `NoCopy` discipline, not identity completeness, decides
   whether that derivation is admissible;
2. a criterion constrained by the `sImpL` reconstructions rather than by the two
   leaf sequents — `frag1_left_context_breaks_criterion` shows that no
   tail-or-leaf criterion survives widening the cut node's own left context,
   because over `[p → p]` the self-implication settles the node through a single
   `sImpL` step (`sqW`) without either leaf.

This module closes row 1 exactly and gives row 2 its derivation-level criterion.

## What is proved

### §0–§1. Row 1: the right leaf leaves the atomic fragment

For atomic `Γ` the `AtomDer` closure over a context whose head is one implication
layer is explicit (`atomDer_imp_cons_iff`): a reachable atom is an atom of `Γ`,
or the consequent `v` whenever the antecedent `u` is an atom of `Γ`.  The
corresponding singleton identity completeness is

`⊥ ∈ Γ ∨ atom n ∈ Γ ∨ (v = n ∧ atom u ∈ Γ)`

(`exists_cutfree_singleton_imp_iff`), so the leaf `atom u → atom v, Γ ⊢ atom n`
closes exactly when the cut atom is already on the left, `⊥ ∈ Γ`, or the right
principal is `atom u → atom n` with `atom u ∈ Γ`.

The discipline is the second half: the *only* derivation of the leaf in the last
case fires `→L` at `atom u → atom n` with a tail that must contain `atom u`
(`atom_u_mem_of_imp_cons_leaf`), so a disciplined derivation exists exactly when
`atom u` lies in one of the cut node's own explicit tails
(`exists_cutfree_singleton_imp_disciplined_iff`).  This is where the `NoCopy`
interaction lives: a leaf derivation is admissible iff the antecedent it must
copy is already part of the cut node's alphabet.

### §2. The criterion with both principals in the one-implication fragment

`LeafRightOK2` is the widened right-leaf test (`⊥ ∈ Γ`, `z = ⊥`, or
`z = atom u → atom n` with `atom u ∈ Γ` and `atom u` in `Δu ∪ Δv`), and
`settled_iff_tail_or_leaf_frag2` is the exact criterion for `y, z ∈ Frag1F` over
atomic `Γ`.  Its residual corollary `leafCut_cutResidual_of_no_principal_frag2`
and its `HardShape` form `hardShape_settled_iff_leaf_frag2` follow.

The criterion is **decidable**: `leafRightOK2_iff_match` and `leafLeftOK_iff_match`
reduce the two leaf tests to pattern matches on their principal (no search over
`Nat`), `leafRightOK2Decidable` / `leafLeftOKDecidable` decide them, and
`settled_decidable_frag2` composes them with the bounded tail search
(`tailConditionDecidable`) through the criterion.  This extends
`GbMDLLeafSeq.settled_decidable` from the fully atomic fragment to both principals
in the one-implication fragment.

### §3. Row 2: the `sImpL`-constrained criterion

The derivation-level criterion holds for *arbitrary* `Γ` and *arbitrary*
principals: `settled_iff_disciplined_cutfree` states

`Settled (leafCut …) ↔ ∃ w, cutCount w = 0 ∧ (every explicit tail of w avoids
everything the cut node avoids) ∧ weight w < weight (leafCut …)`

with the strict weight bound supplied by `exists_cutfree_avoids_lt`.  This is the
`sImpL`-constrained form: the third disjunct is a closure condition on
derivations, not on the two leaves, and it is exactly what the `sImpL`
reconstruction `sqW` supplies.  §3 verifies both requested instances:
`sq_satisfies_widened_criterion` exhibits `sqW` as the closure witness while all
three leaf/tail tests fail, and `hard_fails_widened_criterion` shows the
canonical residual fails the closure (its settledness would contradict
`hard_cutResidual_leaf`).

## Build order

1. §0's `atomDer_imp_cons_elim/intro/iff`, `atomDer_subset_imp_elim`,
   `atomDer_atom_cons_imp_elim`.
2. §1's `exists_cutfree_singleton_imp_iff`,
   `no_cutfree_leaf_imp_consequent_ne`, `atom_u_mem_of_imp_cons_leaf`,
   `disciplined_leaf_imp_atom_u`, `exists_cutfree_singleton_imp_disciplined_iff`.
3. §2's `LeafRightOK2`, `reconLeafImpRight` and its laws,
   `settled_of_leaf_right_concrete2`, `settled_iff_tail_or_leaf_frag2`,
   `leafCut_cutResidual_of_no_principal_frag2`,
   `hardShape_settled_iff_leaf_frag2`.
4. §2.1's `LeafRightOK2m`, `leafRightOK2_iff_match`, `leafRightOK2mDecidable`,
   `leafRightOK2Decidable`, `LeafLeftOKm`, `leafLeftOK_iff_match`,
   `leafLeftOKmDecidable`, `leafLeftOKDecidable`, `settled_decidable_frag2`.
5. §3's `exists_cutfree_avoids_lt`, `settled_iff_disciplined_cutfree`,
   `settled_iff_tail_or_leaf_or_closure`,
   `disciplined_cutfree_iff_leaf_of_atomic`, `sq_imp_closure`,
   `sq_closed_form_tests_fail`, `sq_satisfies_widened_criterion`,
   `hard_imp_closure_fails`, `hard_fails_widened_criterion`,
   `hard_cutResidual_leaf_frag2`.
6. §4's `stripe_seven_leaf_frag2`.

## What remains, exactly

1. **The closure disjunct has no closed form beyond the atomic left context.**
   §3's third disjunct is a derivation-level existential.  Over `Frag1List Γ` its
   root is an `sImpL` step at an implication of `Γ` (or one of the two `sImpR`
   roots), so a closed form would have to characterize the *nested* `Frag1List`
   sequents `Γ₁ ⊢ x :: twoΔ` and `x' :: Γ₁ ⊢ twoΔ`; this is a well-founded
   recursion, not the flat `AtomDer` closure of §1, and is not attempted here.
2. **The closure has no decision procedure over non-atomic `Γ`.**  Over atomic
   `Γ` the closure collapses to the leaf tests (§3's
   `disciplined_cutfree_iff_leaf_of_atomic`) and the split is decidable
   (`settled_decidable_frag2`); over `Frag1List Γ` the third disjunct is a
   derivation-level existential without the bounded search the atomic case
   supplies, so no decision procedure is claimed there.

**Frontier sentence.**  The right leaf leaving `AtomicF` is decided exactly — the
disciplined leaf `atom u → atom n, Γ ⊢ atom n` closes iff `⊥ ∈ Γ`, the cut atom is
in `Γ`, or `atom u ∈ Γ` and `atom u` already lies in an explicit tail — so the
`HardShape` split is decided constructively (`settled_decidable_frag2`) for both
principals in the one-implication fragment over atomic `Γ`, while beyond atomic
`Γ` the surviving criterion is the derivation-level `sImpL` closure of §3
(satisfied by `sqW`, failed by the canonical residual), whose closed form over
`Frag1List Γ` remains open.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLLeafSeq3

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLOpenCut
open Scripture.Vedic.GbMDLStripeSix
open Scripture.Vedic.GbMDLStripeSeven
open Scripture.Vedic.GbMDLLeafSeq
open Scripture.Vedic.GbMDLLeafSeq2

/-! ## 0. The `AtomDer` closure when the head is one implication layer

`AtomDer` over `atom u → atom v :: Γ` with atomic `Γ`: the only detached
implication is the head, so the closure is `Γ`'s atoms plus `v` when `u` is one of
them.  The sub-context and atom-prefixed variants below are what the leaf analysis
of §1 consumes. -/

/-- **Elimination of a one-layer head.**  An atom reachable from
`atom u → atom v :: Γ` (with `Γ` atomic) is an atom of `Γ`, or `v` once `u` is an
atom of `Γ`. -/
theorem atomDer_imp_cons_elim {Γ : List Formula} {u v : Nat} (hΓ : AtomicList Γ) :
    ∀ {m : Nat}, AtomDer (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) m →
      (Formula.atom m ∈ Γ ∨ (m = v ∧ Formula.atom u ∈ Γ)) := by
  intro m hd
  induction hd with
  | hyp hmem =>
      rcases List.mem_cons.mp hmem with he | hmem'
      · cases he
      · exact Or.inl hmem'
  | detach himp hd ih =>
      rcases List.mem_cons.mp himp with heq | hmem
      · injection heq with h1 h2
        cases h1
        cases h2
        rcases ih with h | ⟨-, h⟩
        · exact Or.inr ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      · exact absurd (hΓ _ hmem) (by simp [AtomicF])

/-- **Introduction of a one-layer head.** -/
theorem atomDer_imp_cons_intro {Γ : List Formula} {u v m : Nat}
    (h : Formula.atom m ∈ Γ ∨ (m = v ∧ Formula.atom u ∈ Γ)) :
    AtomDer (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) m := by
  rcases h with h | ⟨rfl, h⟩
  · exact .hyp (List.mem_cons_of_mem _ h)
  · exact .detach List.mem_cons_self (.hyp (List.mem_cons_of_mem _ h))

/-- **The one-layer head, exactly.** -/
theorem atomDer_imp_cons_iff {Γ : List Formula} {u v m : Nat} (hΓ : AtomicList Γ) :
    AtomDer (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) m ↔
      (Formula.atom m ∈ Γ ∨ (m = v ∧ Formula.atom u ∈ Γ)) :=
  ⟨atomDer_imp_cons_elim hΓ, atomDer_imp_cons_intro⟩

/-- **Elimination inside a sub-context of a one-layer head.**  For `Γ₁ ⊆ atom u → atom v :: Γ`
with `Γ` atomic, a reachable atom is an atom of `Γ₁`, or `v` once `u` is an atom of
`Γ₁`. -/
theorem atomDer_subset_imp_elim {Γ Γ₁ : List Formula} {u v : Nat} (hΓ : AtomicList Γ)
    (hsub : ∀ c ∈ Γ₁, c ∈ Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) :
    ∀ {m : Nat}, AtomDer Γ₁ m → (Formula.atom m ∈ Γ₁ ∨ (m = v ∧ Formula.atom u ∈ Γ₁)) := by
  intro m hd
  induction hd with
  | hyp hmem => exact Or.inl hmem
  | detach himp hd ih =>
      rcases List.mem_cons.mp (hsub _ himp) with heq | hmem
      · injection heq with h1 h2
        cases h1
        cases h2
        rcases ih with h | ⟨-, h⟩
        · exact Or.inr ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩
      · exact absurd (hΓ _ hmem) (by simp [AtomicF])

/-- **Elimination under one further atom.**  For `Γ₁ ⊆ atom u → atom v :: Γ` with `Γ`
atomic, an atom reachable from `atom w :: Γ₁` is `w`, an atom of `Γ₁`, or the
head's consequent `v`. -/
theorem atomDer_atom_cons_imp_elim {Γ Γ₁ : List Formula} {u v w : Nat} (hΓ : AtomicList Γ)
    (hsub : ∀ c ∈ Γ₁, c ∈ Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) :
    ∀ {m : Nat}, AtomDer (Formula.atom w :: Γ₁) m →
      (m = w ∨ Formula.atom m ∈ Γ₁ ∨ m = v) := by
  intro m hd
  induction hd with
  | hyp hmem =>
      rcases List.mem_cons.mp hmem with he | hmem'
      · cases he
        exact Or.inl rfl
      · exact Or.inr (Or.inl hmem')
  | detach himp hd ih =>
      rcases List.mem_cons.mp himp with heq | hmem
      · cases heq
      · rcases List.mem_cons.mp (hsub _ hmem) with heq | hmem2
        · injection heq with h1 h2
          cases h2
          exact Or.inr (Or.inr rfl)
        · exact absurd (hΓ _ hmem2) (by simp [AtomicF])

/-! ## 1. Row 1: the right leaf leaving the atomic fragment

The leaf is `atom u → atom v, Γ ⊢ atom n` with atomic `Γ`.  §1 decides it twice:
first without the discipline (the exact identity-completeness form), then with the
cut node's `NoCopy` discipline. -/

/-- **Identity completeness for a one-layer left principal.**  For atomic `Γ`, the
leaf `atom u → atom v, Γ ⊢ atom n` is cut-free derivable exactly when `⊥ ∈ Γ`, the
cut atom is already on the left, or the principal is `atom u → atom n` with
`atom u ∈ Γ`. -/
theorem exists_cutfree_singleton_imp_iff {Γ : List Formula} {n u v : Nat}
    (hΓ : AtomicList Γ) :
    (∃ s : SDer true (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) [Formula.atom n],
        cutCount s = 0) ↔
      (Formula.bot ∈ Γ ∨ Formula.atom n ∈ Γ ∨ (v = n ∧ Formula.atom u ∈ Γ)) := by
  have hfrag : Frag1List (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) :=
    frag1List_cons (Or.inr ⟨u, v, rfl⟩) (frag1List_of_atomicList hΓ)
  constructor
  · rintro ⟨s, hcut⟩
    rcases (exists_cutfree_singleton_iff hfrag (by simp : AtomicF (Formula.atom n))).mp
      ⟨s, hcut⟩ with hb | ⟨m, hm, hmd⟩
    · rcases List.mem_cons.mp hb with he | hb'
      · cases he
      · exact Or.inl hb'
    · cases hm
      rcases (atomDer_imp_cons_iff hΓ).mp hmd with h | ⟨h1, h2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨h1.symm, h2⟩)
  · rintro (hb | hn | ⟨hvn, hu⟩)
    · exact ⟨.botL (List.mem_cons_of_mem _ hb), rfl⟩
    · obtain ⟨s, hc⟩ := exists_cutfree_of_atomDer (p := n)
        ((atomDer_imp_cons_iff hΓ).mpr (Or.inl hn)) [Formula.atom n] List.mem_cons_self
      exact ⟨s, hc⟩
    · obtain ⟨s, hc⟩ := exists_cutfree_of_atomDer (p := n)
        ((atomDer_imp_cons_iff hΓ).mpr (Or.inr ⟨hvn.symm, hu⟩))
          [Formula.atom n] List.mem_cons_self
      exact ⟨s, hc⟩

/-- **A cut atom cannot be reached from a non-matching consequent.**  When the
principal's consequent is not the cut atom, the leaf has no cut-free derivation at
all. -/
theorem no_cutfree_leaf_imp_consequent_ne {Γ : List Formula} {n u v : Nat}
    (hΓ : AtomicList Γ) (hbn : Formula.bot ∉ Γ) (hpn : Formula.atom n ∉ Γ)
    (hvn : v ≠ n) :
    ¬ ∃ s : SDer true (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) [Formula.atom n],
      cutCount s = 0 := by
  rintro ⟨s, hcut⟩
  rcases (exists_cutfree_singleton_imp_iff (Γ := Γ) (n := n) (u := u) (v := v) hΓ).mp
    ⟨s, hcut⟩ with hb | hn | ⟨h', -⟩
  · exact hbn hb
  · exact hpn hn
  · exact hvn h'

/-- **The tail of the only derivation.**  Every cut-free derivation of
`atom u → atom n, Γ ⊢ atom n` with `Γ` atomic missing `⊥` and the cut atom fires
`→L` at the head with a tail containing `atom u`. -/
theorem atom_u_mem_of_imp_cons_leaf {Γ Γ₁ : List Formula} {u v n : Nat}
    (hΓ : AtomicList Γ) (hbn : Formula.bot ∉ Γ) (hpn : Formula.atom n ∉ Γ)
    (hsub : ∀ c ∈ Γ₁, c ∈ Formula.imp (Formula.atom u) (Formula.atom v) :: Γ)
    (s1 : SDer true Γ₁ (Formula.atom u :: [Formula.atom n])) (hcut : cutCount s1 = 0) :
    Formula.atom u ∈ Γ₁ := by
  have hΓ₁ : Frag1List Γ₁ := by
    intro c hc
    rcases List.mem_cons.mp (hsub c hc) with he | he
    · cases he
      exact Or.inr ⟨u, v, rfl⟩
    · exact frag1List_of_atomicList hΓ c he
  have hΔ : AtomicList (Formula.atom u :: [Formula.atom n]) :=
    atomicList_cons_iff.mpr ⟨by simp, atomicList_cons_iff.mpr ⟨by simp, atomicList_nil⟩⟩
  rcases (exists_cutfree_frag1_iff hΓ₁ hΔ).mp ⟨s1, hcut⟩ with hb | ⟨m, hm, hmd⟩
  · rcases List.mem_cons.mp (hsub _ hb) with he | hb'
    · cases he
    · exact absurd hb' hbn
  · rcases List.mem_cons.mp hm with hmu | hmn
    · cases hmu
      rcases atomDer_subset_imp_elim (v := v) hΓ hsub hmd with h | ⟨-, h⟩
      · exact h
      · exact h
    · rcases List.mem_cons.mp hmn with hmn' | hnil
      · cases hmn'
        rcases atomDer_subset_imp_elim (v := v) hΓ hsub hmd with h | ⟨-, h⟩
        · rcases List.mem_cons.mp (hsub _ h) with he | h'
          · cases he
          · exact absurd h' hpn
        · exact h
      · cases hnil

/-- **Where the antecedent must sit.**  A cut-free derivation of
`atom u → atom n, Γ ⊢ atom n` obeying the cut node's discipline (`atom u` avoided
by both explicit tails) is impossible: the only derivation fires `→L` at the head
with a tail containing `atom u`. -/
theorem disciplined_leaf_imp_atom_u {Γ : List Formula} {n u v : Nat} {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hbn : Formula.bot ∉ Γ) (hpn : Formula.atom n ∉ Γ)
    (s : SDer true (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) [Formula.atom n])
    (hcut : cutCount s = 0)
    (hav : ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s) :
    Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv := by
  revert hcut hav
  cases s with
  | ax hp hq =>
      intro hcut hav
      rw [List.mem_singleton] at hq
      cases hq
      rcases List.mem_cons.mp hp with he | hp'
      · cases he
      · exact absurd hp' hpn
  | botL hb =>
      intro hcut hav
      rcases List.mem_cons.mp hb with he | hb'
      · cases he
      · exact absurd hb' hbn
  | sImpL hm hsub s1 s2 =>
      intro hcut hav
      refine Classical.byContradiction ?_
      intro hgoal
      have huΔu : Formula.atom u ∉ Δu := fun h => hgoal (Or.inl h)
      have huΔv : Formula.atom u ∉ Δv := fun h => hgoal (Or.inr h)
      have hnc : NoCopy (Formula.atom u) (SDer.sImpL hm hsub s1 s2) := hav _ huΔu huΔv
      rw [noCopy_sImpL_iff] at hnc
      rcases List.mem_cons.mp hm with he | he
      · cases he
        exact hnc.1 (atom_u_mem_of_imp_cons_leaf hΓ hbn hpn hsub s1
          (by rw [cutCount_sImpL] at hcut; omega))
      · exact absurd (hΓ _ he) (by simp [AtomicF])
  | sImpR hm hsub s0 =>
      intro hcut hav
      rcases List.mem_singleton.mp hm with he
      cases he
  | sFour hm hsub s0 =>
      intro hcut hav
      rcases List.mem_singleton.mp hm with he
      cases he
  | sT hm hsub s0 =>
      intro hcut hav
      rcases List.mem_cons.mp hm with he | he
      · cases he
      · exact absurd (hΓ _ he) (by simp [AtomicF])
  | sMon h1 h2 hsub s1 s2 s3 =>
      intro hcut hav
      rcases List.mem_cons.mp h1 with he | he
      · cases he
      · exact absurd (hΓ _ he) (by simp [AtomicF])
  | sD1 h1 hsub s0 =>
      intro hcut hav
      rcases List.mem_cons.mp h1 with he | he
      · cases he
      · exact absurd (hΓ _ he) (by simp [AtomicF])
  | sD2 h1 h2 hsub s1 s2 s3 =>
      intro hcut hav
      rcases List.mem_cons.mp h1 with he | he
      · cases he
      · exact absurd (hΓ _ he) (by simp [AtomicF])
  | sCut hc u0 v0 =>
      intro hcut hav
      rw [cutCount_sCut] at hcut
      omega

/-- **The disciplined leaf: the antecedent must already be in an explicit tail.**
For atomic `Γ` missing the cut atom, a cut-free derivation of
`atom u → atom v, Γ ⊢ atom n` obeying the cut node's `NoCopy` discipline exists
exactly when `⊥ ∈ Γ`, or the principal is `atom u → atom n` with `atom u ∈ Γ` and
`atom u` in one of the two explicit tails. -/
theorem exists_cutfree_singleton_imp_disciplined_iff {Γ : List Formula} {n u v : Nat}
    {Δu Δv : List Formula} (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ) :
    (∃ s : SDer true (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) [Formula.atom n],
        cutCount s = 0 ∧ ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s) ↔
      (Formula.bot ∈ Γ ∨ (v = n ∧ Formula.atom u ∈ Γ ∧
        (Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv))) := by
  constructor
  · rintro ⟨s, hcut, hav⟩
    by_cases hbΓ : Formula.bot ∈ Γ
    · exact Or.inl hbΓ
    · rcases (exists_cutfree_singleton_imp_iff (Γ := Γ) (n := n) (u := u) (v := v)
        hΓ).mp ⟨s, hcut⟩ with hb | hn | ⟨hvn, hu⟩
      · exact absurd hb hbΓ
      · exact absurd hn hpn
      · exact Or.inr ⟨hvn, hu, disciplined_leaf_imp_atom_u hΓ hbΓ hpn s hcut hav⟩
  · rintro (hb | ⟨hvn, huΓ, hualpha⟩)
    · exact ⟨.botL (List.mem_cons_of_mem _ hb), rfl,
        fun a _ _ => noCopy_botL.mpr trivial⟩
    · rw [hvn]
      -- the `→L` derivation at the head with tail `[atom u]`
      have hsub1 : ∀ c ∈ [Formula.atom u],
          c ∈ Formula.imp (Formula.atom u) (Formula.atom n) :: Γ := by
        intro c hc
        rw [List.mem_singleton] at hc
        subst hc
        exact List.mem_cons_of_mem _ huΓ
      refine ⟨.sImpL (x := Formula.atom u) (y := Formula.atom n)
        (Γ := Formula.imp (Formula.atom u) (Formula.atom n) :: Γ)
        (Γ₁ := [Formula.atom u]) (Δ := [Formula.atom n])
        List.mem_cons_self hsub1
        (.ax (p := u) (Γ := [Formula.atom u]) (Δ := Formula.atom u :: [Formula.atom n])
          List.mem_cons_self List.mem_cons_self)
        (.ax (p := n) (Γ := Formula.atom n :: [Formula.atom u]) (Δ := [Formula.atom n])
          List.mem_cons_self List.mem_cons_self), ?_, ?_⟩
      · simp
      · intro a ha hb
        rw [noCopy_sImpL_iff]
        refine ⟨?_, noCopy_ax.mpr trivial, noCopy_ax.mpr trivial⟩
        intro hmem
        rw [List.mem_singleton] at hmem
        subst hmem
        rcases hualpha with h | h
        · exact ha h
        · exact hb h
/-! ## 2. The criterion with both principals in the one-implication fragment

The right principal `z` joins `y` in `Frag1F`.  The new leaf case is
`z = atom u → atom n`: the leaf `atom u → atom n, Γ ⊢ atom n` closes through `→L`
at `z` with the explicit tail `[atom u]`, and the cut node's discipline admits it
exactly when `atom u` already lies in `Δu ∪ Δv`. -/

/-- **The widened right-leaf test.**  `⊥ ∈ Γ`, `z = ⊥`, or `z = atom u → atom n`
with `atom u` on the left and `atom u` already in one of the cut node's explicit
tails. -/
def LeafRightOK2 (Γ : List Formula) (n : Nat) (z : Formula) (Δu Δv : List Formula) : Prop :=
  Formula.bot ∈ Γ ∨ z = Formula.bot ∨
    ∃ u, z = Formula.imp (Formula.atom u) (Formula.atom n) ∧
      Formula.atom u ∈ Γ ∧ (Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv)

/-- The atomic right-leaf test embeds in the widened one. -/
theorem leafRightOK_imp_leafRightOK2 {Γ : List Formula} {n : Nat} {z : Formula}
    {Δu Δv : List Formula} (h : LeafRightOK Γ z) : LeafRightOK2 Γ n z Δu Δv := by
  rcases h with hb | rfl
  · exact Or.inl hb
  · exact Or.inr (Or.inl rfl)

/-- **The right-leaf reconstruction at `atom u → atom n`.**  `→R` at the cut
node's right principal `z → atom n` with its own explicit tail `Δv`, over a `→L`
step at `z` with the explicit tail `[atom u]`. -/
def reconLeafImpRight (Γ : List Formula) (n u : Nat) (y : Formula) (Δv : List Formula)
    (huΓ : Formula.atom u ∈ Γ)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n))) :
    SDer true Γ (twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n))) :=
  .sImpR (x := Formula.imp (Formula.atom u) (Formula.atom n)) (y := Formula.atom n)
    (Δ := twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n)))
    (Δ₁ := Δv) (by simp [twoΔ]) hsub'
    (.sImpL (x := Formula.atom u) (y := Formula.atom n)
      (Γ := Formula.imp (Formula.atom u) (Formula.atom n) :: Γ)
      (Γ₁ := [Formula.atom u]) (Δ := Formula.atom n :: Δv)
      List.mem_cons_self
      (fun c hc => by
        rw [List.mem_singleton] at hc
        subst hc
        exact List.mem_cons_of_mem _ huΓ)
      (.ax (p := u) (Γ := [Formula.atom u]) (Δ := Formula.atom u :: Formula.atom n :: Δv)
        List.mem_cons_self List.mem_cons_self)
      (.ax (p := n) (Γ := Formula.atom n :: [Formula.atom u]) (Δ := Formula.atom n :: Δv)
        List.mem_cons_self List.mem_cons_self))

theorem reconLeafImpRight_weight (Γ : List Formula) (n u : Nat) (y : Formula)
    (Δv : List Formula) (huΓ : Formula.atom u ∈ Γ)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n))) :
    weight (reconLeafImpRight Γ n u y Δv huΓ hsub') = 4 := by
  simp [reconLeafImpRight, weight]

theorem reconLeafImpRight_cutCount (Γ : List Formula) (n u : Nat) (y : Formula)
    (Δv : List Formula) (huΓ : Formula.atom u ∈ Γ)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n))) :
    cutCount (reconLeafImpRight Γ n u y Δv huΓ hsub') = 0 := by
  simp [reconLeafImpRight]

/-- The reconstruction's only explicit tails are `Δv` and `[atom u]`. -/
theorem reconLeafImpRight_noCopy (Γ : List Formula) (n u : Nat) (y : Formula)
    (Δv : List Formula) (huΓ : Formula.atom u ∈ Γ)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n)))
    {a : Formula} (ha : a ≠ Formula.atom u) (hb : a ∉ Δv) :
    NoCopy a (reconLeafImpRight Γ n u y Δv huΓ hsub') := by
  rw [reconLeafImpRight, noCopy_sImpR_iff, noCopy_sImpL_iff, noCopy_ax, noCopy_ax]
  refine ⟨hb, ?_, trivial, trivial⟩
  simpa using ha

/-- **The widened right leaf condition suffices.** -/
theorem settled_of_leaf_right_concrete2 {Γ : List Formula} {n u : Nat} {y : Formula}
    {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n)))
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y (Formula.imp (Formula.atom u) (Formula.atom n)))
    (hp' : Formula.atom n ∈ Formula.imp (Formula.atom u) (Formula.atom n) :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (huΓ : Formula.atom u ∈ Γ)
    (hualpha : Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv) :
    Settled (leafCut Γ n y (Formula.imp (Formula.atom u) (Formula.atom n)) Δu Δv
      hsub hp hq hsub' hp' hq') := by
  refine settled_of_cutfree_avoids (w := reconLeafImpRight Γ n u y Δv huΓ hsub') ?_ ?_ ?_
  · rw [leafCut_weight, reconLeafImpRight_weight]
    omega
  · intro a ha
    rw [leafCut_noCopy_iff] at ha
    exact reconLeafImpRight_noCopy Γ n u y Δv huΓ hsub'
      (fun h' => by
        rcases hualpha with h | h
        · exact ha.1 (h' ▸ h)
        · exact ha.2 (h' ▸ h)) ha.2
  · exact reconLeafImpRight_cutCount Γ n u y Δv huΓ hsub'

/-- **The complete criterion with both principals in the one-implication
fragment.**  For atomic `Γ` missing the cut atom, `y, z ∈ Frag1F`, the cut node is
settled **iff** some explicit tail contains a principal, or the left leaf closes
(`LeafLeftOK`), or the right leaf closes (`LeafRightOK2`: `⊥ ∈ Γ`, `z = ⊥`, or
`z = atom u → atom n` with `atom u ∈ Γ` and `atom u ∈ Δu ∪ Δv`).

This closes `GbMDLLeafSeq2`'s row 1: the right principal leaves `AtomicF`, and the
leaf is decided by the discipline, not by identity completeness. -/
theorem settled_iff_tail_or_leaf_frag2 {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
      ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
          (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv) := by
  constructor
  · intro hs
    rcases settled_cutfree_leaves hΓ hsub hp hq hsub' hp' hq' hs with
      hP | ⟨s, hcut, _⟩ | ⟨s, hcut, hdisc⟩
    · exact Or.inl hP
    · -- the left leaf, decided exactly as in `GbMDLLeafSeq2`
      have hfrag : Frag1List (Formula.atom n :: Γ) :=
        frag1List_cons_atom (frag1List_of_atomicList hΓ)
      rcases hy with hyA | ⟨u, v, hyv⟩
      · rcases (exists_cutfree_singleton_iff hfrag hyA).mp ⟨s, hcut⟩ with hb | ⟨m, hym, hmd⟩
        · rcases List.mem_cons.mp hb with he | hb'
          · cases he
          · exact Or.inr (Or.inl (Or.inl hb'))
        · rcases atomDer_single_atom hΓ hmd with he | hmΓ
          · exact absurd (hym.trans (by rw [he])) hyn
          · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨m, hym, hmΓ⟩)))
      · subst hyv
        rcases (exists_cutfree_imp_right_iff hfrag).mp ⟨s, hcut⟩ with hb | hd
        · rcases List.mem_cons.mp hb with he | hb'
          · cases he
          · exact Or.inr (Or.inl (Or.inl hb'))
        · rcases atomDer_two_atoms hΓ hd with he | he | he
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u, v, rfl, Or.inl he⟩)))
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u, v, rfl, Or.inr (Or.inl he)⟩)))
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u, v, rfl, Or.inr (Or.inr he)⟩)))
    · -- the right leaf, now with `z` in the one-implication fragment
      rcases hz with hzA | ⟨u, v, hzv⟩
      · have hfrag : Frag1List (z :: Γ) :=
          frag1List_cons (Or.inl hzA) (frag1List_of_atomicList hΓ)
        rcases (exists_cutfree_singleton_iff hfrag (by simp : AtomicF (Formula.atom n))).mp
          ⟨s, hcut⟩ with hb | ⟨m, hm, hmd⟩
        · rcases List.mem_cons.mp hb with he | hb'
          · exact Or.inr (Or.inr (Or.inr (Or.inl he.symm)))
          · exact Or.inr (Or.inr (Or.inl hb'))
        · have hmn : m = n := by cases hm; rfl
          subst hmn
          rcases atomDer_atomic_cons hzA hΓ hmd with he | hmΓ
          · exact absurd he hzn
          · exact absurd hmΓ hpn
      · subst hzv
        rcases (exists_cutfree_singleton_imp_disciplined_iff (Γ := Γ) (n := n) (u := u)
          (v := v) (Δu := Δu) (Δv := Δv) hΓ hpn).mp ⟨s, hcut, hdisc⟩ with
          hb | ⟨hvn, huΓ, hualpha⟩
        · exact Or.inr (Or.inr (Or.inl hb))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨u, by rw [hvn], huΓ, hualpha⟩)))
  · rintro (hP | hLL | hLR)
    · rcases hP with ⟨c, hmem, hc | hc⟩
      · subst hc
        exact settled_of_principal_left hsub hp hq hsub' hp' hq' hyn hmem
      · subst hc
        exact settled_of_principal_right hsub hp hq hsub' hp' hq' hmem
    · exact settled_of_leaf_left_concrete hsub hp hq hsub' hp' hq' hLL
    · rcases hLR with hb | hzbot | ⟨u, hzv, huΓ, hualpha⟩
      · exact settled_of_bot hsub hp hq hsub' hp' hq' hb
      · subst hzbot
        exact settled_of_leaf_right_concrete hsub hp hq hsub' hp' hq' (Or.inr rfl)
      · subst hzv
        exact settled_of_leaf_right_concrete2 hsub hp hq hsub' hp' hq' huΓ hualpha

/-- **The residual side with both principals in the one-implication fragment.** -/
theorem leafCut_cutResidual_of_no_principal_frag2 {Γ : List Formula} {n : Nat}
    {y z : Formula} {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hnoP : ¬ ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
      (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n)))
    (hnoleaf : ¬ (LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv)) :
    CutResidual rfl (leftPrem Γ n y z Δu hsub hp hq)
      (rightPrem Γ n y z Δv hsub' hp' hq') := by
  have hns : ¬ Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    intro hs
    rcases (settled_iff_tail_or_leaf_frag2 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq').mp
      hs with h | h
    · exact hnoP h
    · exact hnoleaf h
  rcases settled_or_residual rfl (leftPrem Γ n y z Δu hsub hp hq)
    (rightPrem Γ n y z Δv hsub' hp' hq') with h | h
  · exact absurd h hns
  · exact h

/-- **The criterion on `HardShape`, both principals in the one-implication
fragment.**  The right-leaf disjunct is stated witness-free: `⊥ ∈ Γ`, `z = ⊥`, or
`z = atom u → atom n` with `atom u ∈ Γ` and the cut node failing to avoid
`atom u` — i.e. `atom u` already sits in one of its explicit tails. -/
theorem hardShape_settled_iff_leaf_frag2 {Γ Δ : List Formula} {n : Nat} {y z : Formula}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) (hΔ : Δ = twoΔ n y z)
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : Frag1F z) (hzn : z ≠ Formula.atom n) :
    Settled (SDer.sCut rfl u v) ↔
      ((¬ NoCopy (Formula.imp (Formula.atom n) y) (SDer.sCut rfl u v) ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n)) (SDer.sCut rfl u v)) ∨
        LeafLeftOK Γ n y ∨
        (Formula.bot ∈ Γ ∨ z = Formula.bot ∨
          ∃ u', z = Formula.imp (Formula.atom u') (Formula.atom n) ∧
            Formula.atom u' ∈ Γ ∧ ¬ NoCopy (Formula.atom u') (SDer.sCut rfl u v))) := by
  obtain ⟨Δu, y', z', Δv, hmem, hya, hza, haΓ, haΔ, ⟨hm, hsub, hp, hq, rfl⟩,
    ⟨hm', hsub', hp', hq', rfl⟩⟩ := h
  subst hΔ
  have hy' : y' = y := by
    have hm2 : Formula.imp (Formula.atom n) y' ∈ twoΔ n y z := by
      rcases List.mem_cons.mp hm with h' | h'
      · cases h'
      · exact h'
    rcases mem_twoΔ_cases hm2 with h' | h'
    · cases h'
      rfl
    · exfalso
      cases h'
      exact hya rfl
  have hz' : z' = z := by
    rcases mem_twoΔ_cases hm' with h' | h'
    · exfalso
      cases h'
      exact hza rfl
    · cases h'
      rfl
  cases hy'.symm
  cases hz'.symm
  have hmain := settled_iff_tail_or_leaf_frag2 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq'
  have htail : (∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ↔
      (¬ NoCopy (Formula.imp (Formula.atom n) y)
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n))
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) :=
    alphabet_iff_noCopy hsub hp hq hsub' hp' hq'
  have hright : LeafRightOK2 Γ n z Δu Δv ↔
      (Formula.bot ∈ Γ ∨ z = Formula.bot ∨
        ∃ u', z = Formula.imp (Formula.atom u') (Formula.atom n) ∧
          Formula.atom u' ∈ Γ ∧
            ¬ NoCopy (Formula.atom u') (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) := by
    constructor
    · rintro (hb | hzb | ⟨u', hzu, huΓ, hualpha⟩)
      · exact Or.inl hb
      · exact Or.inr (Or.inl hzb)
      · refine Or.inr (Or.inr ⟨u', hzu, huΓ, ?_⟩)
        intro hnc
        rw [leafCut_noCopy_iff] at hnc
        rcases hualpha with h | h
        · exact hnc.1 h
        · exact hnc.2 h
    · rintro (hb | hzb | ⟨u', hzu, huΓ, hnc⟩)
      · exact Or.inl hb
      · exact Or.inr (Or.inl hzb)
      · refine Or.inr (Or.inr ⟨u', hzu, huΓ, ?_⟩)
        exact Classical.byContradiction fun hnot =>
          hnc ((leafCut_noCopy_iff Γ n y z Δu Δv hsub hp hq hsub' hp' hq' _).mpr
            ⟨fun h => hnot (Or.inl h), fun h => hnot (Or.inr h)⟩)
  have htarget : Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
      ((¬ NoCopy (Formula.imp (Formula.atom n) y)
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n))
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) ∨
        LeafLeftOK Γ n y ∨
        (Formula.bot ∈ Γ ∨ z = Formula.bot ∨
          ∃ u', z = Formula.imp (Formula.atom u') (Formula.atom n) ∧
            Formula.atom u' ∈ Γ ∧
              ¬ NoCopy (Formula.atom u')
                (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq'))) := by
    refine hmain.trans ?_
    rw [htail, hright]
  exact htarget
/-! ### 2.1 The widened leaf test in pattern-matching form

`LeafRightOK2` quantifies over the antecedent `u` only through the equation
`z = atom u → atom n`, so the test is a pattern match on `z` followed by decidable
side conditions — no search over `Nat` remains.  The `Decidable` instances below
consume exactly this form. -/

/-- The widened right-leaf test in pattern-matching form. -/
def LeafRightOK2m (Γ : List Formula) (n : Nat) : Formula → List Formula → List Formula → Prop
  | Formula.imp (Formula.atom u) (Formula.atom v), Δu, Δv =>
      v = n ∧ Formula.atom u ∈ Γ ∧ (Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv)
  | Formula.bot, _, _ => True
  | _, _, _ => False

/-- The antecedent instance of the pattern-matching form. -/
theorem LeafRightOK2m_imp (Γ : List Formula) (n u : Nat) (Δu Δv : List Formula)
    (huΓ : Formula.atom u ∈ Γ) (hmem : Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv) :
    LeafRightOK2m Γ n (Formula.imp (Formula.atom u) (Formula.atom n)) Δu Δv :=
  ⟨rfl, huΓ, hmem⟩

/-- **The widened leaf test as a pattern match on `z`.** -/
theorem leafRightOK2_iff_match (Γ : List Formula) (n : Nat) (z : Formula)
    (Δu Δv : List Formula) :
    LeafRightOK2 Γ n z Δu Δv ↔ Formula.bot ∈ Γ ∨ LeafRightOK2m Γ n z Δu Δv := by
  constructor
  · rintro (hb | hzb | ⟨u, hzu, huΓ, hmem⟩)
    · exact Or.inl hb
    · subst hzb
      exact Or.inr trivial
    · rw [hzu]
      exact Or.inr (LeafRightOK2m_imp Γ n u Δu Δv huΓ hmem)
  · rintro (hb | hm)
    · exact Or.inl hb
    · cases z with
      | bot => exact Or.inr (Or.inl rfl)
      | atom k => exact hm.elim
      | box b => exact hm.elim
      | ob p q => exact hm.elim
      | imp x y =>
        cases x with
        | atom u =>
          cases y with
          | atom v => exact Or.inr (Or.inr ⟨u, by rw [hm.1], hm.2.1, hm.2.2⟩)
          | bot => exact hm.elim
          | imp _ _ => exact hm.elim
          | box _ => exact hm.elim
          | ob _ _ => exact hm.elim
        | bot => exact hm.elim
        | imp _ _ => exact hm.elim
        | box _ => exact hm.elim
        | ob _ _ => exact hm.elim

/-- **The pattern-matching form is decidable**: the case on `z` resolves the
antecedent, and the remaining conditions are an equation on `Nat` and list
memberships. -/
instance leafRightOK2mDecidable (Γ : List Formula) (n : Nat) :
    ∀ (z : Formula) (Δu Δv : List Formula), Decidable (LeafRightOK2m Γ n z Δu Δv) := by
  intro z Δu Δv
  cases z with
  | bot => exact isTrue trivial
  | atom k => exact isFalse (fun h => h)
  | box b => exact isFalse (fun h => h)
  | ob p q => exact isFalse (fun h => h)
  | imp x y =>
      cases x with
      | atom u =>
          cases y with
          | atom v =>
              by_cases hv : v = n
              · subst hv
                by_cases hu : Formula.atom u ∈ Γ
                · by_cases hm : Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv
                  · exact isTrue ⟨rfl, hu, hm⟩
                  · exact isFalse (fun h => hm h.2.2)
                · exact isFalse (fun h => hu h.2.1)
              · exact isFalse (fun h => hv h.1)
          | bot => exact isFalse (fun h => h)
          | imp _ _ => exact isFalse (fun h => h)
          | box _ => exact isFalse (fun h => h)
          | ob _ _ => exact isFalse (fun h => h)
      | bot => exact isFalse (fun h => h)
      | imp _ _ => exact isFalse (fun h => h)
      | box _ => exact isFalse (fun h => h)
      | ob _ _ => exact isFalse (fun h => h)

/-- **The widened leaf test is decidable.** -/
instance leafRightOK2Decidable (Γ : List Formula) (n : Nat) (z : Formula) (Δu Δv : List Formula) :
    Decidable (LeafRightOK2 Γ n z Δu Δv) :=
  haveI := leafRightOK2mDecidable Γ n z Δu Δv
  decidable_of_iff _ (leafRightOK2_iff_match Γ n z Δu Δv).symm

/-- The left-leaf test in pattern-matching form. -/
def LeafLeftOKm (Γ : List Formula) (n : Nat) : Formula → Prop
  | Formula.atom m => Formula.atom m ∈ Γ
  | Formula.imp (Formula.atom u) (Formula.atom v) => (v = u ∨ v = n ∨ Formula.atom v ∈ Γ)
  | Formula.bot => False
  | _ => False

/-- **The left-leaf test as a pattern match on `y`.** -/
theorem leafLeftOK_iff_match (Γ : List Formula) (n : Nat) (y : Formula) :
    LeafLeftOK Γ n y ↔ Formula.bot ∈ Γ ∨ LeafLeftOKm Γ n y := by
  constructor
  · rintro (hb | ⟨m, hym, hmΓ⟩ | ⟨u, v, hyv, hv⟩)
    · exact Or.inl hb
    · rw [hym]
      exact Or.inr hmΓ
    · rw [hyv]
      exact Or.inr hv
  · rintro (hb | hm)
    · exact Or.inl hb
    · cases y with
      | bot => exact hm.elim
      | atom m => exact Or.inr (Or.inl ⟨m, rfl, hm⟩)
      | box b => exact hm.elim
      | ob p q => exact hm.elim
      | imp x y =>
        cases x with
        | atom u =>
          cases y with
          | atom v => exact Or.inr (Or.inr ⟨u, v, rfl, hm⟩)
          | bot => exact hm.elim
          | imp _ _ => exact hm.elim
          | box _ => exact hm.elim
          | ob _ _ => exact hm.elim
        | bot => exact hm.elim
        | imp _ _ => exact hm.elim
        | box _ => exact hm.elim
        | ob _ _ => exact hm.elim

/-- **The pattern-matching left-leaf form is decidable.** -/
instance leafLeftOKmDecidable (Γ : List Formula) (n : Nat) :
    ∀ (y : Formula), Decidable (LeafLeftOKm Γ n y) := by
  intro y
  cases y with
  | bot => exact isFalse (fun h => h)
  | atom m => exact (inferInstance : Decidable (Formula.atom m ∈ Γ))
  | box b => exact isFalse (fun h => h)
  | ob p q => exact isFalse (fun h => h)
  | imp x y =>
      cases x with
      | atom u =>
          cases y with
          | atom v =>
              exact (inferInstance : Decidable (v = u ∨ v = n ∨ Formula.atom v ∈ Γ))
          | bot => exact isFalse (fun h => h)
          | imp _ _ => exact isFalse (fun h => h)
          | box _ => exact isFalse (fun h => h)
          | ob _ _ => exact isFalse (fun h => h)
      | bot => exact isFalse (fun h => h)
      | imp _ _ => exact isFalse (fun h => h)
      | box _ => exact isFalse (fun h => h)
      | ob _ _ => exact isFalse (fun h => h)

/-- **The left leaf is decidable.** -/
instance leafLeftOKDecidable (Γ : List Formula) (n : Nat) (y : Formula) :
    Decidable (LeafLeftOK Γ n y) :=
  haveI := leafLeftOKmDecidable Γ n y
  decidable_of_iff _ (leafLeftOK_iff_match Γ n y).symm

/-- **`Settled` is decidable with both principals in the one-implication
fragment.**  The criterion is a bounded search over the two explicit tails together
with the two decidable leaf tests. -/
def settled_decidable_frag2 {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    Decidable (Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) :=
  haveI := tailConditionDecidable (Formula.imp (Formula.atom n) y)
    (Formula.imp z (Formula.atom n)) Δu Δv
  haveI := leafLeftOKDecidable Γ n y
  haveI := leafRightOK2Decidable Γ n z Δu Δv
  decidable_of_iff _
    (settled_iff_tail_or_leaf_frag2 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq').symm

/-! ## 3. Row 2: the `sImpL`-constrained criterion

`frag1_left_context_breaks_criterion` shows that no tail-or-leaf criterion can
hold once the cut node's own left context leaves the atomic fragment: over
`[p → p]` the self-implication settles the node through a single `sImpL` step
(`sqW`).  The criterion that does hold for arbitrary `Γ` and arbitrary principals
constrains the derivations instead of the leaves: the third disjunct is the
existence of a strictly lighter cut-free same-conclusion derivation whose explicit
tails avoid everything the cut node's own tails avoid.  The `sImpL`
reconstructions are exactly its witnesses, and over atomic `Γ` the disjunct
collapses back to the leaf tests (the root can never be `sImpL`). -/

/-- **The strict alphabet criterion.**  A settled cut node has a cut-free
same-conclusion derivation that is strictly lighter and whose explicit tails avoid
everything the cut node's own tails avoid.  A closed cut lands at weight at most
four against the node's weight of at least eight; a rebuilt cut lands strictly
below by the relocation step's own measure decrease. -/
theorem exists_cutfree_avoids_lt {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (hs : Settled (SDer.sCut rfl u v)) :
    ∃ w : SDer true Γ Δ, cutCount w = 0 ∧ AvoidsOf u v w ∧
      weight w < weight (SDer.sCut rfl u v) := by
  rcases (settled_sCut_iff rfl u v).mp hs with hd | ⟨R, hR⟩
  · obtain ⟨d⟩ := hd
    refine ⟨d.der, cutCount_discharge d, fun a _ => ?_, ?_⟩
    · exact emptyTails_noCopyAll d.der (emptyTails_discharge d) (S := [a]) a
        (List.mem_singleton_self a)
    · have h1 : weight d.der ≤ 4 := by
        have hle := ssize_discharge_le d
        simp only [weight, cutCount_discharge d]
        omega
      have h2 : 8 ≤ weight (SDer.sCut rfl u v) := by
        have h3 := ssize_pos u
        have h4 := ssize_pos v
        simp only [weight, cutCount_sCut rfl, ssize_sCut]
        omega
      omega
  · have hbase : ∀ a, NoCopy a (SDer.sCut rfl u v) → NoCopy a R.der := by
      intro a ha
      refine R.noCopyAll [a] ?_ a (List.mem_singleton_self a)
      intro c hc
      rw [List.mem_singleton] at hc
      subst hc
      exact ha
    obtain ⟨w, hcut, hav, hle⟩ :=
      exists_cutfree_avoids_of_settled (B := fun a => ¬ NoCopy a (SDer.sCut rfl u v)) hR
        (fun a hnn => hbase a (Classical.byContradiction hnn))
    refine ⟨w, hcut, fun a ha => hav a (fun hn => hn ha), ?_⟩
    have hlt := R.weight_lt
    omega

/-- **The `sImpL`-constrained criterion, arbitrary left context and arbitrary
principals.**  The cut node over `[p → y, z → p]` is settled exactly when it has
a strictly lighter cut-free same-conclusion derivation whose explicit tails avoid
everything the cut node's own tails avoid.  Beyond the tail and leaf tests, the
witnesses of this disjunct are precisely the `sImpL` reconstructions — `sqW` over
`[p → p]` is the canonical one. -/
theorem settled_iff_disciplined_cutfree (Γ : List Formula) (n : Nat) (y z : Formula)
    (Δu Δv : List Formula)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
      ∃ w : SDer true Γ (twoΔ n y z), cutCount w = 0 ∧
        (∀ a, a ∉ Δu → a ∉ Δv → NoCopy a w) ∧
          weight w < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  constructor
  · intro hs
    obtain ⟨w, hcut, hav, hlt⟩ := exists_cutfree_avoids_lt hs
    exact ⟨w, hcut,
      fun a ha hb => hav a ((leafCut_noCopy_iff Γ n y z Δu Δv hsub hp hq hsub' hp' hq' a).mpr
        ⟨ha, hb⟩), hlt⟩
  · rintro ⟨w, hcut, hdis, hlt⟩
    exact settled_of_cutfree_avoids w hlt
      (fun a ha => by
        rw [leafCut_noCopy_iff] at ha
        exact hdis a ha.1 ha.2) hcut

/-- **The criterion as a disjunction.**  Tail principals, the two leaf tests, or
the `sImpL`-constrained closure.  This is the form that survives an arbitrary left
context: the first three disjuncts are the closed-form reconstructions, the last is
the derivation-level condition that `frag1_left_context_breaks_criterion` forces. -/
theorem settled_iff_tail_or_leaf_or_closure {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hyn : y ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
      ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
          (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv ∨
          ∃ w : SDer true Γ (twoΔ n y z), cutCount w = 0 ∧
            (∀ a, a ∉ Δu → a ∉ Δv → NoCopy a w) ∧
              weight w < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) := by
  constructor
  · intro hs
    exact Or.inr (Or.inr (Or.inr
      ((settled_iff_disciplined_cutfree Γ n y z Δu Δv hsub hp hq hsub' hp' hq').mp hs)))
  · rintro (hP | hLL | hLR | hclo)
    · rcases hP with ⟨c, hmem, hc | hc⟩
      · subst hc
        exact settled_of_principal_left hsub hp hq hsub' hp' hq' hyn hmem
      · subst hc
        exact settled_of_principal_right hsub hp hq hsub' hp' hq' hmem
    · exact settled_of_leaf_left_concrete hsub hp hq hsub' hp' hq' hLL
    · rcases hLR with hb | hzbot | ⟨u, hzv, huΓ, hualpha⟩
      · exact settled_of_bot hsub hp hq hsub' hp' hq' hb
      · subst hzbot
        exact settled_of_leaf_right_concrete hsub hp hq hsub' hp' hq' (Or.inr rfl)
      · subst hzv
        exact settled_of_leaf_right_concrete2 hsub hp hq hsub' hp' hq' huΓ hualpha
    · exact (settled_iff_disciplined_cutfree Γ n y z Δu Δv hsub hp hq hsub' hp' hq').mpr hclo

/-- **Over atomic `Γ` the closure collapses to the leaf tests.**  The `sImpL`
disjunct is equivalent to the tail-and-leaf criterion of §2 whenever `Γ` is atomic
and both principals lie in the one-implication fragment: the root of any cut-free
reconstruction is `→R` at one of the two principals (or `ax`/`⊥`-left), because
`Γ` supplies no implication to fire `→L` on. -/
theorem disciplined_cutfree_iff_leaf_of_atomic {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    (∃ w : SDer true Γ (twoΔ n y z), cutCount w = 0 ∧
        (∀ a, a ∉ Δu → a ∉ Δv → NoCopy a w) ∧
          weight w < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) ↔
      ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
          (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv) := by
  rw [← settled_iff_disciplined_cutfree Γ n y z Δu Δv hsub hp hq hsub' hp' hq']
  exact settled_iff_tail_or_leaf_frag2 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq'

/-! ### 3.1 Verification against `frag1_left_context_breaks_criterion`

Over `sqΓ = [p → p]` the tail test and both leaf tests fail, but the closure holds
with the `sImpL` reconstruction `sqW` as its witness — so the widened criterion is
satisfied *only* through its `sImpL` disjunct. -/

/-- **The counterexample satisfies the closure.**  `sqW` is cut-free, disciplined
with respect to the cut node's alphabet (`{p}`), and weighs five against the node's
ten. -/
theorem sq_imp_closure :
    ∃ w : SDer true sqΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)), cutCount w = 0 ∧
      (∀ a, a ∉ [Formula.atom 0] → a ∉ ([] : List Formula) → NoCopy a w) ∧
        weight w < weight (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
          sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) := by
  refine ⟨sqW, sqW_cutCount, ?_, ?_⟩
  · intro a ha hb
    rw [sqW, noCopy_sImpL_iff]
    refine ⟨by simp, ?_, ?_⟩
    · rw [sqW₁, noCopy_sImpR_iff]
      exact ⟨by simpa using ha, noCopy_ax.mpr trivial⟩
    · rw [sqW₂, noCopy_sImpR_iff]
      exact ⟨by simp, noCopy_ax.mpr trivial⟩
  · rw [sqW_weight, sq_cut_weight]
    omega

/-- **All three closed-form tests fail on the counterexample**: no explicit tail
contains a principal and neither leaf condition holds. -/
theorem sq_closed_form_tests_fail :
    (¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
        (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
          c = Formula.imp (Formula.atom 2) (Formula.atom 0))) ∧
      ¬ LeafLeftOK sqΓ 0 (Formula.atom 1) ∧
      ¬ LeafRightOK2 sqΓ 0 (Formula.atom 2) [Formula.atom 0] ([] : List Formula) := by
  refine ⟨sq_no_principal, ?_, ?_⟩
  · intro h
    rcases h with hb | ⟨m, hm, hmem⟩ | ⟨u, v, hv, -⟩
    · simp [sqΓ] at hb
    · rw [sqΓ] at hmem
      simp at hmem
    · cases hv
  · intro h
    rcases h with hb | hzb | ⟨u, hzu, -, -⟩
    · simp [sqΓ] at hb
    · cases hzb
    · cases hzu

/-- **The counterexample satisfies the widened criterion, only through the closure.**
`sqΓ` is settled, all three closed-form tests fail, and the `sImpL` closure holds:
this is exactly `frag1_left_context_breaks_criterion` read against the widened
criterion. -/
theorem sq_satisfies_widened_criterion :
    Settled (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
      sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) ∧
      (¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
        (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
          c = Formula.imp (Formula.atom 2) (Formula.atom 0))) ∧
      ¬ LeafLeftOK sqΓ 0 (Formula.atom 1) ∧
      ¬ LeafRightOK2 sqΓ 0 (Formula.atom 2) [Formula.atom 0] ([] : List Formula) ∧
      (∃ w : SDer true sqΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)), cutCount w = 0 ∧
        (∀ a, a ∉ [Formula.atom 0] → a ∉ ([] : List Formula) → NoCopy a w) ∧
          weight w < weight (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
            sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq)) := by
  obtain ⟨h1, h2, h3⟩ := sq_closed_form_tests_fail
  exact ⟨sq_settled, h1, h2, h3, sq_imp_closure⟩

/-! ### 3.2 Verification against `hard_cutResidual_leaf`

The canonical residual's alphabet is exactly `{p}`, and no disciplined cut-free
derivation below the node's weight exists: the closure disjunct would settle it,
contradicting the residual. -/

/-- **The residual fails the closure.** scored against the same cut node as
`hard_cutResidual_leaf`. -/
theorem hard_imp_closure_fails :
    ¬ ∃ w : SDer true hardΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)), cutCount w = 0 ∧
      (∀ a, a ∉ [hardA] → a ∉ ([] : List Formula) → NoCopy a w) ∧
        weight w < weight (leafCut hardΓ 0 (Formula.atom 1) (Formula.atom 2) [hardA] []
          hardU_hsub (by simp [hardΓ]) (by simp [hardA]) hardV_hsub (by simp [hardA, hardΓ])
          (by simp)) := by
  rintro ⟨w, hcut, hdis, hlt⟩
  have hs : Settled (leafCut hardΓ 0 (Formula.atom 1) (Formula.atom 2) [hardA] []
      hardU_hsub (by simp [hardΓ]) (by simp [hardA]) hardV_hsub (by simp [hardA, hardΓ])
      (by simp)) := by
    refine settled_of_cutfree_avoids w hlt ?_ hcut
    intro a ha
    rw [leafCut_noCopy_iff] at ha
    exact hdis a ha.1 ha.2
  exact hard_not_settled hs

/-- **The residual fails every disjunct of the widened criterion at the algebraic
level**: both closed-form leaf tests and the closure. -/
theorem hard_fails_widened_criterion :
    (¬ LeafLeftOK hardΓ 0 (Formula.atom 1)) ∧
      (¬ LeafRightOK2 hardΓ 0 (Formula.atom 2) [hardA] ([] : List Formula)) ∧
      (¬ ∃ w : SDer true hardΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)), cutCount w = 0 ∧
        (∀ a, a ∉ [hardA] → a ∉ ([] : List Formula) → NoCopy a w) ∧
          weight w < weight (leafCut hardΓ 0 (Formula.atom 1) (Formula.atom 2) [hardA] []
            hardU_hsub (by simp [hardΓ]) (by simp [hardA]) hardV_hsub (by simp [hardA, hardΓ])
            (by simp))) := by
  refine ⟨?_, ?_, hard_imp_closure_fails⟩
  · intro h
    rcases h with hb | ⟨m, hm, hmem⟩ | ⟨u, v, hv, -⟩
    · simp [hardΓ] at hb
    · rw [hardΓ] at hmem
      simp at hmem
    · cases hv
  · intro h
    rcases h with hb | hzb | ⟨u, hzu, -, -⟩
    · simp [hardΓ] at hb
    · cases hzb
    · cases hzu

/-- **The residual is a residual, restated with the closure.**  Combining
`hard_cutResidual_leaf` with the failure of the closure. -/
theorem hard_cutResidual_leaf_frag2 :
    CutResidual rfl hardU hardV ∧
      (¬ ∃ w : SDer true hardΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)), cutCount w = 0 ∧
        (∀ a, a ∉ [hardA] → a ∉ ([] : List Formula) → NoCopy a w) ∧
          weight w < weight (leafCut hardΓ 0 (Formula.atom 1) (Formula.atom 2) [hardA] []
            hardU_hsub (by simp [hardΓ]) (by simp [hardA]) hardV_hsub (by simp [hardA, hardΓ])
            (by simp))) :=
  ⟨hard_cutResidual_leaf, hard_imp_closure_fails⟩

/-! ## 4. The assembly -/

/-- **The seventh rung on the widened principal layer, with the `sImpL`
closure.**  Records:

* the undisciplined right-leaf characterization when the right principal is
  `atom u → atom v` (§1);
* the disciplined one, where the antecedent must already be in an explicit tail
  (§1) — row 1 of `GbMDLLeafSeq2`;
* the exact criterion with both principals in the one-implication fragment
  (§2), the residual corollary and the `HardShape` form;
* the `sImpL`-constrained criterion over arbitrary left contexts and principals
  (§3), and its collapse to the leaf tests over atomic `Γ`;
* the two verifications: the `[p → p]` counterexample satisfies the closure only
  through `sqW`, and the canonical residual fails it. -/
theorem stripe_seven_leaf_frag2 :
    -- 1. the undisciplined right leaf beyond `AtomicF`
    (∀ {Γ : List Formula} {n u v : Nat}, AtomicList Γ →
      ((∃ s : SDer true (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) [Formula.atom n],
          cutCount s = 0) ↔
        (Formula.bot ∈ Γ ∨ Formula.atom n ∈ Γ ∨ (v = n ∧ Formula.atom u ∈ Γ)))) ∧
    -- 2. the disciplined right leaf: the antecedent must be in an explicit tail
    (∀ {Γ : List Formula} {n u v : Nat} {Δu Δv : List Formula}, AtomicList Γ →
      Formula.atom n ∉ Γ →
      ((∃ s : SDer true (Formula.imp (Formula.atom u) (Formula.atom v) :: Γ) [Formula.atom n],
          cutCount s = 0 ∧ ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s) ↔
        (Formula.bot ∈ Γ ∨ (v = n ∧ Formula.atom u ∈ Γ ∧
          (Formula.atom u ∈ Δu ∨ Formula.atom u ∈ Δv))))) ∧
    -- 3. the criterion with both principals in the one-implication fragment
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
      (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
      (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
        ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
            (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
          LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv)) ∧
    -- 4. the criterion on `HardShape`, witness-free
    (∀ {Γ Δ : List Formula} {n : Nat} {y z : Formula}
      {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ},
      HardShape u v → Δ = twoΔ n y z →
      AtomicList Γ → Formula.atom n ∉ Γ → Frag1F y → y ≠ Formula.atom n →
      Frag1F z → z ≠ Formula.atom n →
      (Settled (SDer.sCut rfl u v) ↔
        ((¬ NoCopy (Formula.imp (Formula.atom n) y) (SDer.sCut rfl u v) ∨
          ¬ NoCopy (Formula.imp z (Formula.atom n)) (SDer.sCut rfl u v)) ∨
          LeafLeftOK Γ n y ∨
          (Formula.bot ∈ Γ ∨ z = Formula.bot ∨
            ∃ u', z = Formula.imp (Formula.atom u') (Formula.atom n) ∧
              Formula.atom u' ∈ Γ ∧
                ¬ NoCopy (Formula.atom u') (SDer.sCut rfl u v))))) ∧
    -- 5. the residual corollary
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
      (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
      (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      (¬ ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) →
      ¬ (LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv) →
      CutResidual rfl (leftPrem Γ n y z Δu hsub hp hq)
        (rightPrem Γ n y z Δv hsub' hp' hq')) ∧
    -- 6. the `sImpL`-constrained criterion, arbitrary left context and principals
    (∀ (Γ : List Formula) (n : Nat) (y z : Formula) (Δu Δv : List Formula)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      (Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
        ∃ w : SDer true Γ (twoΔ n y z), cutCount w = 0 ∧
          (∀ a, a ∉ Δu → a ∉ Δv → NoCopy a w) ∧
            weight w < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq'))) ∧
    -- 7. over atomic `Γ` the closure collapses to the leaf tests
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
      (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
      (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      ((∃ w : SDer true Γ (twoΔ n y z), cutCount w = 0 ∧
          (∀ a, a ∉ Δu → a ∉ Δv → NoCopy a w) ∧
            weight w < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) ↔
        ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
            (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
          LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv))) ∧
    -- 8. the counterexample satisfies the widened criterion through `sqW` only
    (Settled (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
        sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) ∧
      (¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
        (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
          c = Formula.imp (Formula.atom 2) (Formula.atom 0))) ∧
      ¬ LeafLeftOK sqΓ 0 (Formula.atom 1) ∧
      ¬ LeafRightOK2 sqΓ 0 (Formula.atom 2) [Formula.atom 0] ([] : List Formula) ∧
      (∃ w : SDer true sqΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)), cutCount w = 0 ∧
        (∀ a, a ∉ [Formula.atom 0] → a ∉ ([] : List Formula) → NoCopy a w) ∧
          weight w < weight (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
            sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq))) ∧
    -- 9. the canonical residual fails it
    (CutResidual rfl hardU hardV ∧
      (¬ ∃ w : SDer true hardΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)), cutCount w = 0 ∧
        (∀ a, a ∉ [hardA] → a ∉ ([] : List Formula) → NoCopy a w) ∧
          weight w < weight (leafCut hardΓ 0 (Formula.atom 1) (Formula.atom 2) [hardA] []
            hardU_hsub (by simp [hardΓ]) (by simp [hardA]) hardV_hsub (by simp [hardA, hardΓ])
            (by simp)))) ∧
    -- 10. the split is decidable with both principals in the fragment
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
      (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
      (hz : Frag1F z) (hzn : z ≠ Formula.atom n)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      Nonempty (Decidable (Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')))) :=
  ⟨fun hΓ => exists_cutfree_singleton_imp_iff hΓ,
    fun hΓ hpn => exists_cutfree_singleton_imp_disciplined_iff hΓ hpn,
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      settled_iff_tail_or_leaf_frag2 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq',
    fun h hΔ hΓ hpn hy hyn hz hzn =>
      hardShape_settled_iff_leaf_frag2 h hΔ hΓ hpn hy hyn hz hzn,
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      leafCut_cutResidual_of_no_principal_frag2 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq',
    fun Γ n y z Δu Δv hsub hp hq hsub' hp' hq' =>
      settled_iff_disciplined_cutfree Γ n y z Δu Δv hsub hp hq hsub' hp' hq',
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      disciplined_cutfree_iff_leaf_of_atomic hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq',
    sq_satisfies_widened_criterion,
    hard_cutResidual_leaf_frag2,
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      ⟨settled_decidable_frag2 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq'⟩⟩

end Scripture.Vedic.GbMDLLeafSeq3
