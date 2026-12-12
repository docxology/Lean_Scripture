import Scripture.Vedic.GbMDLLeafSeq3

/-!
# Layer 3 — GbMDL: the closed form of the `sImpL` closure over one-implication
left contexts

`GbMDLLeafSeq3` reduced the `HardShape` split to the derivation-level criterion
`settled_iff_disciplined_cutfree`:

`Settled (leafCut …) ↔ ∃ w, cutCount w = 0 ∧ (every explicit tail of w avoids
everything the cut node avoids) ∧ weight w < weight (leafCut …)`,

proved it for arbitrary `Γ` and arbitrary principals, and verified it on the two
named instances (`sq_satisfies_widened_criterion`, `hard_cutResidual_leaf_frag2`).
Its remaining row was the *closed form* of the third disjunct: over atomic `Γ` the
closure collapses to the two leaf tests (`disciplined_cutfree_iff_leaf_of_atomic`),
but over `Frag1List Γ` the disjunct stayed a quantifier over derivations, and
`GbMDLLeafSeq3` explicitly did not attempt "a well-founded recursion over nested
`sImpL`/`sImpR` roots".

This module supplies that recursion.  The closed form is `CutFree T Γ Δ k`: a
`Nat`-indexed closure with **one constructor per root rule**, where

* the discipline is compiled in: every tail is the *canonical* tail
  `keep T Γ = Γ.filter (· ∈ T)`, so no sub-context is quantified and no formula
  outside the alphabet `T` can ever enter a tail;
* the budget is the node count `ssize`, and an `sImpL` root splits it additively
  (`k₁ + k₂ + 1 ≤ k + 1`), which is exactly the recursion the derivation-level
  criterion performs;
* the box/obligation rules are excluded by the fragment hypothesis `NoBoxObList`,
  under which no premise of `sFour`, `sT`, `sMon`, `sD₁`, `sD₂` can fire — this is
  the form in which `Frag1List` is consumed (and it also covers `twoΔ`, whose
  members are implications between fragments).

## What is proved

### §0. The tail alphabet and the fragment

`NoBoxOb`/`NoBoxObList` is the "atoms, `⊥`, implications" fragment: no boxes, no
obligations, arbitrary nesting of implications.  It contains `Frag1F`/`Frag1List`
(`noBoxObList_of_frag1List`) and `twoΔ` whenever both principals do
(`noBoxObList_twoΔ`).  `keep T Γ` is the canonical disciplined tail, and
`principals`/`atomsOf` are the finite enumerations that turn the principal
quantifiers into list searches.

### §1. The closed form and its equivalence with disciplined cut-free derivations

`CutFree T Γ Δ k` is the recursive closure.  Its two directions are proved in
full:

* `cutFree_sound` — a `CutFree` witness is a real derivation: `cutCount = 0`,
  every formula outside `T` occurs in no explicit tail, and `ssize ≤ k`;
* `cutFree_complete` — *every* disciplined cut-free derivation of an
  `NoBoxObList` sequent is a `CutFree` witness at its own node count.  This is the
  direction `GbMDLLeafSeq3` left open: the `sImpL` root splits an implication of
  `Γ`, and the two premises are closed forms over the *canonical* tails, with the
  premise witnesses transported by `cutFree_mono` (context weakening, so the
  canonical tail can absorb the derivation's own smaller tail).

Hence `cutFree_iff_deriv_le` (at a fixed budget) and `cutFree_iff_exists_deriv`
(at any budget): over the fragment the closed form is exactly the derivation-level
closure — with no derivation quantifier left.  `cutFree_succ_iff` is the
first-order unfolding of the recursion and `cutFree_succ_iff_bounded` its
enumeration-and-bounds form.

### §1.1 The one-implication specializations, and the atomic collapse

`cutFree_twoΔ_iff` / `cutFree_twoΔ_iff_exists` specialize the characterization to
the criterion's sequent `Γ ⊢ [p → y, z → p]` over `Frag1List Γ`.  In the other
direction, `exists_cutFree_iff_initial_of_atomic`: over atomic contexts no
implication is available to either root, so the recursion collapses to identity
completeness — the closed-form reading of
`GbMDLLeafSeq3.disciplined_cutfree_iff_leaf_of_atomic`.

### §2. The criterion, restated

`settled_iff_tail_or_leaf_or_cutFree`:

`Settled (leafCut …) ↔ tail-principal ∨ LeafLeftOK ∨ LeafRightOK2 ∨
  (∃ k, k ≤ 9 ∧ CutFree (Δu ++ Δv) Γ (twoΔ n y z) k)`

over `Frag1List Γ` and both principals in the one-implication fragment (the
fragment is used only to feed `NoBoxObList`).  The bound is exact: over a cut-free
derivation the measure is the node count (`weight = ssize`), and the cut node
weighs ten (`leafCut_weight`), so the closure disjunct ranges over `k ≤ 9`.  The
two directions are `settled_of_cutFree` and `cutFree_of_settled`; the residual
side is `leafCut_cutResidual_of_no_principal_cutFree`.

### §3. The two named instances

* `sq_cutFree` — the `[p → p]` counterexample satisfies the closed form at
  `k = 5`, through the `sImpL` root at the self-implication (`sqW`); combined with
  `sq_closed_form_tests_fail` this is `sq_criterion_only_cutFree`, which records
  that the new disjunct is the *only* one that fires;
* `hard_not_cutFree` — the canonical residual fails it: a `CutFree` witness at
  `k ≤ 9` would be a disciplined cut-free derivation below the node's weight,
  contradicting `hard_imp_closure_fails`.  `hard_cutResidual_leaf_cutFree` bundles
  this with the residual shape.

### §4. Decidability

The closure is a bounded search: `cutFree_succ_iff_bounded` replaces every
principal quantifier by a `principals`/`atomsOf` list search and every budget
quantifier by a bound `≤ k`, and then `cutFree_decidable` runs the recursion on the
budget (`cutFreeDecidableAux`, `cutFreeSuccDecidable`, both computable).  Composing
with the decidable tail/leaf tests (`tailConditionDecidable`,
`leafLeftOKDecidable`, `leafRightOK2Decidable`) gives `settled_decidable_frag1`:
the split is decidable over **one-implication left contexts**, not merely over
atomic `Γ`.

### §5. The assembly

`stripe_seven_leaf_frag3` records the eight statements above as one theorem.

## What remains, exactly

1. **The closed form is not a complexity-bounded decision procedure.**
   `cutFree_decidable` is the exact recursion (list searches over
   `principals`/`atomsOf` and budget searches up to `k`), with no complexity bound
   claimed; the atomic collapse (`exists_cutFree_iff_initial_of_atomic`) shows it
   reduces to identity completeness when no implication is available, but the
   general cost is that of the recursion itself.
2. **The fragment hypothesis is `NoBoxObList`, not `Frag1List`.**  Every theorem
   is stated for the larger "no box, no obligation" fragment, which is what the
   rule analysis needs; `Frag1List` is one instance.  The box and obligation rules
   (`sFour`, `sT`, `sMon`, `sD₁`, `sD₂`) are *not* covered by the closed form, and
   the criterion's principal fragment supplies no box or obligation, so nothing is
   lost there.
3. **The right context is not constrained, only its principal shape is two.**  The
   recursion is stated for arbitrary right contexts `Δ`; the criterion instantiates
   it at `twoΔ n y z`.  A closed form for the *whole* two-sided fragment (boxes
   included) would need the `T`/`4`/`D`/`Mon` roots as further constructors, which
   the `sImpL`/`sImpR` recursion of this module deliberately omits.

**Frontier sentence.**  The derivation-level closure of `GbMDLLeafSeq3` is
`Nat`-indexed in closed form: over any no-box/no-obligation sequent, `CutFree T Γ Δ k`
holds exactly when a cut-free derivation of `Γ ⊢ Δ` exists whose explicit tails all
lie in the alphabet `T` and whose node count is at most `k` (`cutFree_iff_deriv_le`),
so the criterion over `Frag1List Γ` becomes `Settled ↔ tail ∨ LeafLeftOK ∨
LeafRightOK2 ∨ (∃ k ≤ 9, CutFree (Δu ++ Δv) Γ (twoΔ n y z) k)`
(`settled_iff_tail_or_leaf_or_cutFree`), the `sq` instance satisfies the new
disjunct while failing the other three, the canonical residual fails it, and the
whole split is decidable (`settled_decidable_frag1`).

Layer: **L3**.
-/

namespace Scripture.Vedic.GbMDLLeafSeq4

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
open Scripture.Vedic.GbMDLLeafSeq3

/-! ## 0. The no-box/no-obligation fragment

The rule analysis behind `Closed` needs exactly one fact about the fragment: the
box and obligation rules cannot fire.  `NoBoxOb` is the smallest fragment with
that property (atoms, `⊥`, arbitrary implications), and it contains every
`Frag1F` and, memberwise, `twoΔ`. -/

/-- The fragment "no boxes, no obligations": atoms, `⊥`, and implications.  It is
closed under taking the components of an implication. -/
def NoBoxOb : Formula → Prop
  | Formula.atom _ => True
  | Formula.bot => True
  | Formula.imp a b => NoBoxOb a ∧ NoBoxOb b
  | Formula.box _ => False
  | Formula.ob _ _ => False

@[simp] theorem noBoxOb_atom (n : Nat) : NoBoxOb (Formula.atom n) = True := rfl

@[simp] theorem noBoxOb_bot : NoBoxOb Formula.bot = True := rfl

@[simp] theorem noBoxOb_imp (a b : Formula) : NoBoxOb (Formula.imp a b) = (NoBoxOb a ∧ NoBoxOb b) :=
  rfl

@[simp] theorem noBoxOb_box (a : Formula) : NoBoxOb (Formula.box a) = False := rfl

@[simp] theorem noBoxOb_ob (a b : Formula) : NoBoxOb (Formula.ob a b) = False := rfl

/-- A context all of whose members lie in the no-box/no-obligation fragment. -/
def NoBoxObList (Γ : List Formula) : Prop := ∀ c ∈ Γ, NoBoxOb c

theorem noBoxObList_nil : NoBoxObList [] := by
  intro c hc
  simp at hc

theorem noBoxObList_cons_iff {a : Formula} {Γ : List Formula} :
    NoBoxObList (a :: Γ) ↔ NoBoxOb a ∧ NoBoxObList Γ := by
  constructor
  · intro h
    exact ⟨h a List.mem_cons_self, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
  · rintro ⟨ha, h⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact h c hc

theorem noBoxObList_cons_of {a : Formula} {Γ : List Formula} (ha : NoBoxOb a)
    (h : NoBoxObList Γ) : NoBoxObList (a :: Γ) :=
  noBoxObList_cons_iff.mpr ⟨ha, h⟩

theorem noBoxObList_sub {Γ Γ' : List Formula} (h : NoBoxObList Γ')
    (hsub : ∀ c ∈ Γ, c ∈ Γ') : NoBoxObList Γ :=
  fun c hc => h c (hsub c hc)

theorem noBoxObList_atom_cons {n : Nat} {Γ : List Formula} (h : NoBoxObList Γ) :
    NoBoxObList (Formula.atom n :: Γ) :=
  noBoxObList_cons_of trivial h

/-- The components of an implication of a `NoBoxObList` context are in the
fragment. -/
theorem noBoxObList_imp_components {Γ : List Formula} {x y : Formula}
    (h : NoBoxObList Γ) (hm : Formula.imp x y ∈ Γ) : NoBoxOb x ∧ NoBoxOb y :=
  h _ hm

/-- Every one-implication formula is a no-box/no-obligation formula. -/
theorem noBoxOb_of_frag1F {φ : Formula} (h : Frag1F φ) : NoBoxOb φ := by
  rcases h with hA | ⟨a, b, rfl⟩
  · rcases atomicF_cases hA with hb | ⟨m, hm⟩
    · rw [hb]
      trivial
    · rw [hm]
      trivial
  · exact ⟨trivial, trivial⟩

/-- Every `Frag1List` is a `NoBoxObList`. -/
theorem noBoxObList_of_frag1List {Γ : List Formula} (h : Frag1List Γ) : NoBoxObList Γ :=
  fun c hc => noBoxOb_of_frag1F (h c hc)

/-- The two-principal context is in the fragment whenever both principals are. -/
theorem noBoxObList_twoΔ {n : Nat} {y z : Formula} (hy : Frag1F y) (hz : Frag1F z) :
    NoBoxObList (twoΔ n y z) := by
  intro c hc
  rcases mem_twoΔ_cases hc with rfl | rfl
  · exact ⟨trivial, noBoxOb_of_frag1F hy⟩
  · exact ⟨noBoxOb_of_frag1F hz, trivial⟩

/-- The canonical disciplined tail: the members of `Γ` that lie in the alphabet
`T`.  Every tail of a `Closed` witness is this list, so no sub-context is ever
quantified. -/
def keep (T : List Formula) (Γ : List Formula) : List Formula :=
  Γ.filter fun c => decide (c ∈ T)

theorem mem_keep {T Γ : List Formula} {c : Formula} : c ∈ keep T Γ ↔ c ∈ Γ ∧ c ∈ T := by
  rw [keep, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by simpa using h2⟩

theorem keep_sub {T Γ : List Formula} {c : Formula} (hc : c ∈ keep T Γ) : c ∈ Γ :=
  (mem_keep.mp hc).1

theorem keep_mem {T Γ : List Formula} {c : Formula} (hc : c ∈ keep T Γ) : c ∈ T :=
  (mem_keep.mp hc).2

theorem keep_mono {T : List Formula} {Γ Γ' : List Formula} (h : ∀ c ∈ Γ, c ∈ Γ') :
    ∀ c ∈ keep T Γ, c ∈ keep T Γ' :=
  fun c hc => mem_keep.mpr ⟨h c (keep_sub hc), keep_mem hc⟩

/-- The finite enumeration of the implications of a context, as pairs. -/
def principals (Γ : List Formula) : List (Formula × Formula) :=
  Γ.filterMap fun c =>
    match c with
    | Formula.imp x y => some (x, y)
    | _ => none

theorem mem_principals {Γ : List Formula} {q : Formula × Formula} :
    q ∈ principals Γ ↔ Formula.imp q.1 q.2 ∈ Γ := by
  obtain ⟨x, y⟩ := q
  rw [principals, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hf⟩
    cases a with
    | atom n => simp at hf
    | bot => simp at hf
    | imp u v =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hf
        rw [← hf.1, ← hf.2]
        exact ha
    | box b => simp at hf
    | ob u v => simp at hf
  · intro h
    exact ⟨Formula.imp x y, h, rfl⟩

/-- The finite enumeration of the atoms of a context. -/
def atomsOf (Γ : List Formula) : List Nat :=
  Γ.filterMap fun c =>
    match c with
    | Formula.atom p => some p
    | _ => none

theorem mem_atomsOf {Γ : List Formula} {p : Nat} : p ∈ atomsOf Γ ↔ Formula.atom p ∈ Γ := by
  rw [atomsOf, List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, hf⟩
    cases a with
    | atom n =>
        simp only [Option.some.injEq] at hf
        rw [← hf]
        exact ha
    | bot => simp at hf
    | imp x y => simp at hf
    | box b => simp at hf
    | ob x y => simp at hf
  · intro h
    exact ⟨Formula.atom p, h, rfl⟩

/-! ## 1. The closed form: the `sImpL`/`sImpR` recursion

`CutFree T Γ Δ k` is the recursion the derivation-level criterion performs, with
the discipline compiled into the contexts: every tail is the canonical
`keep T Γ` (resp. `keep T Δ`), so a `CutFree` witness names no sub-context at all.
The budget `k` counts nodes, and the `sImpL` root splits it additively — that is
the well-foundedness: both premises have strictly smaller budgets. -/

/-- **The closed form of the `sImpL` closure.**  A `Nat`-indexed closure with one
constructor per root rule of the cut-free fragment: `⊥`-left, the initial
sequent, an `sImpL` root splitting an implication of `Γ` into the canonical
disciplined tails, and an `sImpR` root splitting an implication of `Δ`.  The index
bounds the node count. -/
inductive CutFree (T : List Formula) : List Formula → List Formula → Nat → Prop where
  /-- `⊥`-left. -/
  | bot {Γ Δ : List Formula} {k : Nat} (hb : Formula.bot ∈ Γ) : CutFree T Γ Δ (k + 1)
  /-- The initial sequent. -/
  | ax {Γ Δ : List Formula} {k : Nat} {p : Nat} (hp : Formula.atom p ∈ Γ)
      (hq : Formula.atom p ∈ Δ) : CutFree T Γ Δ (k + 1)
  /-- An `sImpL` root at an implication of `Γ`: the two premises are closed forms
  at the canonical disciplined tails, and the budgets add. -/
  | impL {Γ Δ : List Formula} {k : Nat} {x y : Formula} {k1 k2 : Nat}
      (hm : Formula.imp x y ∈ Γ)
      (h1 : CutFree T (keep T Γ) (x :: Δ) k1)
      (h2 : CutFree T (y :: keep T Γ) Δ k2)
      (hk : k1 + k2 + 1 ≤ k + 1) : CutFree T Γ Δ (k + 1)
  /-- An `sImpR` root at an implication of `Δ`. -/
  | impR {Γ Δ : List Formula} {k : Nat} {x y : Formula} {k0 : Nat}
      (hm : Formula.imp x y ∈ Δ)
      (h0 : CutFree T (x :: Γ) (y :: keep T Δ) k0)
      (hk : k0 + 1 ≤ k + 1) : CutFree T Γ Δ (k + 1)

/-- Nothing has budget zero: every constructor has index at least one. -/
theorem cutFree_zero (T Γ Δ : List Formula) : ¬ CutFree T Γ Δ 0 := by
  intro h
  cases h

/-- **The recursion step, unfolded.**  This is the first-order reading of the
closed form at a successor budget: `⊥`-left, the initial sequent, an `sImpL` root
(with the budget split) or an `sImpR` root. -/
theorem cutFree_succ_iff {T Γ Δ : List Formula} {k : Nat} :
    CutFree T Γ Δ (k + 1) ↔
      (Formula.bot ∈ Γ ∨
        (∃ p : Nat, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ) ∨
        (∃ (x y : Formula) (k1 k2 : Nat), Formula.imp x y ∈ Γ ∧
          CutFree T (keep T Γ) (x :: Δ) k1 ∧ CutFree T (y :: keep T Γ) Δ k2 ∧
            k1 + k2 + 1 ≤ k + 1) ∨
        (∃ (x y : Formula) (k0 : Nat), Formula.imp x y ∈ Δ ∧
          CutFree T (x :: Γ) (y :: keep T Δ) k0 ∧ k0 + 1 ≤ k + 1)) := by
  constructor
  · intro h
    cases h with
    | bot hb => exact Or.inl hb
    | ax hp hq => exact Or.inr (Or.inl ⟨_, hp, hq⟩)
    | impL hm h1 h2 hk => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, hm, h1, h2, hk⟩))
    | impR hm h0 hk => exact Or.inr (Or.inr (Or.inr ⟨_, _, _, hm, h0, hk⟩))
  · rintro (hb | ⟨p, hp, hq⟩ | ⟨x, y, k1, k2, hm, h1, h2, hk⟩ | ⟨x, y, k0, hm, h0, hk⟩)
    · exact .bot hb
    · exact .ax hp hq
    · exact .impL hm h1 h2 hk
    · exact .impR hm h0 hk

/-- **Soundness of the closed form.**  A `CutFree` witness is a real derivation:
cut-free, disciplined with respect to `T` (no formula outside `T` occurs in any
explicit tail), and of node count at most the budget. -/
theorem cutFree_sound {T Γ Δ : List Formula} {k : Nat} (h : CutFree T Γ Δ k) :
    ∃ s : SDer true Γ Δ, cutCount s = 0 ∧
      (∀ a : Formula, a ∉ T → NoCopy a s) ∧ ssize s ≤ k := by
  induction h with
  | bot hb =>
      exact ⟨.botL hb, rfl, fun a _ => noCopy_botL.mpr trivial, by simp⟩
  | ax hp hq =>
      exact ⟨.ax hp hq, rfl, fun a _ => noCopy_ax.mpr trivial, by simp⟩
  | impL hm h1 h2 hk ih1 ih2 =>
      obtain ⟨s1, hc1, hd1, hs1⟩ := ih1
      obtain ⟨s2, hc2, hd2, hs2⟩ := ih2
      refine ⟨.sImpL hm (fun c hc => keep_sub hc) s1 s2, ?_, ?_, ?_⟩
      · simp [hc1, hc2]
      · intro a ha
        rw [noCopy_sImpL_iff]
        exact ⟨fun hc => ha (keep_mem hc), hd1 a ha, hd2 a ha⟩
      · rw [ssize_sImpL]
        omega
  | impR hm h0 hk ih0 =>
      obtain ⟨s0, hc0, hd0, hs0⟩ := ih0
      refine ⟨.sImpR hm (fun c hc => keep_sub hc) s0, ?_, ?_, ?_⟩
      · simp [hc0]
      · intro a ha
        rw [noCopy_sImpR_iff]
        exact ⟨fun hc => ha (keep_mem hc), hd0 a ha⟩
      · rw [ssize_sImpR]
        omega

/-- **The closed form depends only on membership**: it is monotone in both
contexts.  The canonical tails are recomputed, and `keep` is monotone. -/
theorem cutFree_mono {T Γ Δ Γ' Δ' : List Formula} {k : Nat} (h : CutFree T Γ Δ k)
    (hΓ : ∀ c ∈ Γ, c ∈ Γ') (hΔ : ∀ c ∈ Δ, c ∈ Δ') : CutFree T Γ' Δ' k := by
  induction h generalizing Γ' Δ' with
  | bot hb => exact .bot (hΓ _ hb)
  | ax hp hq => exact .ax (hΓ _ hp) (hΔ _ hq)
  | impL hm h1 h2 hk ih1 ih2 =>
      refine .impL (x := _) (y := _) (k1 := _) (k2 := _) (hΓ _ hm) ?_ ?_ hk
      · refine ih1 (fun c hc => keep_mono hΓ c hc) (fun c hc => ?_)
        rcases List.mem_cons.mp hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΔ _ hc)
      · refine ih2 (fun c hc => ?_) hΔ
        rcases List.mem_cons.mp hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keep_mono hΓ c hc)
  | impR hm h0 hk ih0 =>
      refine .impR (x := _) (y := _) (k0 := _) (hΔ _ hm) ?_ hk
      refine ih0 (fun c hc => ?_) (fun c hc => ?_)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΓ _ hc)
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keep_mono hΔ c hc)

/-- **Completeness of the closed form.**  Every disciplined cut-free derivation of
a no-box/no-obligation sequent is a `CutFree` witness at its own node count.  The
`sImpL` root splits an implication of `Γ`; the premises' derivations are
transported to the canonical tails by `cutFree_mono`, the membership in `T` being
exactly what the discipline supplies. -/
theorem cutFree_complete {T : List Formula} :
    ∀ {Γ Δ : List Formula} (s : SDer true Γ Δ), cutCount s = 0 →
      (∀ a : Formula, a ∉ T → NoCopy a s) → NoBoxObList Γ → NoBoxObList Δ →
        ∀ k : Nat, ssize s ≤ k → CutFree T Γ Δ k := by
  intro Γ Δ s
  induction s with
  | ax hp hq =>
      intro _ _ _ _ k hk
      cases k with
      | zero => simp at hk
      | succ k => exact .ax hp hq
  | botL hb =>
      intro _ _ _ _ k hk
      cases k with
      | zero => simp at hk
      | succ k => exact .bot hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ Γ₁ x y
      intro hcut hdisc hΓ hΔ k hk
      have hc1 : cutCount s1 = 0 := by rw [cutCount_sImpL] at hcut; omega
      have hc2 : cutCount s2 = 0 := by rw [cutCount_sImpL] at hcut; omega
      have hd1 : ∀ a : Formula, a ∉ T → NoCopy a s1 := fun a ha =>
        (noCopy_sImpL_iff.mp (hdisc a ha)).2.1
      have hd2 : ∀ a : Formula, a ∉ T → NoCopy a s2 := fun a ha =>
        (noCopy_sImpL_iff.mp (hdisc a ha)).2.2
      have hΓ₁ : NoBoxObList Γ₁ := noBoxObList_sub hΓ hsub
      have hcomp := noBoxObList_imp_components hΓ hm
      have ih1' := ih1 hc1 hd1 hΓ₁ (noBoxObList_cons_of hcomp.1 hΔ) (ssize s1)
        (Nat.le_refl _)
      have ih2' := ih2 hc2 hd2 (noBoxObList_cons_of hcomp.2 hΓ₁) hΔ (ssize s2)
        (Nat.le_refl _)
      cases k with
      | zero => simp [ssize] at hk
      | succ k' =>
          have htail : ∀ c ∈ Γ₁, c ∈ T := by
            intro c hc
            exact Classical.byContradiction fun hcT =>
              ((noCopy_sImpL_iff.mp (hdisc c hcT)).1) hc
          have hm1 : ∀ c ∈ Γ₁, c ∈ keep T Γ₀ := fun c hc =>
            mem_keep.mpr ⟨hsub c hc, htail c hc⟩
          have hm2 : ∀ c ∈ y :: Γ₁, c ∈ y :: keep T Γ₀ := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hm1 c hc)
          refine .impL (x := x) (y := y) (k1 := ssize s1) (k2 := ssize s2) hm
            (cutFree_mono ih1' hm1 (fun c hc => hc))
            (cutFree_mono ih2' hm2 (fun c hc => hc)) ?_
          rw [ssize_sImpL] at hk
          omega
  | sImpR hm hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Δ₁ x y
      intro hcut hdisc hΓ hΔ k hk
      have hc0 : cutCount s0 = 0 := by rw [cutCount_sImpR] at hcut; exact hcut
      have hd0 : ∀ a : Formula, a ∉ T → NoCopy a s0 := fun a ha =>
        (noCopy_sImpR_iff.mp (hdisc a ha)).2
      have hcomp := noBoxObList_imp_components hΔ hm
      have ih0' := ih0 hc0 hd0 (noBoxObList_cons_of hcomp.1 hΓ)
        (noBoxObList_cons_of hcomp.2 (noBoxObList_sub hΔ hsub)) (ssize s0) (Nat.le_refl _)
      cases k with
      | zero => simp [ssize] at hk
      | succ k' =>
          have htail : ∀ c ∈ Δ₁, c ∈ T := by
            intro c hc
            exact Classical.byContradiction fun hcT =>
              ((noCopy_sImpR_iff.mp (hdisc c hcT)).1) hc
          have hm2 : ∀ c ∈ y :: Δ₁, c ∈ y :: keep T Δ₀ := by
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (mem_keep.mpr ⟨hsub c hc, htail c hc⟩)
          refine .impR (x := x) (y := y) (k0 := ssize s0) hm
            (cutFree_mono ih0' (fun c hc => hc) hm2) ?_
          rw [ssize_sImpR] at hk
          omega
  | sFour hm hsub s0 ih0 =>
      intro _ _ _ hΔ _ _
      cases hΔ _ hm
  | sT hm hsub s0 ih0 =>
      intro _ _ hΓ _ _ _
      cases hΓ _ hm
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro _ _ hΓ _ _ _
      cases hΓ _ h1
  | sD1 h1 hsub s0 ih0 =>
      intro _ _ hΓ _ _ _
      cases hΓ _ h1
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro _ _ hΓ _ _ _
      cases hΓ _ h1
  | sCut hc u v ihu ihv =>
      intro hcut _ _ _ k hk
      rw [cutCount_sCut] at hcut
      omega

/-- **The closed form is the derivation-level closure.**  Over a no-box/no-obligation
sequent, `CutFree` holds at some budget exactly when a disciplined cut-free
derivation exists: the derivation quantifier of `GbMDLLeafSeq3`'s third disjunct is
gone. -/
theorem cutFree_iff_exists_deriv {T Γ Δ : List Formula} (hΓ : NoBoxObList Γ)
    (hΔ : NoBoxObList Δ) :
    (∃ k : Nat, CutFree T Γ Δ k) ↔
      ∃ s : SDer true Γ Δ, cutCount s = 0 ∧ (∀ a : Formula, a ∉ T → NoCopy a s) := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨s, hcut, hdis, -⟩ := cutFree_sound hk
    exact ⟨s, hcut, hdis⟩
  · rintro ⟨s, hcut, hdis⟩
    exact ⟨ssize s, cutFree_complete s hcut hdis hΓ hΔ (ssize s) (Nat.le_refl _)⟩

/-- **The closed form at a fixed budget is the existence of a disciplined cut-free
derivation of node count at most that budget.**  Both directions together; this is
the form the criterion consumes. -/
theorem cutFree_iff_deriv_le {T Γ Δ : List Formula} {k : Nat} (hΓ : NoBoxObList Γ)
    (hΔ : NoBoxObList Δ) :
    CutFree T Γ Δ k ↔
      ∃ s : SDer true Γ Δ, cutCount s = 0 ∧ (∀ a : Formula, a ∉ T → NoCopy a s) ∧
        ssize s ≤ k := by
  constructor
  · exact cutFree_sound
  · rintro ⟨s, hcut, hdis, hk⟩
    exact cutFree_complete s hcut hdis hΓ hΔ k hk

/-! ### 1.1 The closed form over one-implication left contexts, verbatim

The characterization above is fragment-uniform; specializing it to the criterion's
sequent is the literal statement of the row: for `Frag1List Γ` and both principals
in `Frag1F`, the closed form is the disciplined cut-free derivability of
`Γ ⊢ [p → y, z → p]`, with the alphabet `T` free. -/

/-- **The closed form over one-implication left contexts.** -/
theorem cutFree_twoΔ_iff {Γ : List Formula} {n : Nat} {y z : Formula}
    (hΓ : Frag1List Γ) (hy : Frag1F y) (hz : Frag1F z) (T : List Formula) (k : Nat) :
    CutFree T Γ (twoΔ n y z) k ↔
      ∃ s : SDer true Γ (twoΔ n y z), cutCount s = 0 ∧
        (∀ a : Formula, a ∉ T → NoCopy a s) ∧ ssize s ≤ k :=
  cutFree_iff_deriv_le (noBoxObList_of_frag1List hΓ) (noBoxObList_twoΔ hy hz)

/-- **The closed form is the `sImpL` closure over one-implication left contexts.**
This is `GbMDLLeafSeq3`'s third disjunct with no derivation quantifier: the
derivation exists exactly when the recursion closes at some budget. -/
theorem cutFree_twoΔ_iff_exists {Γ : List Formula} {n : Nat} {y z : Formula}
    (hΓ : Frag1List Γ) (hy : Frag1F y) (hz : Frag1F z) (T : List Formula) :
    (∃ k : Nat, CutFree T Γ (twoΔ n y z) k) ↔
      ∃ s : SDer true Γ (twoΔ n y z), cutCount s = 0 ∧
        (∀ a : Formula, a ∉ T → NoCopy a s) :=
  cutFree_iff_exists_deriv (noBoxObList_of_frag1List hΓ) (noBoxObList_twoΔ hy hz)

/-- **Over atomic contexts the closed form collapses to identity completeness.**
Neither root rule can fire — `Γ` and `Δ` supply no implication — so only the
initial sequent and `⊥`-left survive.  This is the closed-form counterpart of
`GbMDLLeafSeq.exists_cutfree_atomic_iff`, and it shows the recursion degenerates
exactly as `GbMDLLeafSeq3.disciplined_cutfree_iff_leaf_of_atomic` requires. -/
theorem exists_cutFree_iff_initial_of_atomic {T : List Formula} :
    ∀ {Γ Δ : List Formula} (_hΓ : AtomicList Γ) (_hΔ : AtomicList Δ),
      ((∃ k : Nat, CutFree T Γ Δ k) ↔
        (Formula.bot ∈ Γ ∨ ∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ)) := by
  intro Γ Δ hΓ hΔ
  constructor
  · rintro ⟨k, hk⟩
    induction hk with
    | bot hb => exact Or.inl hb
    | ax hp hq => exact Or.inr ⟨_, hp, hq⟩
    | impL hm _ _ _ _ _ => exact absurd (hΓ _ hm) (by simp [AtomicF])
    | impR hm _ _ _ => exact absurd (hΔ _ hm) (by simp [AtomicF])
  · rintro (hb | ⟨p, hp, hq⟩)
    · exact ⟨1, .bot hb⟩
    · exact ⟨1, .ax hp hq⟩

/-- **The closed form coincides with the atomic identity-completeness criterion.** -/
theorem exists_cutFree_iff_exists_cutfree_atomic {T Γ Δ : List Formula}
    (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    (∃ k : Nat, CutFree T Γ Δ k) ↔ ∃ s : SDer true Γ Δ, cutCount s = 0 :=
  (exists_cutFree_iff_initial_of_atomic hΓ hΔ).trans
    (or_comm.trans (exists_cutfree_atomic_iff hΓ hΔ).symm)

/-! ## 2. The criterion, restated with the closed form

The derivation-level closure of `GbMDLLeafSeq3` is replaced by the closed form.
The bound `k ≤ 9` is exact: a cut-free derivation's measure is its node count
(`weight = ssize`), and the cut node weighs ten. -/

/-- **The closure disjunct suffices.**  A `CutFree` witness at budget at most nine
is a disciplined cut-free derivation of weight below the node's ten, hence settles
the node. -/
theorem settled_of_cutFree {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    {k : Nat} (hk : k ≤ 9)
    (hcf : CutFree (Δu ++ Δv) Γ (twoΔ n y z) k) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  obtain ⟨s, hcut, hdis, hs⟩ := cutFree_sound hcf
  have hw : weight s < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    rw [leafCut_weight]
    have hws : weight s = ssize s := by simp [weight, hcut]
    omega
  refine settled_of_cutfree_avoids s hw ?_ hcut
  intro a ha
  rw [leafCut_noCopy_iff] at ha
  exact hdis a (by
    simp only [List.mem_append]
    intro h
    exact h.elim ha.1 ha.2)

/-- **A settled node has a `CutFree` witness.**  The disciplined cut-free
derivation of `settled_iff_disciplined_cutfree` is below the node's weight ten,
hence has at most nine nodes, and `cutFree_complete` converts it. -/
theorem cutFree_of_settled {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : Frag1List Γ) (hy : Frag1F y) (hz : Frag1F z)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hs : Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) :
    ∃ k : Nat, k ≤ 9 ∧ CutFree (Δu ++ Δv) Γ (twoΔ n y z) k := by
  obtain ⟨w, hcut, hdis, hlt⟩ :=
    (settled_iff_disciplined_cutfree Γ n y z Δu Δv hsub hp hq hsub' hp' hq').mp hs
  have hss : ssize w ≤ 9 := by
    rw [leafCut_weight] at hlt
    have hws : weight w = ssize w := by simp [weight, hcut]
    omega
  refine ⟨ssize w, hss, ?_⟩
  refine cutFree_complete w hcut ?_ (noBoxObList_of_frag1List hΓ)
    (noBoxObList_twoΔ hy hz) (ssize w) (Nat.le_refl _)
  intro a ha
  have h1 : a ∉ Δu := by
    intro h
    exact ha (by simp only [List.mem_append]; exact Or.inl h)
  have h2 : a ∉ Δv := by
    intro h
    exact ha (by simp only [List.mem_append]; exact Or.inr h)
  exact hdis a h1 h2

/-- **The criterion over one-implication left contexts.**  For `Frag1List Γ` and
both principals in the one-implication fragment, the cut node is settled **iff**
some explicit tail contains a principal, or the left leaf closes (`LeafLeftOK`), or
the right leaf closes (`LeafRightOK2`), or the closed form holds at a budget of at
most nine.  The third disjunct of `settled_iff_disciplined_cutfree` is now a
recursion over the nested `sImpL`/`sImpR` roots, with no derivation quantifier. -/
theorem settled_iff_tail_or_leaf_or_cutFree {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : Frag1List Γ) (hyn : y ≠ Formula.atom n)
    (hy : Frag1F y) (hz : Frag1F z)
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
          ∃ k : Nat, k ≤ 9 ∧ CutFree (Δu ++ Δv) Γ (twoΔ n y z) k) := by
  constructor
  · intro hs
    exact Or.inr (Or.inr (Or.inr (cutFree_of_settled hΓ hy hz hsub hp hq hsub' hp' hq' hs)))
  · rintro (hP | hLL | hLR | ⟨k, hk, hcf⟩)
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
    · exact settled_of_cutFree hsub hp hq hsub' hp' hq' hk hcf

/-- The residual side, restated with the closed form: no principal in an explicit
tail, neither leaf test, and no `CutFree` witness gives a `CutResidual`. -/
theorem leafCut_cutResidual_of_no_principal_cutFree {Γ : List Formula} {n : Nat}
    {y z : Formula} {Δu Δv : List Formula}
    (hΓ : Frag1List Γ) (hyn : y ≠ Formula.atom n)
    (hy : Frag1F y) (hz : Frag1F z)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hnoP : ¬ ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
      (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n)))
    (hnoleaf : ¬ (LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv))
    (hnoclosed : ¬ ∃ k : Nat, k ≤ 9 ∧ CutFree (Δu ++ Δv) Γ (twoΔ n y z) k) :
    CutResidual rfl (leftPrem Γ n y z Δu hsub hp hq)
      (rightPrem Γ n y z Δv hsub' hp' hq') := by
  have hns : ¬ Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    intro hs
    rcases (settled_iff_tail_or_leaf_or_cutFree hΓ hyn hy hz hsub hp hq hsub' hp' hq').mp hs
      with h | h | h | h
    · exact hnoP h
    · exact hnoleaf (Or.inl h)
    · exact hnoleaf (Or.inr h)
    · exact hnoclosed h
  rcases settled_or_residual rfl (leftPrem Γ n y z Δu hsub hp hq)
    (rightPrem Γ n y z Δv hsub' hp' hq') with h | h
  · exact absurd h hns
  · exact h

/-! ## 3. The two named instances

`sq` satisfies the closed form through its `sImpL` root at the self-implication
(the canonical witness `sqW`), and the canonical residual fails it. -/

/-- **The `[p → p]` counterexample satisfies the closed form**, at budget five
(the node count of `sqW`). -/
theorem sq_cutFree :
    ∃ k : Nat, k ≤ 9 ∧ CutFree [Formula.atom 0] sqΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) k := by
  have hdis : ∀ a : Formula, a ∉ [Formula.atom 0] → NoCopy a sqW := by
    intro a ha
    rw [sqW, noCopy_sImpL_iff]
    refine ⟨by simp, ?_, ?_⟩
    · rw [sqW₁, noCopy_sImpR_iff]
      exact ⟨by simpa using ha, noCopy_ax.mpr trivial⟩
    · rw [sqW₂, noCopy_sImpR_iff]
      exact ⟨by simp, noCopy_ax.mpr trivial⟩
  have hss : ssize sqW = 5 := by
    have hw := sqW_weight
    have hc := sqW_cutCount
    rw [weight] at hw
    omega
  refine ⟨5, by omega, ?_⟩
  refine cutFree_complete sqW sqW_cutCount ?_ ?_ ?_ 5 (by omega)
  · intro a ha
    exact hdis a ha
  · intro c hc
    rw [sqΓ, List.mem_singleton] at hc
    subst hc
    exact ⟨trivial, trivial⟩
  · exact noBoxObList_twoΔ (frag1F_atom 1) (frag1F_atom 2)

/-- **The counterexample is settled through the closed form only.**  `sqΓ` is in
the one-implication fragment, the node is settled, all three leaf/tail tests fail,
and the closed form holds — this is `sq_satisfies_widened_criterion` read against
the restated criterion, with the fourth disjunct the only one that fires. -/
theorem sq_criterion_only_cutFree :
    Frag1List sqΓ ∧
      Settled (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
        sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) ∧
      (¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
        (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
          c = Formula.imp (Formula.atom 2) (Formula.atom 0))) ∧
      ¬ LeafLeftOK sqΓ 0 (Formula.atom 1) ∧
      ¬ LeafRightOK2 sqΓ 0 (Formula.atom 2) [Formula.atom 0] ([] : List Formula) ∧
      (∃ k : Nat, k ≤ 9 ∧
        CutFree [Formula.atom 0] sqΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) k) := by
  obtain ⟨h1, h2, h3⟩ := sq_closed_form_tests_fail
  exact ⟨sqΓ_frag1, sq_settled, h1, h2, h3, sq_cutFree⟩

/-- **The canonical residual fails the closed form.**  A `CutFree` witness at
budget at most nine would be a disciplined cut-free derivation below the node's
weight, which `hard_imp_closure_fails` rules out. -/
theorem hard_not_cutFree :
    ¬ ∃ k : Nat, k ≤ 9 ∧ CutFree [hardA] hardΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) k := by
  rintro ⟨k, hk, hcf⟩
  obtain ⟨s, hcut, hdis, hs⟩ := cutFree_sound hcf
  have hw : weight s < weight (leafCut hardΓ 0 (Formula.atom 1) (Formula.atom 2) [hardA] []
      hardU_hsub (by simp [hardΓ]) (by simp) hardV_hsub (by simp [hardΓ])
      (by simp)) := by
    rw [leafCut_weight]
    have hws : weight s = ssize s := by simp [weight, hcut]
    omega
  exact hard_imp_closure_fails ⟨s, hcut, fun a ha _ => hdis a (by simpa using ha), hw⟩

/-- **The residual is a residual, restated with the closed form.** -/
theorem hard_cutResidual_leaf_cutFree :
    CutResidual rfl hardU hardV ∧
      (¬ ∃ k : Nat, k ≤ 9 ∧
        CutFree [hardA] hardΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) k) :=
  ⟨hard_cutResidual_leaf, hard_not_cutFree⟩

/-! ## 4. Decidability of the closed form

The recursion is a bounded search: the principal quantifiers become list searches
over `principals`/`atomsOf`, and the budget quantifiers become searches up to the
predecessor budget.  `decidableExistsMem` and `decidableExistsLe` are the two
generic search combinators. -/

/-- A decidable `∃` over a finite list. -/
def decidableExistsMem {α : Type} : (l : List α) → (P : α → Prop) →
    (∀ a, Decidable (P a)) → Decidable (∃ a, a ∈ l ∧ P a)
  | [], _, _ => isFalse (by rintro ⟨a, ha, -⟩; simp at ha)
  | b :: t, P, d =>
      haveI : Decidable (P b) := d b
      haveI : Decidable (∃ a, a ∈ t ∧ P a) := decidableExistsMem t P d
      decidable_of_iff (P b ∨ ∃ a, a ∈ t ∧ P a) (by
        constructor
        · rintro (h | ⟨a, ha, hp⟩)
          · exact ⟨b, List.mem_cons_self, h⟩
          · exact ⟨a, List.mem_cons_of_mem _ ha, hp⟩
        · rintro ⟨a, ha, hp⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact Or.inl hp
          · exact Or.inr ⟨a, ha', hp⟩)

/-- A decidable bounded `∃` over `Nat`, with decidability required only inside the
bound. -/
def decidableExistsLe (P : Nat → Prop) : (n : Nat) → (∀ j, j ≤ n → Decidable (P j)) →
    Decidable (∃ j, j ≤ n ∧ P j)
  | 0, d =>
      haveI := d 0 (Nat.le_refl 0)
      decidable_of_iff (P 0) (by
        constructor
        · intro h
          exact ⟨0, Nat.le_refl 0, h⟩
        · rintro ⟨j, hj, hp⟩
          have h0 : j = 0 := by omega
          subst h0
          exact hp)
  | n + 1, d =>
      haveI hrec : Decidable (∃ j, j ≤ n ∧ P j) :=
        decidableExistsLe P n (fun j hj => d j (by omega))
      haveI hnew : Decidable (P (n + 1)) := d (n + 1) (Nat.le_refl _)
      decidable_of_iff ((∃ j, j ≤ n ∧ P j) ∨ P (n + 1)) (by
        constructor
        · rintro (⟨j, hj, hp⟩ | hp)
          · exact ⟨j, by omega, hp⟩
          · exact ⟨n + 1, Nat.le_refl _, hp⟩
        · rintro ⟨j, hj, hp⟩
          by_cases hjn : j ≤ n
          · exact Or.inl ⟨j, hjn, hp⟩
          · have hje : j = n + 1 := by omega
            subst hje
            exact Or.inr hp)

/-- **The recursion step in enumerated form.**  The two principal quantifiers are
list searches, and the budget split is bounded by the predecessor budget — the form
the decision procedure consumes. -/
theorem cutFree_succ_iff_bounded {T Γ Δ : List Formula} {k : Nat} :
    CutFree T Γ Δ (k + 1) ↔
      (Formula.bot ∈ Γ ∨
        (∃ p, p ∈ atomsOf Γ ∧ Formula.atom p ∈ Δ) ∨
        (∃ q ∈ principals Γ, ∃ k1 : Nat, k1 ≤ k ∧
          CutFree T (keep T Γ) (q.1 :: Δ) k1 ∧
            ∃ k2 : Nat, k2 ≤ k ∧ CutFree T (q.2 :: keep T Γ) Δ k2 ∧
              k1 + k2 + 1 ≤ k + 1) ∨
        (∃ q ∈ principals Δ, ∃ k0 : Nat, k0 ≤ k ∧
          CutFree T (q.1 :: Γ) (q.2 :: keep T Δ) k0 ∧ k0 + 1 ≤ k + 1)) := by
  rw [cutFree_succ_iff]
  constructor
  · rintro (hb | ⟨p, hp, hq⟩ | ⟨x, y, k1, k2, hm, h1, h2, hk⟩ | ⟨x, y, k0, hm, h0, hk⟩)
    · exact Or.inl hb
    · refine Or.inr (Or.inl ⟨p, mem_atomsOf.mpr hp, hq⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨(x, y), mem_principals.mpr hm, k1, by omega, h1,
        k2, by omega, h2, hk⟩))
    · refine Or.inr (Or.inr (Or.inr ⟨(x, y), mem_principals.mpr hm, k0, by omega, h0, hk⟩))
  · rintro (hb | ⟨p, hp, hq⟩ | ⟨q, hq, k1, hk1, h1, k2, hk2, h2, hk⟩ |
      ⟨q, hq, k0, hk0, h0, hk⟩)
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨p, mem_atomsOf.mp hp, hq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨q.1, q.2, k1, k2, mem_principals.mp hq, h1, h2, hk⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q.1, q.2, k0, mem_principals.mp hq, h0, hk⟩))

/-- **One step of the decision procedure.**  At budget `n+1`, given decidability at
all smaller budgets, the root analysis of `cutFree_succ_iff_bounded` reduces the
question to decidable list searches over `principals`/`atomsOf` and decidable budget
searches over `≤ n`. -/
def cutFreeSuccDecidable (T : List Formula) (n : Nat)
    (ih : ∀ j, j ≤ n → ∀ Γ Δ : List Formula, Decidable (CutFree T Γ Δ j))
    (Γ Δ : List Formula) : Decidable (CutFree T Γ Δ (n + 1)) := by
  haveI hbot : Decidable (Formula.bot ∈ Γ) := inferInstance
  haveI hatoms : Decidable (∃ p, p ∈ atomsOf Γ ∧ Formula.atom p ∈ Δ) :=
    decidableExistsMem (atomsOf Γ) (fun p => Formula.atom p ∈ Δ)
      (fun p => inferInstance)
  haveI himpL : Decidable (∃ q, q ∈ principals Γ ∧ ∃ k1 : Nat, k1 ≤ n ∧
      CutFree T (keep T Γ) (q.1 :: Δ) k1 ∧
        ∃ k2 : Nat, k2 ≤ n ∧ CutFree T (q.2 :: keep T Γ) Δ k2 ∧
          k1 + k2 + 1 ≤ n + 1) :=
    decidableExistsMem (principals Γ)
      (fun q => ∃ k1 : Nat, k1 ≤ n ∧ CutFree T (keep T Γ) (q.1 :: Δ) k1 ∧
        ∃ k2 : Nat, k2 ≤ n ∧ CutFree T (q.2 :: keep T Γ) Δ k2 ∧ k1 + k2 + 1 ≤ n + 1)
      (fun q => decidableExistsLe (fun k1 => CutFree T (keep T Γ) (q.1 :: Δ) k1 ∧
          ∃ k2 : Nat, k2 ≤ n ∧ CutFree T (q.2 :: keep T Γ) Δ k2 ∧ k1 + k2 + 1 ≤ n + 1) n
        (fun k1 hk1 => by
          haveI hA : Decidable (CutFree T (keep T Γ) (q.1 :: Δ) k1) := ih k1 hk1 _ _
          haveI hB : Decidable (∃ k2 : Nat, k2 ≤ n ∧
              CutFree T (q.2 :: keep T Γ) Δ k2 ∧ k1 + k2 + 1 ≤ n + 1) :=
            decidableExistsLe (fun k2 => CutFree T (q.2 :: keep T Γ) Δ k2 ∧
                k1 + k2 + 1 ≤ n + 1) n
              (fun k2 hk2 => by
                haveI : Decidable (CutFree T (q.2 :: keep T Γ) Δ k2) := ih k2 hk2 _ _
                exact inferInstance)
          exact inferInstance))
  haveI himpR : Decidable (∃ q, q ∈ principals Δ ∧ ∃ k0 : Nat, k0 ≤ n ∧
      CutFree T (q.1 :: Γ) (q.2 :: keep T Δ) k0 ∧ k0 + 1 ≤ n + 1) :=
    decidableExistsMem (principals Δ)
      (fun q => ∃ k0 : Nat, k0 ≤ n ∧
        CutFree T (q.1 :: Γ) (q.2 :: keep T Δ) k0 ∧ k0 + 1 ≤ n + 1)
      (fun q => decidableExistsLe (fun k0 => CutFree T (q.1 :: Γ) (q.2 :: keep T Δ) k0 ∧
          k0 + 1 ≤ n + 1) n
        (fun k0 hk0 => by
          haveI : Decidable (CutFree T (q.1 :: Γ) (q.2 :: keep T Δ) k0) := ih k0 hk0 _ _
          exact inferInstance))
  exact decidable_of_iff _
    (cutFree_succ_iff_bounded (T := T) (Γ := Γ) (Δ := Δ) (k := n)).symm

/-- **The closed form is decidable, computably.**  Recursion on the budget: the
step `cutFreeSuccDecidable` consumes decidability at all smaller budgets. -/
def cutFreeDecidableAux (T : List Formula) :
    (n : Nat) → ∀ j, j ≤ n → ∀ Γ Δ : List Formula, Decidable (CutFree T Γ Δ j)
  | 0, j, hj, Γ, Δ => by
      have hj0 : j = 0 := by omega
      subst hj0
      exact isFalse (cutFree_zero T Γ Δ)
  | n + 1, j, hj, Γ, Δ => by
      by_cases h : j ≤ n
      · exact cutFreeDecidableAux T n j h Γ Δ
      · have hje : j = n + 1 := by omega
        subst hje
        exact cutFreeSuccDecidable T n (fun m hm Γ' Δ' => cutFreeDecidableAux T n m hm Γ' Δ') Γ Δ

/-- **The closed form is decidable.** -/
def cutFree_decidable (T : List Formula) (k : Nat) (Γ Δ : List Formula) :
    Decidable (CutFree T Γ Δ k) :=
  cutFreeDecidableAux T k k (Nat.le_refl k) Γ Δ

/-- **The split is decidable over one-implication left contexts.**  Composing the
decidable tail condition, the two decidable leaf tests and the decidable closed form
with the restated criterion.  This closes `GbMDLLeafSeq3`'s second open row: the
third disjunct no longer needs a derivation search, only the bounded recursion. -/
def settled_decidable_frag1 {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : Frag1List Γ) (hyn : y ≠ Formula.atom n)
    (hy : Frag1F y) (hz : Frag1F z)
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
  haveI : Decidable (∃ k : Nat, k ≤ 9 ∧
      CutFree (Δu ++ Δv) Γ (twoΔ n y z) k) :=
    decidableExistsLe (fun k => CutFree (Δu ++ Δv) Γ (twoΔ n y z) k) 9
      (fun k _ => cutFree_decidable (Δu ++ Δv) k Γ (twoΔ n y z))
  decidable_of_iff _
    (settled_iff_tail_or_leaf_or_cutFree hΓ hyn hy hz hsub hp hq hsub' hp' hq').symm

/-! ## 5. The assembly

The eighth rung records the closed form, its equivalence with the derivation-level
closure, the restated criterion over one-implication left contexts, the two named
instances, the atomic collapse, and decidability. -/

/-- **The eighth rung: the closed form of the `sImpL` closure.**  Records:

* the closed form `CutFree T Γ Δ k` is exactly a disciplined cut-free derivation
  of node count at most `k` (`cutFree_iff_deriv_le`), hence the derivation-level
  closure of `GbMDLLeafSeq3` in closed form (`cutFree_iff_exists_deriv`);
* the specialization to one-implication left contexts and two-principal
  conclusions (`cutFree_twoΔ_iff`, `cutFree_twoΔ_iff_exists`);
* the restated criterion `Settled ↔ tail ∨ LeafLeftOK ∨ LeafRightOK2 ∨
  (∃ k ≤ 9, CutFree (Δu ++ Δv) Γ (twoΔ n y z) k)`;
* the `sq` instance satisfies only the closed-form disjunct
  (`sq_criterion_only_cutFree`) and the canonical residual fails it
  (`hard_cutResidual_leaf_cutFree`);
* the atomic collapse to identity completeness
  (`exists_cutFree_iff_initial_of_atomic`);
* decidability of the split over one-implication left contexts
  (`settled_decidable_frag1`). -/
theorem stripe_seven_leaf_frag3 :
    -- 1. the closed form is the disciplined cut-free derivation at bounded size
    (∀ {T Γ Δ : List Formula} {k : Nat}, NoBoxObList Γ → NoBoxObList Δ →
      (CutFree T Γ Δ k ↔
        ∃ s : SDer true Γ Δ, cutCount s = 0 ∧
          (∀ a : Formula, a ∉ T → NoCopy a s) ∧ ssize s ≤ k)) ∧
    -- 2. ... and at arbitrary size
    (∀ {T Γ Δ : List Formula}, NoBoxObList Γ → NoBoxObList Δ →
      ((∃ k : Nat, CutFree T Γ Δ k) ↔
        ∃ s : SDer true Γ Δ, cutCount s = 0 ∧ (∀ a : Formula, a ∉ T → NoCopy a s))) ∧
    -- 3. the closed form over one-implication left contexts
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} (_hΓ : Frag1List Γ)
      (_hy : Frag1F y) (_hz : Frag1F z) (T : List Formula) (k : Nat),
      (CutFree T Γ (twoΔ n y z) k ↔
        ∃ s : SDer true Γ (twoΔ n y z), cutCount s = 0 ∧
          (∀ a : Formula, a ∉ T → NoCopy a s) ∧ ssize s ≤ k)) ∧
    -- 4. the restated criterion
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (_hΓ : Frag1List Γ) (_hyn : y ≠ Formula.atom n)
      (_hy : Frag1F y) (_hz : Frag1F z)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
        ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
            (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
          LeafLeftOK Γ n y ∨ LeafRightOK2 Γ n z Δu Δv ∨
            ∃ k : Nat, k ≤ 9 ∧ CutFree (Δu ++ Δv) Γ (twoΔ n y z) k)) ∧
    -- 5. the `[p → p]` instance is settled through the closed form only
    (Frag1List sqΓ ∧
      Settled (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
        sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) ∧
      (¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
        (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
          c = Formula.imp (Formula.atom 2) (Formula.atom 0))) ∧
      ¬ LeafLeftOK sqΓ 0 (Formula.atom 1) ∧
      ¬ LeafRightOK2 sqΓ 0 (Formula.atom 2) [Formula.atom 0] ([] : List Formula) ∧
      (∃ k : Nat, k ≤ 9 ∧
        CutFree [Formula.atom 0] sqΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) k)) ∧
    -- 6. the canonical residual fails it
    (CutResidual rfl hardU hardV ∧
      (¬ ∃ k : Nat, k ≤ 9 ∧
        CutFree [hardA] hardΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) k)) ∧
    -- 7. over atomic contexts the closed form is identity completeness
    (∀ {T Γ Δ : List Formula} (_hΓ : AtomicList Γ) (_hΔ : AtomicList Δ),
      ((∃ k : Nat, CutFree T Γ Δ k) ↔
        (Formula.bot ∈ Γ ∨ ∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ))) ∧
    -- 8. the split is decidable over one-implication left contexts
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (_hΓ : Frag1List Γ) (_hyn : y ≠ Formula.atom n)
      (_hy : Frag1F y) (_hz : Frag1F z)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      Nonempty (Decidable (Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')))) :=
  ⟨(fun {T Γ Δ : List Formula} {k : Nat} (hΓ : NoBoxObList Γ) (hΔ : NoBoxObList Δ) =>
      cutFree_iff_deriv_le (T := T) (Γ := Γ) (Δ := Δ) (k := k) hΓ hΔ),
   (fun {T Γ Δ : List Formula} (hΓ : NoBoxObList Γ) (hΔ : NoBoxObList Δ) =>
      cutFree_iff_exists_deriv (T := T) (Γ := Γ) (Δ := Δ) hΓ hΔ),
   (fun {Γ : List Formula} {n : Nat} {y z : Formula} (hΓ : Frag1List Γ)
       (hy : Frag1F y) (hz : Frag1F z) (T : List Formula) (k : Nat) =>
      cutFree_twoΔ_iff (n := n) hΓ hy hz T k),
   (fun {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
       (hΓ : Frag1List Γ) (hyn : y ≠ Formula.atom n)
       (hy : Frag1F y) (hz : Frag1F z)
       (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
       (hp : Formula.atom n ∈ Formula.atom n :: Γ)
       (hq : Formula.atom n ∈ y :: Δu)
       (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
       (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
       (hq' : Formula.atom n ∈ Formula.atom n :: Δv) =>
      settled_iff_tail_or_leaf_or_cutFree hΓ hyn hy hz hsub hp hq hsub' hp' hq'),
   sq_criterion_only_cutFree,
   hard_cutResidual_leaf_cutFree,
   (fun {T Γ Δ : List Formula} (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) =>
      exists_cutFree_iff_initial_of_atomic (T := T) hΓ hΔ),
   (fun {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
       (hΓ : Frag1List Γ) (hyn : y ≠ Formula.atom n)
       (hy : Frag1F y) (hz : Frag1F z)
       (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
       (hp : Formula.atom n ∈ Formula.atom n :: Γ)
       (hq : Formula.atom n ∈ y :: Δu)
       (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
       (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
       (hq' : Formula.atom n ∈ Formula.atom n :: Δv) =>
      ⟨settled_decidable_frag1 hΓ hyn hy hz hsub hp hq hsub' hp' hq'⟩)⟩

end Scripture.Vedic.GbMDLLeafSeq4
