import Scripture.Vedic.GbMDLBranchBound

/-!
# Layer 3 — GbMDL: termination of the bounded branch recursion

`GbMDLBranchBound` introduced `BranchClosedA A U k Γ Δ`, the rule-by-rule branch
recursion with the cut constructor restricted to a finite candidate list `A` and
a rank budget `k`, and proved it characterizes the disciplined derivations
(`branchClosedA_iff_deriv`).  It recorded the *termination* of that recursion as
the open step: `→L`/`→R` fire at a retained implication and copy its immediate
subformula into the explicit context, so the recursion is not depth-bounded — the
rank budget `k` is a bound on cut *ranks*, not on derivation height, and it is
preserved by every constructor (the `cut` constructor only requires
`rank a ≤ k`, and its premises carry the same `k`).  This module closes the
termination question.

## The naive finite-state claim, and its escape

The suggested invariant "every premise context is a `keepNot`-image over the
subformula alphabet, hence the state space is finite" is false at the level of
lists, and the failure is kernel-checked here:

* `cons_not_keepNot_self` — a `→L` premise's right context `x :: Δ` is not the
  canonical tail `keepNot U Δ` as soon as `x ∉ Δ`;
* `reach_grow`, `state_space_infinite` — the `→L` rule re-fires on the
  self-implication `atom 0 → atom 1` and copies `atom 1` into the left context at
  every round, producing the reachable family
  `growΓ n = atom 1, …, atom 1, (atom 0 → atom 1)`; there is no bound on a
  reachable context's length, so the list-level search space is infinite.

## The repair: the set-quotient is finite and closed

The recursion, however, only ever *tests membership* and rebuilds contexts with
`keepNot`/`boxes`/cons.  Hence it is invariant under set equality of the two
contexts and of the forbidden alphabet:

* `SameSet`, `branchClosedA_sameSet` — `BranchClosedA` is unchanged when
  contexts are replaced by any list with the same members;
* `canon W X = W.filter (· ∈ X)` is the canonical representative, and
  `branchClosedA_canon_iff` reads the recursion on canonical states.

Every formula that can enter a reachable context lies in the finite universe
`univA U Γ Δ A = subAll U ++ subAll Γ ++ subAll Δ ++ subAll A`: cut candidates
enter directly (`a ∈ A`), their subformulas enter through the grown alphabet
`U ++ sub a`, and every copied formula is an immediate subformula of a principal
(`univA_sub_closed`, `univA_kid`).  The canonical states are the triples of
canonical contexts over this universe, enumerated by the explicit finite list
`allTriple W` (`mem_allTriple`, `canon_triple_mem`).

## The measure: the least fixed point over a finite state space

`step3` is one saturation round of the recursion on canonical states; `iter3`
iterates it by height, and `bound3 W = (allTriple W).length + 1` is the number of
rounds that suffices:

* `iter3_sound` — every accepted state is a bounded witness (`rules3_sound`
  transports each canonical premise back to its actual context by set
  invariance);
* `iter3_complete` — every bounded witness whose contexts lie in `W` is accepted
  at the bound; the induction follows the recursion and each premise state is
  identified with its canonical image by the congruence lemmas
  `canon_keepNot_canon`, `canon_cons_keepNot_canon`,
  `canon_keepNot_boxes_canon`, `canon_cons2_keepNot_boxes_canon`,
  `canon_append_canon`;
* `Agree3`, `stable_or_grow3`, `agree_propagate3`, `fix_agree3` — the round
  sequence stabilizes within `bound3 W` rounds because it is monotone in the
  finite set `allTriple W` (the count is by `List.countP` over that list);
* `fixpoint3` — hence a canonical state whose premises are all accepted at the
  bound is accepted at the bound.

## The decidability criterion

* `branchClosedA_iff_iter3` — `BranchClosedA A U k Γ Δ` is exactly the
  acceptance of the canonical state by the finite fixpoint at `univA U Γ Δ A`;
* `branchClosedA_decidable` — **the bounded recursion is decidable at every
  finite candidate list `A`, alphabet `U`, rank `k` and context pair**, by an
  actual decision procedure (a `def`, not a classical instance).  It subsumes
  `GbMDLBranchBound.branchClosedA_zero_atom_decidable` at `k = 0`
  (`branchClosedA_zero_atom_decidable_general`) and the cut-free `NoBoxOb`
  criterion, which are instances of the same recursion;
* `leftBranch_of_branchClosedA_decidable` — a bounded witness at the branch
  sequent is a sufficient decidable criterion for the branch;
* `branchClosed_decidable_of_bound`, `leftBranch_decidable_of_bound`,
  `rightBranch_decidable_of_bound` — the *unbounded* closed form and the exact
  branch obligation are decidable as soon as the uniform finite candidate list
  `BranchClosed → BranchClosedA` is supplied at the instance.

## What remains, exactly

One step is still missing, and it is not termination: the **uniform finite
candidate list** `BranchClosed U k Γ Δ → BranchClosedA A U k Γ Δ` with an `A`
computed from the inputs (the frontier of `GbMDLBranchBound`, where tree
preservation is refuted by `not_cutsWithin_alphabet_freshW`).  With that list,
`branchClosed_decidable_of_bound` decides the closed form and the branch at every
rank; without it, `BranchClosed`/`LeftBranch` themselves are not decided here.
The recursive/termination part is closed: the state space is finite on the
`SameSet`-quotient, the fixpoint bound is explicit, and no depth bound on `k` is
needed or available.

**Frontier sentence.**  The bounded branch recursion terminates on the
`SameSet`-quotient of its state space — `BranchClosedA A U k Γ Δ` is decidable at
every finite candidate list, alphabet, rank and context pair
(`branchClosedA_decidable`, via the finite canonical fixpoint `iter3` over
`univA U Γ Δ A` and `allTriple`) while the list-level context growth is unbounded
(`state_space_infinite`), so the only remaining step for the exact criterion is
the uniform finite candidate list `BranchClosed → BranchClosedA`
(`branchClosed_decidable_of_bound`, `leftBranch_decidable_of_bound`), not
termination.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom set
is a subset of `[propext, Classical.choice, Quot.sound]` (`Classical.choice`
enters only through the counting argument `stable_or_grow3` and the inherited
completeness results).

Layer: **L3**.
-/


set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLBranchTerm

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLBranchGeneral
open Scripture.Vedic.GbMDLBranchDecide
open Scripture.Vedic.GbMDLBranchBound
open Scripture.Vedic.GbMDLLeafSeq4
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLEssentialRoot

/-! ## 1. Set-level context equality -/

/-- Two contexts are equal as sets: they have the same members.  Every
constructor of `BranchClosedA` tests its side conditions by membership and
recomputes its premise contexts with `keepNot`/`boxes`/cons, all of which
respect `SameSet`; so the recursion cannot distinguish `SameSet` contexts. -/
def SameSet (Γ Γ' : List Formula) : Prop := ∀ z, z ∈ Γ ↔ z ∈ Γ'

theorem sameSet_refl (Γ : List Formula) : SameSet Γ Γ := fun _ => Iff.rfl

theorem sameSet_symm {Γ Γ' : List Formula} (h : SameSet Γ Γ') : SameSet Γ' Γ :=
  fun z => (h z).symm

theorem sameSet_trans {Γ Γ' Γ'' : List Formula} (h : SameSet Γ Γ')
    (h' : SameSet Γ' Γ'') : SameSet Γ Γ'' :=
  fun z => (h z).trans (h' z)

theorem sameSet_of_eq {Γ Γ' : List Formula} (h : Γ = Γ') : SameSet Γ Γ' :=
  fun _ => by rw [h]

theorem sameSet_cons {a : Formula} {Γ Γ' : List Formula} (h : SameSet Γ Γ') :
    SameSet (a :: Γ) (a :: Γ') := by
  intro z; rw [List.mem_cons, List.mem_cons]; exact ⟨fun hz => hz.imp id (h z).mp,
    fun hz => hz.imp id (h z).mpr⟩

theorem sameSet_append_left {A A' B : List Formula} (h : SameSet A A') :
    SameSet (A ++ B) (A' ++ B) := by
  intro z; rw [List.mem_append, List.mem_append]; exact ⟨fun hz => hz.imp (h z).mp id,
    fun hz => hz.imp (h z).mpr id⟩

theorem sameSet_append_right (A : List Formula) {B B' : List Formula}
    (h : SameSet B B') : SameSet (A ++ B) (A ++ B') := by
  intro z; rw [List.mem_append, List.mem_append]; exact ⟨fun hz => hz.imp id (h z).mp,
    fun hz => hz.imp id (h z).mpr⟩

theorem sameSet_keepNot {U U' Γ Γ' : List Formula} (hU : SameSet U U')
    (hΓ : SameSet Γ Γ') : SameSet (keepNot U Γ) (keepNot U' Γ') := by
  intro z
  rw [mem_keepNot, mem_keepNot]
  exact ⟨fun hz => ⟨(hΓ z).mp hz.1, fun hzu => hz.2 ((hU z).mpr hzu)⟩,
    fun hz => ⟨(hΓ z).mpr hz.1, fun hzu => hz.2 ((hU z).mp hzu)⟩⟩

theorem sameSet_boxes {Γ Γ' : List Formula} (h : SameSet Γ Γ') :
    SameSet (boxes Γ) (boxes Γ') := by
  intro z; rw [mem_boxes, mem_boxes]
  exact ⟨fun hz => ⟨(h z).mp hz.1, hz.2⟩, fun hz => ⟨(h z).mpr hz.1, hz.2⟩⟩

theorem sameSet_bot_iff {Γ Γ' : List Formula} (h : SameSet Γ Γ') :
    Formula.bot ∈ Γ ↔ Formula.bot ∈ Γ' := h Formula.bot

theorem sameSet_atom_iff {Γ Γ' : List Formula} (h : SameSet Γ Γ') (p : Nat) :
    Formula.atom p ∈ Γ ↔ Formula.atom p ∈ Γ' := h (Formula.atom p)

theorem sameSet_imp_iff {Γ Γ' : List Formula} (h : SameSet Γ Γ') {x y : Formula} :
    Formula.imp x y ∈ Γ ↔ Formula.imp x y ∈ Γ' := h _

/-! ### The canonical representative `canon W Γ` -/

/-- `canon W Γ` as a set equals `Γ`, provided `Γ`'s members lie in `W`. -/
theorem sameSet_canon {W Γ : List Formula} (h : ∀ z ∈ Γ, z ∈ W) :
    SameSet (canon W Γ) Γ := by
  intro z
  rw [mem_canon]
  exact ⟨fun hz => hz.2, fun hz => ⟨h z hz, hz⟩⟩

/-- Pointwise agreement on the universe `W` is enough to identify canonical
representatives. -/
def SameSetOn (W X Y : List Formula) : Prop := ∀ z ∈ W, (z ∈ X ↔ z ∈ Y)

theorem sameSetOn_of_sameSet {W X Y : List Formula} (h : SameSet X Y) : SameSetOn W X Y :=
  fun z _ => h z

theorem sameSetOn_symm {W X Y : List Formula} (h : SameSetOn W X Y) : SameSetOn W Y X :=
  fun z hz => (h z hz).symm

theorem canon_congr_on {W X Y : List Formula} (h : SameSetOn W X Y) :
    canon W X = canon W Y :=
  canon_congr h

/-- `canon W X` agrees with `X` on `W`, unconditionally. -/
theorem sameSetOn_canon {W X : List Formula} : SameSetOn W (canon W X) X := by
  intro z hz
  rw [mem_canon]
  exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩

theorem sameSetOn_cons {W : List Formula} {x : Formula} (hx : x ∈ W)
    {X Y : List Formula} (h : SameSetOn W X Y) : SameSetOn W (x :: X) (x :: Y) := by
  intro z hz
  rw [List.mem_cons, List.mem_cons]
  exact ⟨fun hz' => hz'.imp id (h z hz).mp, fun hz' => hz'.imp id (h z hz).mpr⟩

theorem sameSetOn_keepNot {W U U' Γ Γ' : List Formula} (hU : SameSetOn W U U')
    (hΓ : SameSetOn W Γ Γ') : SameSetOn W (keepNot U Γ) (keepNot U' Γ') := by
  intro z hz
  rw [mem_keepNot, mem_keepNot]
  exact ⟨fun h => ⟨(hΓ z hz).mp h.1, fun hzu => h.2 ((hU z hz).mpr hzu)⟩,
    fun h => ⟨(hΓ z hz).mpr h.1, fun hzu => h.2 ((hU z hz).mp hzu)⟩⟩

theorem sameSetOn_boxes {W Γ Γ' : List Formula} (h : SameSetOn W Γ Γ') :
    SameSetOn W (boxes Γ) (boxes Γ') := by
  intro z hz
  rw [mem_boxes, mem_boxes]
  exact ⟨fun h' => ⟨(h z hz).mp h'.1, h'.2⟩, fun h' => ⟨(h z hz).mpr h'.1, h'.2⟩⟩

theorem sameSetOn_append_left {W A A' B : List Formula} (h : SameSetOn W A A') :
    SameSetOn W (A ++ B) (A' ++ B) := by
  intro z hz
  rw [List.mem_append, List.mem_append]
  exact ⟨fun h' => h'.imp (h z hz).mp id, fun h' => h'.imp (h z hz).mpr id⟩

/-! ## 2. Invariance of the bounded recursion under set equality -/

/-- **The recursion is invariant under set equality of both contexts and of the
forbidden alphabet.**  Every constructor's side condition is a membership test
and every premise context is rebuilt by `keepNot`/`boxes`/cons, all of which
commute with `SameSet`. -/
theorem branchClosedA_sameSet_forward {A : List Formula}
    {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosedA A U k Γ Δ) :
    ∀ {U' Γ' Δ' : List Formula}, SameSet U U' → SameSet Γ Γ' → SameSet Δ Δ' →
      BranchClosedA A U' k Γ' Δ' := by
  induction h with
  | bot hb =>
      intro U' Γ' Δ' _ hΓ' _
      exact .bot ((hΓ' Formula.bot).mp hb)
  | ax hp hq =>
      intro U' Γ' Δ' _ hΓ' hΔ'
      exact .ax ((hΓ' _).mp hp) ((hΔ' _).mp hq)
  | impL hm h1 h2 ih1 ih2 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      refine .impL ((hΓ' _).mp hm) (ih1 hU' (sameSet_keepNot hU' hΓ') (sameSet_cons hΔ'))
        (ih2 hU' (sameSet_cons (sameSet_keepNot hU' hΓ')) hΔ')
  | impR hm h0 ih0 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      exact .impR ((hΔ' _).mp hm) (ih0 hU' (sameSet_cons hΓ') (sameSet_cons (sameSet_keepNot hU' hΔ')))
  | four hm h0 ih0 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      exact .four ((hΔ' _).mp hm) (ih0 hU' (sameSet_keepNot hU' (sameSet_boxes hΓ'))
        (sameSet_refl _))
  | t hm h0 ih0 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      exact .t ((hΓ' _).mp hm) (ih0 hU' (sameSet_cons (sameSet_keepNot hU' hΓ')) hΔ')
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      refine .mon ((hΓ' _).mp h1) ((hΔ' _).mp h2)
        (ih1 hU' (sameSet_cons (sameSet_keepNot hU' (sameSet_boxes hΓ'))) (sameSet_refl _))
        (ih2 hU' (sameSet_cons (sameSet_keepNot hU' (sameSet_boxes hΓ'))) (sameSet_refl _))
        (ih3 hU' (sameSet_cons (sameSet_keepNot hU' (sameSet_boxes hΓ'))) (sameSet_refl _))
  | d1 h1 h0 ih0 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      exact .d1 ((hΓ' _).mp h1) (ih0 hU' (sameSet_cons (sameSet_keepNot hU' (sameSet_boxes hΓ')))
        (sameSet_refl _))
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      refine .d2 ((hΓ' _).mp h1) ((hΓ' _).mp h2)
        (ih0 hU' (sameSet_cons (sameSet_cons (sameSet_keepNot hU' (sameSet_boxes hΓ'))))
          (sameSet_refl _))
        (ih1 hU' (sameSet_cons (sameSet_keepNot hU' (sameSet_boxes hΓ'))) (sameSet_refl _))
        (ih2 hU' (sameSet_cons (sameSet_keepNot hU' (sameSet_boxes hΓ'))) (sameSet_refl _))
  | cut hA hrank h1 h2 ih1 ih2 =>
      intro U' Γ' Δ' hU' hΓ' hΔ'
      exact .cut hA hrank
        (ih1 (sameSet_append_left hU') hΓ' (sameSet_cons hΔ'))
        (ih2 (sameSet_append_left hU') (sameSet_cons hΓ') hΔ')

/-- **The recursion is invariant under set equality** (both directions). -/
theorem branchClosedA_sameSet {A U U' Γ Γ' Δ Δ' : List Formula} {k : Nat}
    (hU : SameSet U U') (hΓ : SameSet Γ Γ') (hΔ : SameSet Δ Δ') :
    BranchClosedA A U k Γ Δ ↔ BranchClosedA A U' k Γ' Δ' :=
  ⟨fun h => branchClosedA_sameSet_forward h hU hΓ hΔ,
    fun h => branchClosedA_sameSet_forward h (sameSet_symm hU) (sameSet_symm hΓ) (sameSet_symm hΔ)⟩

/-- The same-set form of the recursion at the canonical representative. -/
theorem branchClosedA_canon_iff {A W U Γ Δ : List Formula} {k : Nat}
    (hU : ∀ z ∈ U, z ∈ W) (hΓ : ∀ z ∈ Γ, z ∈ W) (hΔ : ∀ z ∈ Δ, z ∈ W) :
    BranchClosedA A U k Γ Δ ↔
      BranchClosedA A (canon W U) k (canon W Γ) (canon W Δ) :=
  branchClosedA_sameSet (sameSet_symm (sameSet_canon hU)) (sameSet_symm (sameSet_canon hΓ))
    (sameSet_symm (sameSet_canon hΔ))

/-! ## 3. The finite subformula universe of the bounded recursion -/

/-- The universe in which every reachable context and every growable alphabet
lives: the subformula closures of the input alphabet, of both contexts, and of
the cut-candidate list.  It is finite and closed under subformulas. -/
def univA (U Γ Δ A : List Formula) : List Formula :=
  subAll U ++ subAll Γ ++ subAll Δ ++ subAll A

theorem mem_univA_U {U Γ Δ A : List Formula} {z : Formula} (hz : z ∈ U) :
    z ∈ univA U Γ Δ A :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (self_mem_subAll hz)))

theorem mem_univA_Γ {U Γ Δ A : List Formula} {z : Formula} (hz : z ∈ Γ) :
    z ∈ univA U Γ Δ A :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (self_mem_subAll hz)))

theorem mem_univA_Δ {U Γ Δ A : List Formula} {z : Formula} (hz : z ∈ Δ) :
    z ∈ univA U Γ Δ A :=
  List.mem_append_left _ (List.mem_append_right _ (self_mem_subAll hz))

theorem mem_univA_A {U Γ Δ A : List Formula} {z : Formula} (hz : z ∈ A) :
    z ∈ univA U Γ Δ A :=
  List.mem_append_right _ (self_mem_subAll hz)

theorem mem_univA_sub_U {U Γ Δ A : List Formula} {z y : Formula} (hz : z ∈ subAll U)
    (hy : y ∈ sub z) : y ∈ univA U Γ Δ A := by
  obtain ⟨γ, hγ, hzγ⟩ := List.mem_flatMap.mp hz
  exact List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨γ, hγ, sub_subset_of_mem_sub γ z hzγ y hy⟩)))

theorem mem_univA_sub_Γ {U Γ Δ A : List Formula} {z y : Formula} (hz : z ∈ subAll Γ)
    (hy : y ∈ sub z) : y ∈ univA U Γ Δ A := by
  obtain ⟨γ, hγ, hzγ⟩ := List.mem_flatMap.mp hz
  exact List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨γ, hγ, sub_subset_of_mem_sub γ z hzγ y hy⟩)))

theorem mem_univA_sub_Δ {U Γ Δ A : List Formula} {z y : Formula} (hz : z ∈ subAll Δ)
    (hy : y ∈ sub z) : y ∈ univA U Γ Δ A := by
  obtain ⟨γ, hγ, hzγ⟩ := List.mem_flatMap.mp hz
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨γ, hγ, sub_subset_of_mem_sub γ z hzγ y hy⟩))

theorem mem_univA_sub_A {U Γ Δ A : List Formula} {z y : Formula} (hz : z ∈ subAll A)
    (hy : y ∈ sub z) : y ∈ univA U Γ Δ A := by
  obtain ⟨γ, hγ, hzγ⟩ := List.mem_flatMap.mp hz
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨γ, hγ, sub_subset_of_mem_sub γ z hzγ y hy⟩)

/-- **The universe is closed under subformulas.** -/
theorem univA_sub_closed {U Γ Δ A : List Formula} {z : Formula} (hz : z ∈ univA U Γ Δ A) :
    ∀ y ∈ sub z, y ∈ univA U Γ Δ A := by
  rcases List.mem_append.mp hz with hz | hz
  · rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact fun y hy => mem_univA_sub_U hz hy
      · exact fun y hy => mem_univA_sub_Γ hz hy
    · exact fun y hy => mem_univA_sub_Δ hz hy
  · exact fun y hy => mem_univA_sub_A hz hy

/-- A kid of a universe member is in the universe. -/
theorem univA_kid {U Γ Δ A : List Formula} {z y : Formula} (hz : z ∈ univA U Γ Δ A)
    (hy : y ∈ kids z) : y ∈ univA U Γ Δ A :=
  univA_sub_closed hz y (sub_closed z z (self_mem_sub z) y hy)

/-- The universe contains the full subformula closure of any of its members. -/
theorem univA_sub_of_mem {U Γ Δ A : List Formula} {z y : Formula}
    (hz : z ∈ univA U Γ Δ A) (hy : y ∈ sub z) : y ∈ univA U Γ Δ A :=
  univA_sub_closed hz y hy

/-! ## 4. Canonical triple states and the finite search space -/

/-- A canonical recursion state: the forbidden alphabet, the left context and the
right context, each represented by its `canon`-image in a universe `W`. -/
abbrev St := List Formula × List Formula × List Formula

/-- All canonical states over `W`. -/
def allTriple (W : List Formula) : List St :=
  (subsetsOf W).flatMap fun U => (subsetsOf W).flatMap fun Γ =>
    (subsetsOf W).map fun Δ => (U, Γ, Δ)

theorem mem_allTriple {W : List Formula} {s : St} :
    s ∈ allTriple W ↔ s.1 ∈ subsetsOf W ∧ s.2.1 ∈ subsetsOf W ∧ s.2.2 ∈ subsetsOf W := by
  obtain ⟨U, Γ, Δ⟩ := s
  simp only [allTriple, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨u, hu, g, hg, d, hd, h⟩
    cases h
    exact ⟨hu, hg, hd⟩
  · rintro ⟨hu, hg, hd⟩
    exact ⟨U, hu, Γ, hg, Δ, hd, rfl⟩

theorem canon_triple_mem (W U Γ Δ : List Formula) :
    (canon W U, canon W Γ, canon W Δ) ∈ allTriple W :=
  mem_allTriple.mpr ⟨canon_mem _ _, canon_mem _ _, canon_mem _ _⟩

theorem triple_canon_mem {W : List Formula} {s : St} (hs : s ∈ allTriple W) :
    (canon W s.1, canon W s.2.1, canon W s.2.2) ∈ allTriple W :=
  canon_triple_mem W _ _ _

theorem triple_subset_W {W : List Formula} {s : St} (hs : s ∈ allTriple W) :
    (∀ z ∈ s.1, z ∈ W) ∧ (∀ z ∈ s.2.1, z ∈ W) ∧ (∀ z ∈ s.2.2, z ∈ W) := by
  obtain ⟨h1, h2, h3⟩ := mem_allTriple.mp hs
  exact ⟨over_of_mem_subsetsOf h1, over_of_mem_subsetsOf h2, over_of_mem_subsetsOf h3⟩

theorem canon_subset_W {W X : List Formula} : ∀ z ∈ canon W X, z ∈ W :=
  fun z hz => (mem_canon.mp hz).1

/-! ## 5. The one-step rule analysis -/

/-- The atom-sharing leaf test. -/
def axC3 (Δ : List Formula) : Formula → Bool
  | .atom p => decide (Formula.atom p ∈ Δ)
  | _ => false

theorem axC3_spec {Δ : List Formula} {x : Formula} (h : axC3 Δ x = true) :
    ∃ p, x = .atom p ∧ Formula.atom p ∈ Δ := by
  cases x <;> simp only [axC3, Bool.false_eq_true] at h
  exact ⟨_, rfl, of_decide_eq_true h⟩

/-- `→L` on the left context, with the canonical tails of the premise states. -/
def impLC3 (W : List Formula) (D : St → Bool) (U Γ Δ : List Formula) : Formula → Bool
  | .imp a b => D (canon W U, canon W (keepNot U Γ), canon W (a :: Δ)) &&
      D (canon W U, canon W (b :: keepNot U Γ), canon W Δ)
  | _ => false

theorem impLC3_spec {W U Γ Δ : List Formula} {D : St → Bool} {x : Formula}
    (h : impLC3 W D U Γ Δ x = true) :
    ∃ a b, x = .imp a b ∧
      D (canon W U, canon W (keepNot U Γ), canon W (a :: Δ)) = true ∧
      D (canon W U, canon W (b :: keepNot U Γ), canon W Δ) = true := by
  cases x <;> simp only [impLC3, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

/-- `→R` on the right context. -/
def impRC3 (W : List Formula) (D : St → Bool) (U Γ Δ : List Formula) : Formula → Bool
  | .imp a b => D (canon W U, canon W (a :: Γ), canon W (b :: keepNot U Δ))
  | _ => false

theorem impRC3_spec {W U Γ Δ : List Formula} {D : St → Bool} {x : Formula}
    (h : impRC3 W D U Γ Δ x = true) :
    ∃ a b, x = .imp a b ∧
      D (canon W U, canon W (a :: Γ), canon W (b :: keepNot U Δ)) = true := by
  cases x <;> simp only [impRC3, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

/-- `4` on the right context. -/
def fourC3 (W : List Formula) (D : St → Bool) (U Γ : List Formula) : Formula → Bool
  | .box a => D (canon W U, canon W (keepNot U (boxes Γ)), canon W [a])
  | _ => false

theorem fourC3_spec {W U Γ : List Formula} {D : St → Bool} {x : Formula}
    (h : fourC3 W D U Γ x = true) :
    ∃ a, x = .box a ∧
      D (canon W U, canon W (keepNot U (boxes Γ)), canon W [a]) = true := by
  cases x <;> simp only [fourC3, Bool.false_eq_true] at h
  exact ⟨_, rfl, h⟩

/-- `T` on the left context. -/
def tC3 (W : List Formula) (D : St → Bool) (U Γ Δ : List Formula) : Formula → Bool
  | .box a => D (canon W U, canon W (a :: keepNot U Γ), canon W Δ)
  | _ => false

theorem tC3_spec {W U Γ Δ : List Formula} {D : St → Bool} {x : Formula}
    (h : tC3 W D U Γ Δ x = true) :
    ∃ a, x = .box a ∧
      D (canon W U, canon W (a :: keepNot U Γ), canon W Δ) = true := by
  cases x <;> simp only [tC3, Bool.false_eq_true] at h
  exact ⟨_, rfl, h⟩

/-- `Mon` on a pair of obligations. -/
def monC3 (W : List Formula) (D : St → Bool) (U Γ : List Formula) :
    Formula → Formula → Bool
  | .ob φ ψ, .ob θ χ =>
      D (canon W U, canon W (φ :: keepNot U (boxes Γ)), canon W [θ]) &&
      D (canon W U, canon W (ψ :: keepNot U (boxes Γ)), canon W [χ]) &&
      D (canon W U, canon W (χ :: keepNot U (boxes Γ)), canon W [ψ])
  | _, _ => false

theorem monC3_spec {W U Γ : List Formula} {D : St → Bool} {x y : Formula}
    (h : monC3 W D U Γ x y = true) :
    ∃ φ ψ θ χ, x = .ob φ ψ ∧ y = .ob θ χ ∧
      D (canon W U, canon W (φ :: keepNot U (boxes Γ)), canon W [θ]) = true ∧
      D (canon W U, canon W (ψ :: keepNot U (boxes Γ)), canon W [χ]) = true ∧
      D (canon W U, canon W (χ :: keepNot U (boxes Γ)), canon W [ψ]) = true := by
  cases x <;> cases y <;> simp only [monC3, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, _, _, rfl, rfl, h.1.1, h.1.2, h.2⟩

/-- `D₁` on a left obligation. -/
def d1C3 (W : List Formula) (D : St → Bool) (U Γ : List Formula) : Formula → Bool
  | .ob φ _ => D (canon W U, canon W (φ :: keepNot U (boxes Γ)), canon W ([] : List Formula))
  | _ => false

theorem d1C3_spec {W U Γ : List Formula} {D : St → Bool} {x : Formula}
    (h : d1C3 W D U Γ x = true) :
    ∃ φ ψ, x = .ob φ ψ ∧
      D (canon W U, canon W (φ :: keepNot U (boxes Γ)), canon W []) = true := by
  cases x <;> simp only [d1C3, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

/-- `D₂` on two left obligations. -/
def d2C3 (W : List Formula) (D : St → Bool) (U Γ : List Formula) :
    Formula → Formula → Bool
  | .ob φ ψ, .ob θ χ =>
      D (canon W U, canon W (φ :: θ :: keepNot U (boxes Γ)), canon W []) &&
      D (canon W U, canon W (ψ :: keepNot U (boxes Γ)), canon W [χ]) &&
      D (canon W U, canon W (χ :: keepNot U (boxes Γ)), canon W [ψ])
  | _, _ => false

theorem d2C3_spec {W U Γ : List Formula} {D : St → Bool} {x y : Formula}
    (h : d2C3 W D U Γ x y = true) :
    ∃ φ ψ θ χ, x = .ob φ ψ ∧ y = .ob θ χ ∧
      D (canon W U, canon W (φ :: θ :: keepNot U (boxes Γ)), canon W []) = true ∧
      D (canon W U, canon W (ψ :: keepNot U (boxes Γ)), canon W [χ]) = true ∧
      D (canon W U, canon W (χ :: keepNot U (boxes Γ)), canon W [ψ]) = true := by
  cases x <;> cases y <;> simp only [d2C3, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, _, _, rfl, rfl, h.1.1, h.1.2, h.2⟩

/-- The rank-bounded `cut` on a candidate of `A`, with the alphabet grown by
`sub a`. -/
def cutC3 (W : List Formula) (D : St → Bool) (A : List Formula) (k : Nat)
    (U Γ Δ : List Formula) : Formula → Bool
  | a => decide (a ∈ A) && decide (rank a ≤ k) &&
      D (canon W (U ++ sub a), canon W Γ, canon W (a :: Δ)) &&
      D (canon W (U ++ sub a), canon W (a :: Γ), canon W Δ)

theorem cutC3_spec {W U Γ Δ A : List Formula} {D : St → Bool} {k : Nat} {x : Formula}
    (h : cutC3 W D A k U Γ Δ x = true) :
    x ∈ A ∧ rank x ≤ k ∧
      D (canon W (U ++ sub x), canon W Γ, canon W (x :: Δ)) = true ∧
      D (canon W (U ++ sub x), canon W (x :: Γ), canon W Δ) = true := by
  simp only [cutC3, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- One rule whose conclusion state is `(U, Γ, Δ)` and whose premise states are
canonicalized before being looked up in `D`. -/
def rules3 (A W : List Formula) (k : Nat) (D : St → Bool) (U Γ Δ : List Formula) : Bool :=
  Γ.any (axC3 Δ) || decide (Formula.bot ∈ Γ) ||
  Γ.any (impLC3 W D U Γ Δ) || Δ.any (impRC3 W D U Γ Δ) ||
  Δ.any (fourC3 W D U Γ) || Γ.any (tC3 W D U Γ Δ) ||
  Γ.any (fun x => Δ.any (monC3 W D U Γ x)) ||
  Γ.any (d1C3 W D U Γ) || Γ.any (fun x => Γ.any (d2C3 W D U Γ x)) ||
  A.any (cutC3 W D A k U Γ Δ)

/-- One saturation round for the triple-state recursion. -/
def step3 (A W : List Formula) (k : Nat) (D : St → Bool)
    (U Γ Δ : List Formula) : Bool :=
  D (U, Γ, Δ) || rules3 A W k D U Γ Δ

/-- Closing the recursion by height: sequents accepted after `n` rounds. -/
def iter3 (A W : List Formula) (k : Nat) : Nat → St → Bool
  | 0 => fun _ => false
  | n + 1 => fun s => step3 A W k (fun t => iter3 A W k n t) s.1 s.2.1 s.2.2

section RulesIntro

variable {A W : List Formula} {k : Nat} {D : St → Bool} {U Γ Δ : List Formula}

theorem rules3_ax (h : Γ.any (axC3 Δ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_bot (h : decide (Formula.bot ∈ Γ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_impL (h : Γ.any (impLC3 W D U Γ Δ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_impR (h : Δ.any (impRC3 W D U Γ Δ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_four (h : Δ.any (fourC3 W D U Γ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_t (h : Γ.any (tC3 W D U Γ Δ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_mon (h : Γ.any (fun x => Δ.any (monC3 W D U Γ x)) = true) :
    rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_d1 (h : Γ.any (d1C3 W D U Γ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_d2 (h : Γ.any (fun x => Γ.any (d2C3 W D U Γ x)) = true) :
    rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

theorem rules3_cut (h : A.any (cutC3 W D A k U Γ Δ) = true) : rules3 A W k D U Γ Δ = true := by
  unfold rules3; rw [h]; simp

end RulesIntro

/-! ## 6. Soundness of one round and of the height-bounded closure -/

/-- Transport a derivation from the canonical representative of a premise back to
the premise itself. -/
theorem branchClosedA_of_canon {A U W X Y : List Formula} {k : Nat}
    (hU : ∀ z ∈ U, z ∈ W) (hX : ∀ z ∈ X, z ∈ W) (hY : ∀ z ∈ Y, z ∈ W)
    (h : BranchClosedA A (canon W U) k (canon W X) (canon W Y)) :
    BranchClosedA A U k X Y :=
  branchClosedA_sameSet_forward h (sameSet_canon hU) (sameSet_canon hX) (sameSet_canon hY)

/-- **One rule is sound**: if all its canonical premise states are accepted by a
sound `D`, so is its conclusion. -/
theorem rules3_sound {A W : List Formula} {k : Nat} {D : St → Bool}
    (hWsub : ∀ z ∈ W, ∀ y ∈ sub z, y ∈ W)
    (hWA : ∀ a ∈ A, a ∈ W)
    (hD : ∀ U Γ Δ, (∀ z ∈ U, z ∈ W) → (∀ z ∈ Γ, z ∈ W) → (∀ z ∈ Δ, z ∈ W) →
      D (U, Γ, Δ) = true → BranchClosedA A U k Γ Δ)
    {U Γ Δ : List Formula} (hU : ∀ z ∈ U, z ∈ W) (hΓ : ∀ z ∈ Γ, z ∈ W)
    (hΔ : ∀ z ∈ Δ, z ∈ W) (h : rules3 A W k D U Γ Δ = true) :
    BranchClosedA A U k Γ Δ := by
  simp only [rules3, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with (((((((((⟨x, hx, h⟩ | h) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) |
      ⟨x, hx, h⟩) | ⟨x, hx, y, hy, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, y, hy, h⟩) | ⟨x, hx, h⟩)
  · obtain ⟨p, rfl, hp⟩ := axC3_spec h
    exact .ax hx hp
  · exact .bot h
  · obtain ⟨a, b, rfl, h1, h2⟩ := impLC3_spec h
    have hab : Formula.imp a b ∈ W := hΓ _ hx
    have ha : a ∈ W := hWsub _ hab a ((by simp [sub, self_mem_sub]))
    have hb : b ∈ W := hWsub _ hab b ((by simp [sub, self_mem_sub]))
    have hK : ∀ z ∈ keepNot U Γ, z ∈ W := fun z hz => hΓ z (keepNot_sub hz)
    refine .impL hx
      (branchClosedA_of_canon hU hK (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact hΔ z hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h1))
      (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hb
        · exact hK z hz) hΔ (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h2))
  · obtain ⟨a, b, rfl, h0⟩ := impRC3_spec h
    have hab : Formula.imp a b ∈ W := hΔ _ hx
    have ha : a ∈ W := hWsub _ hab a ((by simp [sub, self_mem_sub]))
    have hb : b ∈ W := hWsub _ hab b ((by simp [sub, self_mem_sub]))
    have hK : ∀ z ∈ keepNot U Δ, z ∈ W := fun z hz => hΔ z (keepNot_sub hz)
    refine .impR hx (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact hΓ z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hb
        · exact hK z hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h0))
  · obtain ⟨a, rfl, h0⟩ := fourC3_spec h
    have ha : a ∈ W := hWsub _ (hΔ _ hx) a ((by simp [sub, self_mem_sub]))
    have hB : ∀ z ∈ boxes Γ, z ∈ W := fun z hz => hΓ z (mem_boxes.mp hz).1
    exact .four hx (branchClosedA_of_canon hU
      (fun z hz => hB z (keepNot_sub hz)) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h0))
  · obtain ⟨a, rfl, h0⟩ := tC3_spec h
    have ha : a ∈ W := hWsub _ (hΓ _ hx) a ((by simp [sub, self_mem_sub]))
    have hK : ∀ z ∈ keepNot U Γ, z ∈ W := fun z hz => hΓ z (keepNot_sub hz)
    exact .t hx (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact hK z hz) hΔ (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h0))
  · obtain ⟨φ, ψ, θ, χ, rfl, rfl, h1, h2, h3⟩ := monC3_spec h
    have ho1 : Formula.ob φ ψ ∈ W := hΓ _ hx
    have ho2 : Formula.ob θ χ ∈ W := hΔ _ hy
    have hφ : φ ∈ W := hWsub _ ho1 φ ((by simp [sub, self_mem_sub]))
    have hψ : ψ ∈ W := hWsub _ ho1 ψ ((by simp [sub, self_mem_sub]))
    have hθ : θ ∈ W := hWsub _ ho2 θ ((by simp [sub, self_mem_sub]))
    have hχ : χ ∈ W := hWsub _ ho2 χ ((by simp [sub, self_mem_sub]))
    have hB : ∀ z ∈ boxes Γ, z ∈ W := fun z hz => hΓ z (mem_boxes.mp hz).1
    have hK : ∀ z ∈ keepNot U (boxes Γ), z ∈ W := fun z hz => hB z (keepNot_sub hz)
    refine .mon hx hy
      (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hφ
        · exact hK z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hθ
        · cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h1))
      (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · exact hK z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h2))
      (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · exact hK z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h3))
  · obtain ⟨φ, ψ, rfl, h0⟩ := d1C3_spec h
    have ho1 : Formula.ob φ ψ ∈ W := hΓ _ hx
    have hφ : φ ∈ W := hWsub _ ho1 φ ((by simp [sub, self_mem_sub]))
    have hB : ∀ z ∈ boxes Γ, z ∈ W := fun z hz => hΓ z (mem_boxes.mp hz).1
    exact .d1 hx (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hφ
        · exact hB z (keepNot_sub hz)) (fun _ hz => by cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h0))
  · obtain ⟨φ, ψ, θ, χ, rfl, rfl, h1, h2, h3⟩ := d2C3_spec h
    have ho1 : Formula.ob φ ψ ∈ W := hΓ _ hx
    have ho2 : Formula.ob θ χ ∈ W := hΓ _ hy
    have hφ : φ ∈ W := hWsub _ ho1 φ ((by simp [sub, self_mem_sub]))
    have hψ : ψ ∈ W := hWsub _ ho1 ψ ((by simp [sub, self_mem_sub]))
    have hθ : θ ∈ W := hWsub _ ho2 θ ((by simp [sub, self_mem_sub]))
    have hχ : χ ∈ W := hWsub _ ho2 χ ((by simp [sub, self_mem_sub]))
    have hB : ∀ z ∈ boxes Γ, z ∈ W := fun z hz => hΓ z (mem_boxes.mp hz).1
    have hK : ∀ z ∈ keepNot U (boxes Γ), z ∈ W := fun z hz => hB z (keepNot_sub hz)
    refine .d2 hx hy
      (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hφ
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hθ
        · exact hK z hz) (fun _ hz => by cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h1))
      (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · exact hK z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h2))
      (branchClosedA_of_canon hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · exact hK z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · cases hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h3))
  · obtain ⟨hA, hrank, h1, h2⟩ := cutC3_spec h
    have ha : x ∈ W := hWA _ hA
    have hsubA : ∀ z ∈ sub x, z ∈ W := fun z hz => hWsub _ ha z hz
    have hU' : ∀ z ∈ U ++ sub x, z ∈ W := fun z hz => by
      rcases List.mem_append.mp hz with hz | hz
      · exact hU z hz
      · exact hsubA z hz
    exact .cut hA hrank
      (branchClosedA_of_canon hU' hΓ (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact hΔ z hz) (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h1))
      (branchClosedA_of_canon hU' (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ha
        · exact hΓ z hz) hΔ (hD _ _ _ (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1) h2))

/-- **Soundness of the height-bounded closure**: every accepted state is a
bounded witness. -/
theorem iter3_sound {A W : List Formula} {k : Nat}
    (hWsub : ∀ z ∈ W, ∀ y ∈ sub z, y ∈ W)
    (hWA : ∀ a ∈ A, a ∈ W) :
    ∀ (n : Nat) (U Γ Δ : List Formula), (∀ z ∈ U, z ∈ W) → (∀ z ∈ Γ, z ∈ W) →
      (∀ z ∈ Δ, z ∈ W) → iter3 A W k n (U, Γ, Δ) = true →
        BranchClosedA A U k Γ Δ
  | 0, U, Γ, Δ, hU, hΓ, hΔ, h => by simp [iter3] at h
  | n + 1, U, Γ, Δ, hU, hΓ, hΔ, h => by
      simp only [iter3, step3, Bool.or_eq_true] at h
      rcases h with h | h
      · exact iter3_sound hWsub hWA n U Γ Δ hU hΓ hΔ h
      · refine rules3_sound hWsub hWA (fun U' G E' hU' hG' hE' h' =>
          iter3_sound hWsub hWA n U' G E' hU' hG' hE' h') hU hΓ hΔ h

/-! ## 7. The finite fixpoint: bound, congruence, stabilization -/

/-- Two acceptors agree on every canonical state. -/
def Agree3 (W : List Formula) (D D' : St → Bool) : Prop :=
  ∀ s ∈ allTriple W, D s = D' s

theorem iter3_mono (A W : List Formula) (k n : Nat) {U Γ Δ : List Formula}
    (h : iter3 A W k n (U, Γ, Δ) = true) :
    iter3 A W k (n + 1) (U, Γ, Δ) = true := by
  simp only [iter3, step3, h, Bool.true_or]

theorem rules3_congr {A W : List Formula} {k : Nat} {D D' : St → Bool}
    (hf : ∀ U Γ Δ, D (canon W U, canon W Γ, canon W Δ) =
      D' (canon W U, canon W Γ, canon W Δ)) (U Γ Δ : List Formula) :
    rules3 A W k D U Γ Δ = rules3 A W k D' U Γ Δ := by
  have e2 : impLC3 W D U Γ Δ = impLC3 W D' U Γ Δ := by
    funext x; cases x <;> simp only [impLC3, hf]
  have e3 : impRC3 W D U Γ Δ = impRC3 W D' U Γ Δ := by
    funext x; cases x <;> simp only [impRC3, hf]
  have e4 : fourC3 W D U Γ = fourC3 W D' U Γ := by
    funext x; cases x <;> simp only [fourC3, hf]
  have e5 : tC3 W D U Γ Δ = tC3 W D' U Γ Δ := by
    funext x; cases x <;> simp only [tC3, hf]
  have e6 : (fun x => Δ.any (monC3 W D U Γ x)) =
      (fun x => Δ.any (monC3 W D' U Γ x)) := by
    funext x
    have ex : monC3 W D U Γ x = monC3 W D' U Γ x := by
      funext y; cases x <;> cases y <;> simp only [monC3, hf]
    rw [ex]
  have e7 : d1C3 W D U Γ = d1C3 W D' U Γ := by
    funext x; cases x <;> simp only [d1C3, hf]
  have e8 : (fun x => Γ.any (d2C3 W D U Γ x)) =
      (fun x => Γ.any (d2C3 W D' U Γ x)) := by
    funext x
    have ex : d2C3 W D U Γ x = d2C3 W D' U Γ x := by
      funext y; cases x <;> cases y <;> simp only [d2C3, hf]
    rw [ex]
  have e9 : cutC3 W D A k U Γ Δ = cutC3 W D' A k U Γ Δ := by
    funext x; simp only [cutC3, hf]
  simp only [rules3]
  rw [e2, e3, e4, e5, e6, e7, e8, e9]

theorem step3_congr {A W : List Formula} {k : Nat} {D D' : St → Bool}
    (h : Agree3 W D D') :
    Agree3 W (fun s => step3 A W k D s.1 s.2.1 s.2.2)
      (fun s => step3 A W k D' s.1 s.2.1 s.2.2) := by
  intro s hs
  have hf : ∀ U Γ Δ, D (canon W U, canon W Γ, canon W Δ) =
      D' (canon W U, canon W Γ, canon W Δ) :=
    fun U Γ Δ => h _ (canon_triple_mem W U Γ Δ)
  have hD : D (s.1, s.2.1, s.2.2) = D' (s.1, s.2.1, s.2.2) := h s hs
  show (D (s.1, s.2.1, s.2.2) || rules3 A W k D s.1 s.2.1 s.2.2) =
    (D' (s.1, s.2.1, s.2.2) || rules3 A W k D' s.1 s.2.1 s.2.2)
  rw [hD, rules3_congr hf]

/-- Rounds counted on the finite search space. -/
def cnt3 (A W : List Formula) (k : Nat) (n : Nat) : Nat :=
  (allTriple W).countP fun s => iter3 A W k n s

theorem stable_or_grow3 (A W : List Formula) (k : Nat) :
    ∀ n, (∃ j ≤ n, Agree3 W (iter3 A W k (j + 1)) (iter3 A W k j)) ∨
      n ≤ cnt3 A W k n
  | 0 => Or.inr (Nat.zero_le _)
  | n + 1 => by
    rcases stable_or_grow3 A W k n with ⟨j, hj, h⟩ | hk
    · exact Or.inl ⟨j, by omega, h⟩
    · by_cases ha : Agree3 W (iter3 A W k (n + 1)) (iter3 A W k n)
      · exact Or.inl ⟨n, by omega, ha⟩
      · right
        have : ∃ s ∈ allTriple W,
            iter3 A W k n s = false ∧ iter3 A W k (n + 1) s = true := by
          apply Classical.byContradiction
          intro hno
          apply ha
          intro s hs
          cases h1 : iter3 A W k (n + 1) s
          · cases h0 : iter3 A W k n s
            · rfl
            · rw [iter3_mono A W k n h0] at h1
              cases h1
          · cases h0 : iter3 A W k n s
            · exact (hno ⟨s, hs, h0, h1⟩).elim
            · rfl
        obtain ⟨s, hs, h0, h1⟩ := this
        have := countP_lt_of (p := fun s => iter3 A W k n s)
          (q := fun s => iter3 A W k (n + 1) s) h0 h1
          (fun x _ hx => iter3_mono A W k n hx) hs
        unfold cnt3 at hk ⊢
        omega

theorem agree_propagate3 (A W : List Formula) (k : Nat) {j : Nat}
    (h : Agree3 W (iter3 A W k (j + 1)) (iter3 A W k j)) :
    ∀ m, j ≤ m → Agree3 W (iter3 A W k (m + 1)) (iter3 A W k m) := by
  intro m hm
  induction m with
  | zero =>
      have : j = 0 := by omega
      subst this
      exact h
  | succ m ih =>
      by_cases hjm : j = m + 1
      · subst hjm
        exact h
      · exact step3_congr (ih (by omega))

/-- The number of saturation rounds that suffices. -/
def bound3 (W : List Formula) : Nat := (allTriple W).length + 1

theorem fix_agree3 (A W : List Formula) (k : Nat) :
    Agree3 W (iter3 A W k (bound3 W + 1)) (iter3 A W k (bound3 W)) := by
  rcases stable_or_grow3 A W k (bound3 W) with ⟨j, hj, h⟩ | hk
  · exact agree_propagate3 A W k h _ hj
  · have : cnt3 A W k (bound3 W) ≤ (allTriple W).length := List.countP_le_length
    unfold bound3 at hk this
    omega

/-- **The fixed point property**: a canonical state whose rule premises are all
accepted at the bound is itself accepted at the bound. -/
theorem fixpoint3 (A W : List Formula) (k : Nat) (U Γ Δ : List Formula)
    (h : rules3 A W k (iter3 A W k (bound3 W)) (canon W U) (canon W Γ)
      (canon W Δ) = true) :
    iter3 A W k (bound3 W) (canon W U, canon W Γ, canon W Δ) = true := by
  have := fix_agree3 A W k _ (canon_triple_mem W U Γ Δ)
  rw [← this]
  show step3 A W k (iter3 A W k (bound3 W)) (canon W U) (canon W Γ) (canon W Δ) = true
  simp only [step3, h, Bool.or_true]

/-! ## 8. Canonical congruence lemmas for the premise contexts -/

theorem canon_keepNot_canon (W U X : List Formula) :
    canon W (keepNot (canon W U) (canon W X)) = canon W (keepNot U X) := by
  refine canon_congr fun z hz => ?_
  have hg : z ∈ canon W X ↔ z ∈ X :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  have hu : z ∈ canon W U ↔ z ∈ U :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  rw [mem_keepNot, mem_keepNot, hg, hu]

theorem canon_cons_keepNot_canon (W U X : List Formula) (b : Formula) :
    canon W (b :: keepNot (canon W U) (canon W X)) =
      canon W (b :: keepNot U X) := by
  refine canon_congr fun z hz => ?_
  have hg : z ∈ canon W X ↔ z ∈ X :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  have hu : z ∈ canon W U ↔ z ∈ U :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  rw [List.mem_cons, List.mem_cons, mem_keepNot, mem_keepNot, hg, hu]

theorem canon_keepNot_boxes_canon (W U X : List Formula) :
    canon W (keepNot (canon W U) (boxes (canon W X))) =
      canon W (keepNot U (boxes X)) := by
  refine canon_congr fun z hz => ?_
  have hg : z ∈ canon W X ↔ z ∈ X :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  have hu : z ∈ canon W U ↔ z ∈ U :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  rw [mem_keepNot, mem_keepNot, mem_boxes, mem_boxes, hg, hu]

theorem canon_cons_keepNot_boxes_canon (W U X : List Formula) (b : Formula) :
    canon W (b :: keepNot (canon W U) (boxes (canon W X))) =
      canon W (b :: keepNot U (boxes X)) := by
  refine canon_congr fun z hz => ?_
  have hg : z ∈ canon W X ↔ z ∈ X :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  have hu : z ∈ canon W U ↔ z ∈ U :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  rw [List.mem_cons, List.mem_cons, mem_keepNot, mem_keepNot, mem_boxes, mem_boxes, hg, hu]

theorem canon_cons2_keepNot_boxes_canon (W U X : List Formula) (b c : Formula) :
    canon W (b :: c :: keepNot (canon W U) (boxes (canon W X))) =
      canon W (b :: c :: keepNot U (boxes X)) := by
  refine canon_congr fun z hz => ?_
  have hg : z ∈ canon W X ↔ z ∈ X :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  have hu : z ∈ canon W U ↔ z ∈ U :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_cons, mem_keepNot, mem_keepNot,
    mem_boxes, mem_boxes, hg, hu]

theorem canon_append_canon (W U : List Formula) (a : Formula) :
    canon W (canon W U ++ sub a) = canon W (U ++ sub a) := by
  refine canon_congr fun z hz => ?_
  have hu : z ∈ canon W U ↔ z ∈ U :=
    ⟨fun h => (mem_canon.mp h).2, fun h => mem_canon.mpr ⟨hz, h⟩⟩
  rw [List.mem_append, List.mem_append, hu]

/-! ## 9. Completeness: every bounded witness is accepted at the bound -/

/-- **Completeness of the finite-state saturation.**  Every bounded witness whose
contexts lie in `W` is accepted by the canonical fixpoint: the induction follows
the recursion, and each constructor's premise states are the canonical images of
its premise contexts by the congruence lemmas of §8. -/
theorem iter3_complete {A W : List Formula}
    (hWsub : ∀ z ∈ W, ∀ y ∈ sub z, y ∈ W)
    (hWA : ∀ a ∈ A, a ∈ W) :
    ∀ {U Γ Δ : List Formula} {k : Nat} (h : BranchClosedA A U k Γ Δ),
      (∀ z ∈ U, z ∈ W) → (∀ z ∈ Γ, z ∈ W) → (∀ z ∈ Δ, z ∈ W) →
      iter3 A W k (bound3 W) (canon W U, canon W Γ, canon W Δ) = true := by
  intro U Γ Δ k h
  induction h with
  | @bot U k Γ Δ hb =>
      intro hU hΓ hΔ
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_bot (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      simp only [decide_eq_true_eq]
      exact mem_canon.mpr ⟨hΓ Formula.bot hb, hb⟩
  | @ax U k Γ Δ p hp hq =>
      intro hU hΓ hΔ
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_ax (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.atom p, mem_canon.mpr ⟨hΓ _ hp, hp⟩, ?_⟩
      simp only [axC3, decide_eq_true_eq]
      exact mem_canon.mpr ⟨hΔ _ hq, hq⟩
  | @impL U k Γ Δ x y hm h1 h2 ih1 ih2 =>
      intro hU hΓ hΔ
      have hmW : Formula.imp x y ∈ W := hΓ _ hm
      have hxW : x ∈ W := hWsub _ hmW x (by simp [sub, self_mem_sub])
      have hyW : y ∈ W := hWsub _ hmW y (by simp [sub, self_mem_sub])
      have hKW : ∀ z ∈ keepNot U Γ, z ∈ W := fun z hz => hΓ z (keepNot_sub hz)
      have i1 := ih1 hU hKW (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxW
        · exact hΔ z hz)
      have i2 := ih2 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hyW
        · exact hKW z hz) hΔ
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_impL (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.imp x y, mem_canon.mpr ⟨hmW, hm⟩, ?_⟩
      simp only [impLC3, Bool.and_eq_true, canon_canon, canon_keepNot_canon, canon_cons_canon,
        canon_cons_keepNot_canon]
      exact ⟨i1, i2⟩
  | @impR U k Γ Δ x y hm h0 ih0 =>
      intro hU hΓ hΔ
      have hmW : Formula.imp x y ∈ W := hΔ _ hm
      have hxW : x ∈ W := hWsub _ hmW x (by simp [sub, self_mem_sub])
      have hyW : y ∈ W := hWsub _ hmW y (by simp [sub, self_mem_sub])
      have hKW : ∀ z ∈ keepNot U Δ, z ∈ W := fun z hz => hΔ z (keepNot_sub hz)
      have i0 := ih0 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxW
        · exact hΓ z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hyW
        · exact hKW z hz)
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_impR (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.imp x y, mem_canon.mpr ⟨hmW, hm⟩, ?_⟩
      simp only [impRC3, canon_canon, canon_keepNot_canon, canon_cons_canon,
        canon_cons_keepNot_canon]
      exact i0
  | @four U k Γ Δ b hm h0 ih0 =>
      intro hU hΓ hΔ
      have hmW : Formula.box b ∈ W := hΔ _ hm
      have hbW : b ∈ W := hWsub _ hmW b (by simp [sub, self_mem_sub])
      have i0 := ih0 hU
        (fun z hz => hΓ z (mem_boxes.mp (keepNot_sub hz)).1)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hbW
          · cases hz)
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_four (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.box b, mem_canon.mpr ⟨hmW, hm⟩, ?_⟩
      simp only [fourC3, canon_canon, canon_keepNot_boxes_canon]
      exact i0
  | @t U k Γ Δ b hm h0 ih0 =>
      intro hU hΓ hΔ
      have hmW : Formula.box b ∈ W := hΓ _ hm
      have hbW : b ∈ W := hWsub _ hmW b (by simp [sub, self_mem_sub])
      have hKW : ∀ z ∈ keepNot U Γ, z ∈ W := fun z hz => hΓ z (keepNot_sub hz)
      have i0 := ih0 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hbW
        · exact hKW z hz) hΔ
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_t (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.box b, mem_canon.mpr ⟨hmW, hm⟩, ?_⟩
      simp only [tC3, canon_canon, canon_cons_keepNot_canon]
      exact i0
  | @mon U k Γ Δ φ ψ θ χ h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      intro hU hΓ hΔ
      have hm1W : Formula.ob φ ψ ∈ W := hΓ _ h1
      have hm2W : Formula.ob θ χ ∈ W := hΔ _ h2
      have hφ : φ ∈ W := hWsub _ hm1W φ (by simp [sub, self_mem_sub])
      have hψ : ψ ∈ W := hWsub _ hm1W ψ (by simp [sub, self_mem_sub])
      have hθ : θ ∈ W := hWsub _ hm2W θ (by simp [sub, self_mem_sub])
      have hχ : χ ∈ W := hWsub _ hm2W χ (by simp [sub, self_mem_sub])
      have hB : ∀ z ∈ boxes Γ, z ∈ W := fun z hz => hΓ z (mem_boxes.mp hz).1
      have hKW : ∀ z ∈ keepNot U (boxes Γ), z ∈ W := fun z hz => hB z (keepNot_sub hz)
      have i1 := ih1 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hφ
        · exact hKW z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hθ
        · cases hz)
      have i2 := ih2 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · exact hKW z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · cases hz)
      have i3 := ih3 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · exact hKW z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · cases hz)
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_mon (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.ob φ ψ, mem_canon.mpr ⟨hm1W, h1⟩, ?_⟩
      refine List.any_eq_true.mpr ⟨Formula.ob θ χ, mem_canon.mpr ⟨hm2W, h2⟩, ?_⟩
      simp only [monC3, Bool.and_eq_true, canon_canon, canon_cons_keepNot_boxes_canon]
      exact ⟨⟨i1, i2⟩, i3⟩
  | @d1 U k Γ Δ φ ψ h1 h0 ih0 =>
      intro hU hΓ hΔ
      have hm1W : Formula.ob φ ψ ∈ W := hΓ _ h1
      have hφ : φ ∈ W := hWsub _ hm1W φ (by simp [sub, self_mem_sub])
      have hB : ∀ z ∈ boxes Γ, z ∈ W := fun z hz => hΓ z (mem_boxes.mp hz).1
      have i0 := ih0 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hφ
        · exact hB z (keepNot_sub hz)) (fun _ hz => by cases hz)
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_d1 (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.ob φ ψ, mem_canon.mpr ⟨hm1W, h1⟩, ?_⟩
      simp only [d1C3, canon_canon, canon_cons_keepNot_boxes_canon]
      exact i0
  | @d2 U k Γ Δ φ ψ θ χ h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      intro hU hΓ hΔ
      have hm1W : Formula.ob φ ψ ∈ W := hΓ _ h1
      have hm2W : Formula.ob θ χ ∈ W := hΓ _ h2
      have hφ : φ ∈ W := hWsub _ hm1W φ (by simp [sub, self_mem_sub])
      have hψ : ψ ∈ W := hWsub _ hm1W ψ (by simp [sub, self_mem_sub])
      have hθ : θ ∈ W := hWsub _ hm2W θ (by simp [sub, self_mem_sub])
      have hχ : χ ∈ W := hWsub _ hm2W χ (by simp [sub, self_mem_sub])
      have hB : ∀ z ∈ boxes Γ, z ∈ W := fun z hz => hΓ z (mem_boxes.mp hz).1
      have hKW : ∀ z ∈ keepNot U (boxes Γ), z ∈ W := fun z hz => hB z (keepNot_sub hz)
      have i0 := ih0 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hφ
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hθ
        · exact hKW z hz) (fun _ hz => by cases hz)
      have i1 := ih1 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · exact hKW z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · cases hz)
      have i2 := ih2 hU (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hχ
        · exact hKW z hz) (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hψ
        · cases hz)
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_d2 (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨Formula.ob φ ψ, mem_canon.mpr ⟨hm1W, h1⟩, ?_⟩
      refine List.any_eq_true.mpr ⟨Formula.ob θ χ, mem_canon.mpr ⟨hm2W, h2⟩, ?_⟩
      simp only [d2C3, Bool.and_eq_true, canon_canon, canon_cons2_keepNot_boxes_canon,
        canon_cons_keepNot_boxes_canon]
      exact ⟨⟨i0, i1⟩, i2⟩
  | @cut U k Γ Δ a hA hrank h1 h2 ih1 ih2 =>
      intro hU hΓ hΔ
      have haW : a ∈ W := hWA _ hA
      have hsubA : ∀ z ∈ sub a, z ∈ W := fun z hz => hWsub _ haW z hz
      have hU' : ∀ z ∈ U ++ sub a, z ∈ W := fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hU z hz
        · exact hsubA z hz
      have i1 := ih1 hU' hΓ (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact haW
        · exact hΔ z hz)
      have i2 := ih2 hU' (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact haW
        · exact hΓ z hz) hΔ
      refine fixpoint3 A W k _ _ _ ?_
      refine rules3_cut (A := A) (W := W) (k := k) (D := iter3 A W k (bound3 W)) ?_
      refine List.any_eq_true.mpr ⟨a, hA, ?_⟩
      simp only [cutC3, Bool.and_eq_true, decide_eq_true_eq, canon_canon, canon_append_canon,
        canon_cons_canon]
      exact ⟨⟨⟨hA, hrank⟩, i1⟩, i2⟩

/-! ## 10. The decidable criterion -/

/-- **The termination theorem**: at every candidate list, alphabet, rank and
context pair the bounded recursion is a finite canonical fixpoint.  The universe
`univA U Γ Δ A` contains every formula that can ever enter a context (the inputs
and their subformulas, and the cut candidates and their subformulas), and the
recursion only ever moves to canonical (`canon`) states over it. -/
theorem branchClosedA_iff_iter3 {A U : List Formula} {k : Nat} {Γ Δ : List Formula} :
    BranchClosedA A U k Γ Δ ↔
      iter3 A (univA U Γ Δ A) k (bound3 (univA U Γ Δ A))
        (canon (univA U Γ Δ A) U, canon (univA U Γ Δ A) Γ,
          canon (univA U Γ Δ A) Δ) = true := by
  constructor
  · intro h
    have hWsub : ∀ z ∈ univA U Γ Δ A, ∀ y ∈ sub z, y ∈ univA U Γ Δ A :=
      fun z hz => univA_sub_closed hz
    exact iter3_complete hWsub (fun a ha => mem_univA_A ha) h
      (fun z hz => mem_univA_U hz) (fun z hz => mem_univA_Γ hz) (fun z hz => mem_univA_Δ hz)
  · intro h
    have hWsub : ∀ z ∈ univA U Γ Δ A, ∀ y ∈ sub z, y ∈ univA U Γ Δ A :=
      fun z hz => univA_sub_closed hz
    exact (branchClosedA_canon_iff (A := A) (W := univA U Γ Δ A) (U := U) (Γ := Γ)
      (Δ := Δ) (k := k) (fun z hz => mem_univA_U hz) (fun z hz => mem_univA_Γ hz)
      (fun z hz => mem_univA_Δ hz)).mpr
      (iter3_sound hWsub (fun a ha => mem_univA_A ha)
        (bound3 (univA U Γ Δ A)) (canon (univA U Γ Δ A) U) (canon (univA U Γ Δ A) Γ)
        (canon (univA U Γ Δ A) Δ)
        (fun z hz => (mem_canon.mp hz).1) (fun z hz => (mem_canon.mp hz).1)
        (fun z hz => (mem_canon.mp hz).1) h)

/-- **The bounded recursion is decidable at every finite cut-candidate list.**
The decision procedure runs the finite canonical fixpoint of §7; it generalizes
`branchClosedA_zero_atom_decidable` (the rank-zero atomic fragment) and the
cut-free `NoBoxOb` criterion, which are both instances of the same recursion. -/
def branchClosedA_decidable (A U : List Formula) (k : Nat) (Γ Δ : List Formula) :
    Decidable (BranchClosedA A U k Γ Δ) :=
  decidable_of_iff
    (iter3 A (univA U Γ Δ A) k (bound3 (univA U Γ Δ A))
      (canon (univA U Γ Δ A) U, canon (univA U Γ Δ A) Γ,
        canon (univA U Γ Δ A) Δ) = true)
    (branchClosedA_iff_iter3).symm

/-- The rank-zero atomic decision is the `k = 0` instance of the general
procedure. -/
def branchClosedA_zero_atom_decidable_general (A U Γ Δ : List Formula) :
    Decidable (BranchClosedA A U 0 Γ Δ) :=
  branchClosedA_decidable A U 0 Γ Δ

/-! ## 11. The sufficient decidable branch criterion -/

/-- **The unbounded closed form is decidable once a uniform finite candidate
list is available at the instance.**  This is the exact shape of the remaining
`GbMDLBranchBound` frontier: `BranchClosedA → BranchClosed` always holds, so only
the converse `hbound` must be supplied. -/
def branchClosed_decidable_of_bound {A U : List Formula} {k : Nat}
    {Γ Δ : List Formula}
    (hbound : BranchClosed U k Γ Δ ↔ BranchClosedA A U k Γ Δ) :
    Decidable (BranchClosed U k Γ Δ) := by
  haveI : Decidable (BranchClosedA A U k Γ Δ) :=
    branchClosedA_decidable A U k Γ Δ
  exact decidable_of_iff (BranchClosedA A U k Γ Δ) hbound.symm

/-- **A decidable sufficient criterion for the branch at every rank**: the
bounded witness at any finite candidate list implies the branch obligation. -/
theorem leftBranch_of_branchClosedA_decidable {A S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : BranchClosedA A (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)) :
    LeftBranch S k Γ Δ a c x y :=
  leftBranch_of_branchClosedA h

/-- **The exact branch obligation is decidable once the candidate bound is
available at its instance.**  `BranchClosedA` always implies `BranchClosed`; the
hypothesis `hbound` supplies the converse at the one instance, which is exactly
the still-missing uniform finite candidate list.  Given it, the branch is
decided by the bounded recursion. -/
def leftBranch_decidable_of_bound {A S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (hbound : BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ) →
      BranchClosedA A (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)) :
    Decidable (LeftBranch S k Γ Δ a c x y) := by
  haveI : Decidable (BranchClosedA A (branchForbidden S a c) k
      (x :: Γ) (y :: c :: Δ)) :=
    branchClosedA_decidable A (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)
  refine decidable_of_iff
    (BranchClosedA A (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)) ?_
  exact ⟨fun h => (leftBranch_iff_branchClosed).mpr (branchClosed_of_branchClosedA h),
    fun h => hbound ((leftBranch_iff_branchClosed).mp h)⟩

/-- The dual right-branch form. -/
def rightBranch_decidable_of_bound {A S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (hbound : BranchClosed (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ) →
      BranchClosedA A (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ)) :
    Decidable (RightBranch S k Γ Δ a c x y) := by
  haveI : Decidable (BranchClosedA A (branchForbidden S a c) k
      (x :: c :: Γ) (y :: Δ)) :=
    branchClosedA_decidable A (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ)
  refine decidable_of_iff
    (BranchClosedA A (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ)) ?_
  exact ⟨fun h => (rightBranch_iff_branchClosed).mpr (branchClosed_of_branchClosedA h),
    fun h => hbound ((rightBranch_iff_branchClosed).mp h)⟩

/-! ## 12. The escape: list-level context growth is unbounded -/

/-- The growing left context of the escape chain: `n` copies of `atom 1` below
the self-referential implication `atom 0 → atom 1`. -/
def growΓ (n : Nat) : List Formula :=
  List.replicate n (Formula.atom 1) ++ [Formula.imp (Formula.atom 0) (Formula.atom 1)]

theorem growΓ_succ (n : Nat) : growΓ (n + 1) = Formula.atom 1 :: growΓ n := by
  unfold growΓ
  rw [List.replicate_succ]
  rfl

theorem growΓ_length (n : Nat) : (growΓ n).length = n + 1 := by
  simp [growΓ]

theorem keepNot_nil (Γ : List Formula) : keepNot [] Γ = Γ := by
  rw [keepNot, List.filter_eq_self]
  intro z hz
  simp

/-- The premise-reachability graph of the recursion: the states the search can
enter from a root. -/
inductive Reach (A : List Formula) : List Formula → Nat → List Formula → List Formula → Prop where
  | here {U : List Formula} {k : Nat} {Γ Δ : List Formula} : Reach A U k Γ Δ
  | impL1 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {x y : Formula}
      (hm : Formula.imp x y ∈ Γ) (h : Reach A U k Γ Δ) :
      Reach A U k (keepNot U Γ) (x :: Δ)
  | impL2 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {x y : Formula}
      (hm : Formula.imp x y ∈ Γ) (h : Reach A U k Γ Δ) :
      Reach A U k (y :: keepNot U Γ) Δ
  | cut1 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {a : Formula}
      (hA : a ∈ A) (hrank : rank a ≤ k) (h : Reach A U k Γ Δ) :
      Reach A (U ++ sub a) k Γ (a :: Δ)
  | cut2 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {a : Formula}
      (hA : a ∈ A) (hrank : rank a ≤ k) (h : Reach A U k Γ Δ) :
      Reach A (U ++ sub a) k (a :: Γ) Δ

/-- **An infinite family of reachable states**: the `→L` premise copies `atom 1`
into the left context at every round, and `keepNot []` removes nothing. -/
theorem reach_grow (n : Nat) : Reach ([] : List Formula) [] 0 (growΓ n) [] := by
  induction n with
  | zero => exact .here
  | succ n ih =>
      have hm : Formula.imp (Formula.atom 0) (Formula.atom 1) ∈ growΓ n :=
        List.mem_append_right _ List.mem_cons_self
      have h := Reach.impL2 (A := []) (U := []) (k := 0) (Γ := growΓ n) (Δ := [])
        (x := Formula.atom 0) (y := Formula.atom 1) hm ih
      rw [keepNot_nil, ← growΓ_succ] at h
      exact h

/-- The context `x :: Δ` produced by `→L` is not the canonical tail of `Δ` as
soon as `x` is not already there: the constructor premise is not a `keepNot`
image of the parent context. -/
theorem cons_not_keepNot_self {U Δ : List Formula} {x : Formula} (hxΔ : x ∉ Δ) :
    x :: Δ ≠ keepNot U Δ := by
  intro h
  have hx : x ∈ keepNot U Δ := by rw [← h]; exact List.mem_cons_self
  exact hxΔ (keepNot_sub hx)

/-- **The naive finite-state claim fails**: there is no bound on the length of a
reachable context, so the search space is infinite at the level of lists.  The
measure must therefore be the set-level state space of §4. -/
theorem state_space_infinite :
    ¬ ∃ B : Nat, ∀ (U Γ Δ : List Formula) (k : Nat), Reach [] U k Γ Δ → Γ.length ≤ B := by
  rintro ⟨B, hB⟩
  have h := hB [] (growΓ (B + 1)) [] 0 (reach_grow (B + 1))
  rw [growΓ_length] at h
  omega

/-- **The repair**: every reachable state is a canonical state over the finite
universe, and every canonical state is in the explicit finite list `allTriple W`.
Together with §10 this is the termination measure actually used. -/
theorem repaired_state_space (W : List Formula) (U Γ Δ : List Formula) :
    (canon W U, canon W Γ, canon W Δ) ∈ allTriple W :=
  canon_triple_mem W U Γ Δ

/-! ## 13. Two worked instances of the procedure -/

/-- The decision procedure fires on the trivial `⊥`-left instance. -/
theorem branchClosedA_decidable_bot :
    @decide (BranchClosedA [] [] 0 [Formula.bot] [])
      (branchClosedA_decidable [] [] 0 [Formula.bot] []) = true := rfl

/-- It refutes the atom-only instance `[atom 0] ⊢ []` (no `⊥`, no shared
atom). -/
theorem branchClosedA_decidable_atom_nil :
    @decide (BranchClosedA [] [] 0 [Formula.atom 0] [])
      (branchClosedA_decidable [] [] 0 [Formula.atom 0] []) = false := rfl

/-- The procedure proves instances, not merely decides them abstractly. -/
theorem branchClosedA_bot_instance : BranchClosedA [] [] 0 [Formula.bot] [] :=
  @of_decide_eq_true (BranchClosedA [] [] 0 [Formula.bot] [])
    (branchClosedA_decidable [] [] 0 [Formula.bot] []) branchClosedA_decidable_bot

end Scripture.Vedic.GbMDLBranchTerm
