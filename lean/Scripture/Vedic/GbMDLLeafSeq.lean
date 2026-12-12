import Scripture.Vedic.GbMDLStripeSeven

/-!
# Layer 3 — GbMDL: identity completeness for atomic leaf sequents, and the
`HardShape` split decided exactly on the atom-only fragment

`GbMDLStripeSeven` decided the `HardShape` split only at the *shape* level:
`hardShape_settled_iff` is the general cut-node criterion (closed conclusion or a
settled relocation target), so deciding a given member was left to "the leaf
reconstruction, i.e. whether the leaf sequents (`p ⊢ y` and `z ⊢ p`) have
disciplined tail-free derivations".  Its §2 also stayed inside the tail-minimal
side, leaving open whether a non-minimal tail settles — the member whose left
explicit tail is the self-exposing `[p, p → q]` was explicitly not decided.

This module supplies the missing leaf theory and closes the split on the
atom-only fragment.  Its organising object is the **explicit-tail alphabet** of a
`HardShape` cut node: `NoCopy a (SDer.sCut rfl u v)` holds exactly when `a`
occurs in no explicit tail of either premise, and a settlement must avoid
everything the cut node itself avoids.  So a reconstruction may only draw its
tails from the cut node's own tails.

## The two leaf facts

* **Identity completeness for atomic sequents** (§1).  If every formula of `Γ`
  and of `Δ` is an atom or `⊥`, then a cut-free `SDer true Γ Δ` exists exactly
  when the sequent is an initial sequent: a shared atom, or `⊥` in `Γ`
  (`atomic_cutfree_ax_or_bot`, `exists_cutfree_atomic_iff`).  On the atomic
  fragment *nothing but* the identity rule (and `⊥`-left) can fire, so a
  reconstruction whose leaves are atomic has exactly the initial leaves to work
  with.

* **The atomic leaf no-go** (§2).  No cut-free derivation concludes a sequent
  whose left context is atomic, misses `y` and `⊥`, and whose right context is
  built from `y` and `p → y` (`no_cutfree_of_atom_tail`).  The only rule that
  could fire re-fires `→R` at `p → y` and feeds itself; every other rule needs a
  principal that the contexts cannot supply.  So the frontier's `p ⊢ y` is
  genuinely a leaf; `no_cutfree_singleton_atoms` is the rigid instance and
  subsumes `GbMDLStripeSix.no_der_of_singleton_atoms`.

## The tail-alphabet criterion (§3)

`AvoidsOf u v w` says that every explicit tail of `w` avoids every formula the
cut node avoids.  A `RelocStep` transports the cut node's `NoCopyAll`
obligations, so:

* **necessary**: `settled_cutfree_avoids` — a settled cut node has a cut-free
  same-conclusion derivation obeying `AvoidsOf` (via the alphabet-general
  induction `exists_cutfree_avoids_of_settled`, which generalises
  `exists_cutfree_avoidAllBut_of_settled`);
* **sufficient**: `settled_of_cutfree_avoids` — a lighter cut-free such
  derivation settles the node (`settled_of_reduct` in the alphabet idiom).

## The decision (§4, §5)

Fix the two-principal atomic context `twoΔ n y z = [p → y, z → p]` and take a
`HardShape` member over it with atomic `Γ`.  Then (`settled_iff_tail_or_leaf`,
and on `HardShape` itself `hardShape_settled_iff_leaf`):

`Settled` holds **iff** some explicit tail of the cut node contains one of the two
principals, **or** one of the two leaf sequents `p, Γ ⊢ y` / `z, Γ ⊢ p` is
initial (`y ∈ Γ`, `z = ⊥`, or `⊥ ∈ Γ`; §4.2's `left_leaf_initial_iff`,
`right_leaf_initial_iff`).

* If a principal occurs in a tail, an explicit three-node cut-free
  reconstruction settles the node: `reconRight` (`→R` at `p → y` with tail
  `[z → p]`, then `→R` at `z → p` with empty tail, then `ax`) or `reconLeft`
  (`→R` at `z → p` with tail `[p → y]`, then `→R` at `p → y` with the *cut atom*
  `p` as tail, then `ax`).  `reconLeft` is the new construction: it settles the
  self-exposing member `[p, p → q]`, the case StripeSeven left open.
* Otherwise every tail is a copy of the cut atom, the conclusion's own context
  contains no `p`, so every tail is empty; the root of any reconstruction is
  `→R` at one of the two principals, whose immediate premise is an atomic leaf
  decided by identity completeness.

Consequently, inside this family **every non-minimal tail settles**: an element
of `Δu` other than the cut atom is one of the two principals, and the
corresponding reconstruction applies.  StripeSeven's question whether every
non-minimal tail settles — or only those exposing a re-fireable principal — is
thus answered positively on the two-principal atom-only fragment; outside it the
alphabet can contain formulas that are neither principal (see "What remains" 2).

The criterion is a **bounded search over the two explicit tails**, hence
decidable (§5.2: `tailConditionDecidable`, `settled_decidable`).

The residual side is exactly the complement (§4.4,
`leafCut_cutResidual_of_no_principal`): no principal in a tail and no initial
leaf gives a `CutResidual`.  §5 applies the decision to the named instances:

* `hard_not_settled`, `hard_cutResidual_leaf` — the tail-minimal canonical
  member over `[] ⊢ [p → q, r → p]` is a residual, rederived from the decision;
* `red_settled_leaf` — the redundant-tail member (`[p, r → p]`) is settled;
* `selfΔu`, `selfU`, `self_hardShape`, `self_settled` — the member with left
  explicit tail `[p, p → q]` is settled (the previously open case).

§6 assembles the seventh rung as `stripe_seven_leaf_exact`.

## What remains, exactly

1. **Non-atomic leaf contexts are not covered.**  The decision is proved for
   atomic `Γ` and atomic-or-`⊥` `y`, `z` (§4).  If `Γ` contains implications or
   boxes, the leaf sequents `p, Γ ⊢ y` stop being atomic, identity completeness
   says nothing, and `no_cutfree_of_atom_tail` does not apply; a structural
   characterization of the derivable leaves over richer contexts is not
   attempted here.
2. **Outside the two-principal context the alphabet can be larger.**  §4 fixes
   `Δ = [p → y, z → p]`.  With extra atomic context in `Δ`, a reconstruction may
   draw a tail from the extra context as well; `settled_cutfree_avoids` (§3) is
   the general necessary condition, but no decision is claimed for the larger
   alphabet.
3. **The unrestricted (cut-using) identity completeness is not proved.**  §1
   characterizes *cut-free* derivability of atomic sequents, which is what
   reconstructions consume; the corresponding statement for derivations that may
   use cuts is not established here (it would follow semantically, through
   `GbMDL`'s soundness/completeness, and is not needed below).
4. **Higher stripes (`k ≥ 5`) and the rank rows remain untouched**, as in
   StripeSix/StripeSeven.

**Frontier sentence.**  On the atom-only fragment the `HardShape` split is
decided exactly and structurally: a member over `[p → y, z → p]` with atomic `Γ`
is settled iff an explicit tail contains a principal or one of the two leaf
sequents is initial, so the surviving residuals are precisely the members whose
explicit tails contain no principal and whose leaf sequents are not initial, and
the remaining frontier is the same question over non-atomic leaf contexts and
larger alphabets.

## Build order

1. §0's `AtomicF`, `AtomicList` and their membership laws.
2. §1's `atomic_cutfree_ax_or_bot`, `exists_cutfree_atomic_iff`.
3. §2's `no_cutfree_of_atom_tail`, `no_cutfree_singleton_atoms`.
4. §3's `AvoidsOf`, `exists_cutfree_avoids_of_settled`, `settled_cutfree_avoids`,
   `settled_of_cutfree_avoids`.
5. §4's family: `twoΔ`, `mem_twoΔ_cases`, `leftPrem`, `rightPrem`, `leafCut`,
   their weights and `NoCopy` laws, then the reconstructions `reconRight`,
   `reconLeft`, `reconLeafLeft`, `reconLeafRight` with weights, cut counts and
   avoidance laws.
6. §4.2's leaf lemmas `left_leaf_initial_iff`, `right_leaf_initial_iff`,
   `eq_nil_of_subset_twoΔ`, then `settled_iff_tail_or_leaf`.
7. §4.4's `leafCut_cutResidual_of_no_principal`.
8. §5's instances `hard_not_settled`, `hard_cutResidual_leaf`,
   `red_settled_leaf`, `self_settled`.
9. §5.1's `alphabet_iff_noCopy`, `hardShape_settled_iff_leaf`; §5.2's
   `tailConditionDecidable`, `settled_decidable`.
10. §6's `stripe_seven_leaf_exact`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile
(`#print axioms` over all 57 declarations): every declaration uses only a subset
of `[propext, Classical.choice, Quot.sound]`; the structural and arithmetic facts
use only `propext`/`Quot.sound`, and `Classical.choice` enters only through the
classical case splits inherited from `GbMDLOpenCut` (and `Classical.byContradiction`
in `settled_cutfree_avoids`).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLLeafSeq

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

/-! ## 0. Atomic formulas and atomic contexts

`AtomicF φ` is the fragment "atoms and `⊥`", decided by pattern matching so that
every elimination is a definitional unfolding.  `AtomicList Γ` says every member
of `Γ` lies in the fragment. -/

/-- The atom-only fragment: a formula is an atom or `⊥`. -/
def AtomicF : Formula → Prop
  | Formula.atom _ => True
  | Formula.bot => True
  | Formula.imp _ _ => False
  | Formula.box _ => False
  | Formula.ob _ _ => False

@[simp] theorem atomicF_atom (n : Nat) : AtomicF (Formula.atom n) = True := rfl

@[simp] theorem atomicF_bot : AtomicF (Formula.bot) = True := rfl

@[simp] theorem atomicF_imp (x y : Formula) : AtomicF (Formula.imp x y) = False := rfl

@[simp] theorem atomicF_box (x : Formula) : AtomicF (Formula.box x) = False := rfl

@[simp] theorem atomicF_ob (x y : Formula) : AtomicF (Formula.ob x y) = False := rfl

/-- Every atomic formula is `⊥` or an atom. -/
theorem atomicF_cases {φ : Formula} (h : AtomicF φ) :
    φ = Formula.bot ∨ ∃ n, φ = Formula.atom n := by
  cases φ with
  | atom n => exact Or.inr ⟨n, rfl⟩
  | bot => exact Or.inl rfl
  | imp x y => exact absurd h (by simp [AtomicF])
  | box x => exact absurd h (by simp [AtomicF])
  | ob x y => exact absurd h (by simp [AtomicF])

/-- The fragment is exactly "`⊥` or an atom". -/
theorem atomicF_iff {φ : Formula} :
    AtomicF φ ↔ (φ = Formula.bot ∨ ∃ n, φ = Formula.atom n) := by
  constructor
  · exact atomicF_cases
  · rintro (rfl | ⟨n, rfl⟩)
    · exact trivial
    · exact trivial

/-- A list all of whose members lie in the atom-only fragment. -/
def AtomicList (Γ : List Formula) : Prop := ∀ c ∈ Γ, AtomicF c

theorem atomicList_nil : AtomicList [] := by
  intro c hc
  simp at hc

theorem atomicList_cons_iff {a : Formula} {Γ : List Formula} :
    AtomicList (a :: Γ) ↔ AtomicF a ∧ AtomicList Γ := by
  constructor
  · intro h
    exact ⟨h a List.mem_cons_self, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
  · rintro ⟨ha, h⟩ c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ha
    · exact h c hc

theorem atomicList_atom_cons_iff {n : Nat} {Γ : List Formula} :
    AtomicList (Formula.atom n :: Γ) ↔ AtomicList Γ := by
  rw [atomicList_cons_iff]
  exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-! ## 1. Identity completeness for atomic sequents

On the atomic fragment the only rules that can fire are `ax` and `botL`: every
other rule needs an implication, a box or an obligation as a principal, and none
of those is atomic.  So a cut-free derivation exists exactly when the sequent is
an initial sequent.  The cut-free form is what reconstructions consume; the
unrestricted form follows through cut nodes, whose cut formula must itself be
atomic. -/

/-- **Identity completeness, cut-free form.**  A cut-free derivation of an atomic
sequent implies that the sequent is initial: a shared atom, or `⊥` on the left. -/
theorem atomic_cutfree_ax_or_bot {Γ Δ : List Formula} (s : SDer true Γ Δ)
    (hcut : cutCount s = 0) (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    (∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ) ∨ Formula.bot ∈ Γ := by
  cases s with
  | ax hp hq => exact Or.inl ⟨_, hp, hq⟩
  | botL hb => exact Or.inr hb
  | sImpL hm hsub s1 s2 => exact absurd (hΓ _ hm) (by simp [AtomicF])
  | sImpR hm hsub s => exact absurd (hΔ _ hm) (by simp [AtomicF])
  | sFour hm hsub s => exact absurd (hΔ _ hm) (by simp [AtomicF])
  | sT hm hsub s => exact absurd (hΓ _ hm) (by simp [AtomicF])
  | sMon h1 h2 hsub s1 s2 s3 => exact absurd (hΓ _ h1) (by simp [AtomicF])
  | sD1 h1 hsub s => exact absurd (hΓ _ h1) (by simp [AtomicF])
  | sD2 h1 h2 hsub s1 s2 s3 => exact absurd (hΓ _ h1) (by simp [AtomicF])
  | sCut hc u v => rw [cutCount_sCut] at hcut; omega

/-- **Identity completeness, cut-free existential form** on atomic sequents. -/
theorem exists_cutfree_atomic_iff {Γ Δ : List Formula} (hΓ : AtomicList Γ)
    (hΔ : AtomicList Δ) :
    (∃ s : SDer true Γ Δ, cutCount s = 0) ↔
      ((∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ) ∨ Formula.bot ∈ Γ) := by
  constructor
  · rintro ⟨s, hc⟩
    exact atomic_cutfree_ax_or_bot s hc hΓ hΔ
  · rintro (⟨p, hp, hq⟩ | hb)
    · exact ⟨.ax hp hq, rfl⟩
    · exact ⟨.botL hb, rfl⟩

/-! ## 2. The atomic leaf no-go: `p → y` cannot leave its own leaf

The frontier's leaf `p ⊢ y` is not merely undecided: it is *undecidable in the
negative* for every atomic `y ≠ p`.  More generally, no cut-free derivation
concludes `Γ ⊢ y, p → y, …, p → y` when `Γ` is atomic, misses `y` and misses
`⊥`: the only rule that applies is `→R` at `p → y`, whose premise repeats the same
shape with a longer left context and no new right principal. -/

/-- **The atomic leaf no-go.**  If `Γ` is atomic, misses `y` and `⊥`, `y` is
atomic and differs from the atom `p`, and every formula of `Δ` is `y` or
`p → y`, then no cut-free derivation concludes `Γ ⊢ Δ`. -/
theorem no_cutfree_of_atom_tail {p : Nat} {y : Formula} :
    ∀ {Γ Δ : List Formula} (s : SDer true Γ Δ), cutCount s = 0 →
      AtomicList Γ → y ∉ Γ → Formula.bot ∉ Γ → AtomicF y → y ≠ Formula.atom p →
      (∀ c ∈ Δ, c = y ∨ c = Formula.imp (Formula.atom p) y) → False := by
  intro Γ Δ s
  induction s with
  | ax hp hq =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      rcases hΔ _ hq with h | h
      · exact hyl (h ▸ hp)
      · cases h
  | botL hb =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      exact hbl hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      exact absurd (hΓ _ hm) (by simp [AtomicF])
  | sImpR hm hsub s ih =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      rcases hΔ _ hm with h | h
      · rw [← h] at hy
        exact hy
      · cases h
        exact ih (by rw [cutCount_sImpR] at hcut; exact hcut)
          (atomicList_cons_iff.mpr ⟨trivial, hΓ⟩)
          (by simp [hyl, hyp]) (by simp [hbl]) hy hyp
          (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hc
            · exact Or.inl rfl
            · exact hΔ c (hsub c hc))
  | sFour hm hsub s ih =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      rcases hΔ _ hm with h | h
      · rw [← h] at hy
        exact hy
      · cases h
  | sT hm hsub s ih =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      exact absurd (hΓ _ hm) (by simp [AtomicF])
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      exact absurd (hΓ _ h1) (by simp [AtomicF])
  | sD1 h1 hsub s ih =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      exact absurd (hΓ _ h1) (by simp [AtomicF])
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      exact absurd (hΓ _ h1) (by simp [AtomicF])
  | sCut hc u v ih1 ih2 =>
      intro hcut hΓ hyl hbl hy hyp hΔ
      rw [cutCount_sCut] at hcut
      omega

/-- **The leaf `p ⊢ atom m` is not cut-free derivable** when `m ≠ n`.  This is
the frontier's `p ⊢ y` in its rigid, fully atomic form; it subsumes
`GbMDLStripeSix.no_der_of_singleton_atoms` and extends it to left contexts that
are arbitrary atomic lists. -/
theorem no_cutfree_singleton_atoms {n m : Nat} (hne : Formula.atom n ≠ Formula.atom m) :
    ¬ ∃ s : SDer true [Formula.atom n] [Formula.atom m], cutCount s = 0 := by
  rintro ⟨s, hc⟩
  refine no_cutfree_of_atom_tail (p := n) (y := Formula.atom m) s hc ?_ ?_ ?_ trivial ?_ ?_
  · intro c hc'
    rw [List.mem_singleton] at hc'
    subst hc'
    exact trivial
  · simpa [eq_comm] using hne
  · simp
  · simpa [eq_comm] using hne
  · intro c hc'
    rw [List.mem_singleton] at hc'
    subst hc'
    exact Or.inl rfl

/-! ## 3. The tail-alphabet criterion

`NoCopy a t` says that the formula `a` occurs in no explicit tail of `t`.  For a
cut node, `NoCopy a (sCut u v)` unfolds to "`a` occurs in no explicit tail of
either premise".  A `RelocStep` transports every `NoCopyAll` obligation of the cut
node to its target, so a settled cut node has *some* cut-free same-conclusion
derivation all of whose explicit tails are drawn from the cut node's own tails.
This section proves the necessary half (generalising
`exists_cutfree_avoidAllBut_of_settled` from a single avoided formula to an
arbitrary alphabet predicate) and repackages the sufficient half
(`settled_of_reduct`) in the same idiom. -/

/-- **The discipline transport**: every explicit tail of `w` avoids every formula
that the cut node's own explicit tails avoid. -/
def AvoidsOf {Γ Δ : List Formula} {n : Nat}
    (u : SDer true Γ (Formula.atom n :: Δ)) (v : SDer true (Formula.atom n :: Γ) Δ)
    (w : SDer true Γ Δ) : Prop :=
  ∀ a : Formula, NoCopy a (SDer.sCut rfl u v) → NoCopy a w

/-- **Every settled derivation obeying an alphabet discipline has a cut-free
same-conclusion descendant obeying it too, of no greater weight.**  This is
`exists_cutfree_avoidAllBut_of_settled` with the avoided set an arbitrary
predicate `B` instead of the complement of a single formula. -/
theorem exists_cutfree_avoids_of_settled {B : Formula → Prop} {Γ Δ : List Formula}
    {t : SDer true Γ Δ} (hs : Settled t) (hav : ∀ a, ¬ B a → NoCopy a t) :
    ∃ s : SDer true Γ Δ, cutCount s = 0 ∧ (∀ a, ¬ B a → NoCopy a s) ∧ weight s ≤ weight t := by
  revert hav
  induction hs with
  | ax hp hq =>
      intro _
      exact ⟨.ax hp hq, rfl, fun a _ => noCopy_ax.mpr trivial, by simp [weight]⟩
  | botL hb =>
      intro _
      exact ⟨.botL hb, rfl, fun a _ => noCopy_botL.mpr trivial, by simp [weight]⟩
  | sImpL hm hsub f1 f2 ih1 ih2 =>
      intro hav
      obtain ⟨s1, hc1, ha1, hw1⟩ := ih1 (fun a ha => ((noCopy_sImpL_iff).mp (hav a ha)).2.1)
      obtain ⟨s2, hc2, ha2, hw2⟩ := ih2 (fun a ha => ((noCopy_sImpL_iff).mp (hav a ha)).2.2)
      refine ⟨.sImpL hm hsub s1 s2, by simp [hc1, hc2], fun a ha => ?_, ?_⟩
      · rw [noCopy_sImpL_iff]
        exact ⟨((noCopy_sImpL_iff).mp (hav a ha)).1, ha1 a ha, ha2 a ha⟩
      · simp only [weight, cutCount_sImpL, ssize_sImpL] at hw1 hw2 ⊢
        omega
  | sImpR hm hsub f ih =>
      intro hav
      obtain ⟨s, hc, havs, hw⟩ := ih (fun a ha => ((noCopy_sImpR_iff).mp (hav a ha)).2)
      refine ⟨.sImpR hm hsub s, by simp [hc], fun a ha => ?_, ?_⟩
      · rw [noCopy_sImpR_iff]
        exact ⟨((noCopy_sImpR_iff).mp (hav a ha)).1, havs a ha⟩
      · simp only [weight, cutCount_sImpR, ssize_sImpR] at hw ⊢
        omega
  | sFour hm hsub f ih =>
      intro hav
      obtain ⟨s, hc, havs, hw⟩ := ih (fun a ha => ((noCopy_sFour_iff).mp (hav a ha)).2)
      refine ⟨.sFour hm hsub s, by simp [hc], fun a ha => ?_, ?_⟩
      · rw [noCopy_sFour_iff]
        exact ⟨((noCopy_sFour_iff).mp (hav a ha)).1, havs a ha⟩
      · simp only [weight, cutCount_sFour, ssize_sFour] at hw ⊢
        omega
  | sT hm hsub f ih =>
      intro hav
      obtain ⟨s, hc, havs, hw⟩ := ih (fun a ha => ((noCopy_sT_iff).mp (hav a ha)).2)
      refine ⟨.sT hm hsub s, by simp [hc], fun a ha => ?_, ?_⟩
      · rw [noCopy_sT_iff]
        exact ⟨((noCopy_sT_iff).mp (hav a ha)).1, havs a ha⟩
      · simp only [weight, cutCount_sT, ssize_sT] at hw ⊢
        omega
  | sMon h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      intro hav
      obtain ⟨s1, hc1, ha1, hw1⟩ := ih1 (fun a ha => ((noCopy_sMon_iff).mp (hav a ha)).2.1)
      obtain ⟨s2, hc2, ha2, hw2⟩ := ih2 (fun a ha => ((noCopy_sMon_iff).mp (hav a ha)).2.2.1)
      obtain ⟨s3, hc3, ha3, hw3⟩ := ih3 (fun a ha => ((noCopy_sMon_iff).mp (hav a ha)).2.2.2)
      refine ⟨.sMon h1 h2 hsub s1 s2 s3, by simp [hc1, hc2, hc3], fun a ha => ?_, ?_⟩
      · rw [noCopy_sMon_iff]
        exact ⟨((noCopy_sMon_iff).mp (hav a ha)).1, ha1 a ha, ha2 a ha, ha3 a ha⟩
      · simp only [weight, cutCount_sMon, ssize_sMon] at hw1 hw2 hw3 ⊢
        omega
  | sD1 h1 hsub f ih =>
      intro hav
      obtain ⟨s, hc, havs, hw⟩ := ih (fun a ha => ((noCopy_sD1_iff).mp (hav a ha)).2)
      refine ⟨.sD1 h1 hsub s, by simp [hc], fun a ha => ?_, ?_⟩
      · rw [noCopy_sD1_iff]
        exact ⟨((noCopy_sD1_iff).mp (hav a ha)).1, havs a ha⟩
      · simp only [weight, cutCount_sD1, ssize_sD1] at hw ⊢
        omega
  | sD2 h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      intro hav
      obtain ⟨s1, hc1, ha1, hw1⟩ := ih1 (fun a ha => ((noCopy_sD2_iff).mp (hav a ha)).2.1)
      obtain ⟨s2, hc2, ha2, hw2⟩ := ih2 (fun a ha => ((noCopy_sD2_iff).mp (hav a ha)).2.2.1)
      obtain ⟨s3, hc3, ha3, hw3⟩ := ih3 (fun a ha => ((noCopy_sD2_iff).mp (hav a ha)).2.2.2)
      refine ⟨.sD2 h1 h2 hsub s1 s2 s3, by simp [hc1, hc2, hc3], fun a ha => ?_, ?_⟩
      · rw [noCopy_sD2_iff]
        exact ⟨((noCopy_sD2_iff).mp (hav a ha)).1, ha1 a ha, ha2 a ha, ha3 a ha⟩
      · simp only [weight, cutCount_sD2, ssize_sD2] at hw1 hw2 hw3 ⊢
        omega
  | sCut_closed hc d u v =>
      intro _
      refine ⟨d.der, cutCount_discharge d, fun a _ => ?_, ?_⟩
      · exact emptyTails_noCopyAll d.der (emptyTails_discharge d) (S := [a]) a
          (List.mem_singleton_self a)
      · have h1 : weight d.der ≤ 4 := by
          have hle := ssize_discharge_le d
          simp only [weight, cutCount_discharge d]
          omega
        have h2 : 8 ≤ weight (SDer.sCut hc u v) := by
          have h3 := ssize_pos u
          have h4 := ssize_pos v
          simp only [weight, cutCount_sCut hc, ssize_sCut]
          omega
        omega
  | sCut_rebuilt hc u v R f ih =>
      intro hav
      have havR : ∀ a, ¬ B a → NoCopy a R.der := by
        intro a ha
        have hall : NoCopyAll [a] (SDer.sCut hc u v) := by
          intro c hc'
          have hca : c = a := List.mem_singleton.mp hc'
          rw [hca]
          exact hav a ha
        exact R.noCopyAll [a] hall a (List.mem_singleton_self a)
      obtain ⟨s, hc', ha', hw⟩ := ih havR
      exact ⟨s, hc', ha', by have := R.weight_lt; omega⟩

/-- **The necessary half of the tail criterion.**  A settled cut node has a
cut-free same-conclusion derivation whose explicit tails avoid everything the cut
node's own tails avoid. -/
theorem settled_cutfree_avoids {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (hs : Settled (SDer.sCut rfl u v)) :
    ∃ w : SDer true Γ Δ, cutCount w = 0 ∧ AvoidsOf u v w := by
  obtain ⟨w, hcut, hav, _⟩ :=
    exists_cutfree_avoids_of_settled
      (B := fun a => ¬ NoCopy a (SDer.sCut rfl u v)) hs
      (fun a ha => Classical.byContradiction ha)
  exact ⟨w, hcut, fun a ha => hav a (fun hn => hn ha)⟩

/-- **The sufficient half of the tail criterion**: a cut-free same-conclusion
derivation that avoids everything the cut node avoids, and is strictly lighter,
settles the node. -/
theorem settled_of_cutfree_avoids {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (w : SDer true Γ Δ) (hw : weight w < weight (SDer.sCut rfl u v))
    (hav : AvoidsOf u v w) (hcut : cutCount w = 0) :
    Settled (SDer.sCut rfl u v) :=
  settled_of_reduct w hw (fun S hS c hc => hav c (hS c hc)) hcut

/-! ## 4. The two-principal atomic family

The family fixed here is the one the seventh rung's residual lives in, with the
left context allowed to be *any* atomic list:

`twoΔ n y z = [p → y, z → p]`, `u = →R` at `p → y` with explicit tail `Δu` over
`ax`, `v = →R` at `z → p` with explicit tail `Δv` over `ax`.  The cut atom is `p`
and neither `y` nor `z` is `p`.  The three reconstructions below are the entire
positive content of the split: they ask only that the formula they use as a tail
be an explicit tail of the cut node `p → y` / `z → p`, or that a leaf close. -/

/-- The two-principal right context `[p → y, z → p]`. -/
abbrev twoΔ (n : Nat) (y z : Formula) : List Formula :=
  [Formula.imp (Formula.atom n) y, Formula.imp z (Formula.atom n)]

theorem mem_twoΔ_cases {n : Nat} {y z c : Formula} (h : c ∈ twoΔ n y z) :
    c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n) := by
  simpa [twoΔ] using h

/-- The left premise of a member over `twoΔ`: `→R` at `p → y` over the initial
leaf `p ⊢ y, p`. -/
def leftPrem (Γ : List Formula) (n : Nat) (y z : Formula) (Δu : List Formula)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu) : SDer true Γ (Formula.atom n :: twoΔ n y z) :=
  .sImpR (x := Formula.atom n) (y := y) (Δ := Formula.atom n :: twoΔ n y z)
    (Δ₁ := Δu) (by simp [twoΔ]) hsub (.ax hp hq)

/-- The right premise of a member over `twoΔ`: `→R` at `z → p` over the initial
leaf `z, p ⊢ p`. -/
def rightPrem (Γ : List Formula) (n : Nat) (y z : Formula) (Δv : List Formula)
    (hsub : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ Formula.atom n :: Δv) : SDer true (Formula.atom n :: Γ) (twoΔ n y z) :=
  .sImpR (x := z) (y := Formula.atom n) (Δ := twoΔ n y z)
    (Δ₁ := Δv) (by simp [twoΔ]) hsub (.ax hp hq)

/-- The cut node of a member over `twoΔ`. -/
abbrev leafCut (Γ : List Formula) (n : Nat) (y z : Formula) (Δu Δv : List Formula)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) : SDer true Γ (twoΔ n y z) :=
  SDer.sCut rfl (leftPrem Γ n y z Δu hsub hp hq) (rightPrem Γ n y z Δv hsub' hp' hq')

theorem leftPrem_weight (Γ : List Formula) (n : Nat) (y z : Formula) (Δu : List Formula)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu) : weight (leftPrem Γ n y z Δu hsub hp hq) = 2 := by
  simp [leftPrem, weight]

theorem rightPrem_weight (Γ : List Formula) (n : Nat) (y z : Formula) (Δv : List Formula)
    (hsub : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ Formula.atom n :: Δv) :
    weight (rightPrem Γ n y z Δv hsub hp hq) = 2 := by
  simp [rightPrem, weight]

/-- **The cut node weighs ten**, the residual floor. -/
theorem leafCut_weight (Γ : List Formula) (n : Nat) (y z : Formula) (Δu Δv : List Formula)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') = 10 := by
  rw [leafCut, weight_sCut, leftPrem_weight, rightPrem_weight]

/-- **The cut node avoids `a` exactly when `a` is in neither explicit tail.** -/
theorem leafCut_noCopy_iff (Γ : List Formula) (n : Nat) (y z : Formula) (Δu Δv : List Formula)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) (a : Formula) :
    NoCopy a (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
      a ∉ Δu ∧ a ∉ Δv := by
  rw [leafCut, noCopy_sCut_iff, leftPrem, rightPrem, noCopy_sImpR_iff, noCopy_sImpR_iff,
    noCopy_ax, noCopy_ax]
  simp

/-! ### 4.1 The reconstructions -/

/-- **The right-principal reconstruction.**  When `z → p` is an explicit tail of
the cut node, `→R` at `p → y` with that tail, then `→R` at `z → p` with empty
tail, then the initial `z, p ⊢ p`. -/
def reconRight (Γ : List Formula) (n : Nat) (y z : Formula) : SDer true Γ (twoΔ n y z) :=
  .sImpR (x := Formula.atom n) (y := y) (Δ := twoΔ n y z)
    (Δ₁ := [Formula.imp z (Formula.atom n)])
    (by simp [twoΔ])
    (by intro c hc; rw [List.mem_singleton] at hc; subst c; simp [twoΔ])
    (.sImpR (x := z) (y := Formula.atom n)
      (Δ := y :: [Formula.imp z (Formula.atom n)])
      (Δ₁ := ([] : List Formula))
      (by simp)
      (by intro c hc; simp at hc)
      (.ax (p := n) (Γ := z :: Formula.atom n :: Γ) (Δ := [Formula.atom n])
        (by simp) (by simp)))

/-- **The left-principal reconstruction.**  When `p → y` is an explicit tail of
the cut node, `→R` at `z → p` with that tail, then `→R` at `p → y` with the *cut
atom* `p` as tail (available because the cut atom is in the premise's right
context), then the initial `p, z ⊢ y, p`. -/
def reconLeft (Γ : List Formula) (n : Nat) (y z : Formula) : SDer true Γ (twoΔ n y z) :=
  .sImpR (x := z) (y := Formula.atom n) (Δ := twoΔ n y z)
    (Δ₁ := [Formula.imp (Formula.atom n) y])
    (by simp [twoΔ])
    (by intro c hc; rw [List.mem_singleton] at hc; subst c; simp [twoΔ])
    (.sImpR (x := Formula.atom n) (y := y)
      (Δ := Formula.atom n :: [Formula.imp (Formula.atom n) y])
      (Δ₁ := [Formula.atom n])
      (by simp)
      (by intro c hc; rw [List.mem_singleton] at hc; subst c; simp)
      (.ax (p := n) (Γ := Formula.atom n :: z :: Γ) (Δ := [y, Formula.atom n])
        (by simp) (by simp)))

/-- **The left leaf reconstruction**: `y` is an atom of `Γ`, so `→R` at `p → y`
with empty tail closes on the initial leaf `p, Γ ⊢ y`. -/
def reconLeafLeft (Γ : List Formula) (n : Nat) (y : Formula) (z : Formula) (m : Nat)
    (hym : y = Formula.atom m) (hmΓ : Formula.atom m ∈ Γ) :
    SDer true Γ (twoΔ n y z) :=
  .sImpR (x := Formula.atom n) (y := y) (Δ := twoΔ n y z) (Δ₁ := ([] : List Formula))
    (by simp [twoΔ]) (by intro c hc; simp at hc)
    (.ax (p := m) (Γ := Formula.atom n :: Γ) (Δ := [y])
      (List.mem_cons_of_mem _ hmΓ) (by rw [hym]; exact List.mem_singleton_self _))

/-- **The right leaf reconstruction**: `z = ⊥`, so `→R` at `⊥ → p` with empty
tail closes on `⊥`-left. -/
def reconLeafRight (Γ : List Formula) (n : Nat) (y : Formula) :
    SDer true Γ (twoΔ n y Formula.bot) :=
  .sImpR (x := Formula.bot) (y := Formula.atom n) (Δ := twoΔ n y Formula.bot)
    (Δ₁ := ([] : List Formula))
    (by simp [twoΔ]) (by intro c hc; simp at hc)
    (.botL (Γ := Formula.bot :: Γ) (Δ := [Formula.atom n]) List.mem_cons_self)

theorem reconRight_weight (Γ : List Formula) (n : Nat) (y z : Formula) :
    weight (reconRight Γ n y z) = 3 := by
  simp [reconRight, weight]

theorem reconLeft_weight (Γ : List Formula) (n : Nat) (y z : Formula) :
    weight (reconLeft Γ n y z) = 3 := by
  simp [reconLeft, weight]

theorem reconLeafLeft_weight (Γ : List Formula) (n : Nat) (y : Formula) (z : Formula)
    (m : Nat) (hym : y = Formula.atom m) (hmΓ : Formula.atom m ∈ Γ) :
    weight (reconLeafLeft Γ n y z m hym hmΓ) = 2 := by
  simp [reconLeafLeft, weight]

theorem reconLeafRight_weight (Γ : List Formula) (n : Nat) (y : Formula) :
    weight (reconLeafRight Γ n y) = 2 := by
  simp [reconLeafRight, weight]

theorem reconRight_cutCount (Γ : List Formula) (n : Nat) (y z : Formula) :
    cutCount (reconRight Γ n y z) = 0 := by
  simp [reconRight]

theorem reconLeft_cutCount (Γ : List Formula) (n : Nat) (y z : Formula) :
    cutCount (reconLeft Γ n y z) = 0 := by
  simp [reconLeft]

theorem reconLeafLeft_cutCount (Γ : List Formula) (n : Nat) (y : Formula) (z : Formula)
    (m : Nat) (hym : y = Formula.atom m) (hmΓ : Formula.atom m ∈ Γ) :
    cutCount (reconLeafLeft Γ n y z m hym hmΓ) = 0 := by
  simp [reconLeafLeft]

theorem reconLeafRight_cutCount (Γ : List Formula) (n : Nat) (y : Formula) :
    cutCount (reconLeafRight Γ n y) = 0 := by
  simp [reconLeafRight]

/-- The right-principal reconstruction's only tail is `z → p`. -/
theorem reconRight_noCopy (Γ : List Formula) (n : Nat) (y z : Formula) {a : Formula}
    (ha : a ≠ Formula.imp z (Formula.atom n)) : NoCopy a (reconRight Γ n y z) := by
  rw [reconRight, noCopy_sImpR_iff, noCopy_sImpR_iff, noCopy_ax]
  exact ⟨by simpa using ha, by simp⟩

/-- The left-principal reconstruction's tails are `p → y` and the cut atom `p`. -/
theorem reconLeft_noCopy (Γ : List Formula) (n : Nat) (y z : Formula) {a : Formula}
    (ha : a ≠ Formula.imp (Formula.atom n) y) (hb : a ≠ Formula.atom n) :
    NoCopy a (reconLeft Γ n y z) := by
  rw [reconLeft, noCopy_sImpR_iff, noCopy_sImpR_iff, noCopy_ax]
  exact ⟨by simpa using ha, by simpa using hb, by simp⟩

theorem reconLeafLeft_noCopy (Γ : List Formula) (n : Nat) (y : Formula) (z : Formula)
    (m : Nat) (hym : y = Formula.atom m) (hmΓ : Formula.atom m ∈ Γ) (a : Formula) :
    NoCopy a (reconLeafLeft Γ n y z m hym hmΓ) := by
  rw [reconLeafLeft, noCopy_sImpR_iff, noCopy_ax]
  exact ⟨by simp, by simp⟩

theorem reconLeafRight_noCopy (Γ : List Formula) (n : Nat) (y : Formula) (a : Formula) :
    NoCopy a (reconLeafRight Γ n y) := by
  rw [reconLeafRight, noCopy_sImpR_iff, noCopy_botL]
  exact ⟨by simp, by simp⟩

/-! ### 4.2 The leaf sequents, decided by identity completeness -/

/-- The left leaf sequent `p, Γ ⊢ y` is initial exactly when `y ∈ Γ` or
`⊥ ∈ Γ` (the cut atom `p` itself never helps: it is not `y` and is absent from
`Γ`). -/
theorem left_leaf_initial_iff {Γ : List Formula} {n : Nat} {y : Formula}
    (hpn : Formula.atom n ∉ Γ) (hy : AtomicF y) (hyn : y ≠ Formula.atom n) :
    ((∃ q, Formula.atom q ∈ Formula.atom n :: Γ ∧ Formula.atom q ∈ [y]) ∨
      Formula.bot ∈ Formula.atom n :: Γ) ↔ (y ∈ Γ ∨ Formula.bot ∈ Γ) := by
  constructor
  · rintro (⟨q, hq1, hq2⟩ | hb)
    · rw [List.mem_singleton] at hq2
      have hyq : y = Formula.atom q := hq2.symm
      rcases List.mem_cons.mp hq1 with h1 | h1
      · exact absurd (by rw [hyq, h1] : y = Formula.atom n) hyn
      · exact Or.inl (by rw [hyq]; exact h1)
    · rcases List.mem_cons.mp hb with h | h
      · cases h
      · exact Or.inr h
  · rintro (hyΓ | hb)
    · rcases atomicF_cases hy with hyb | ⟨m, hym⟩
      · exact Or.inr (List.mem_cons_of_mem _ (by rwa [hyb] at hyΓ))
      · refine Or.inl ⟨m, List.mem_cons_of_mem _ ?_, ?_⟩
        · rwa [hym] at hyΓ
        · rw [hym]; exact List.mem_singleton_self _
    · exact Or.inr (List.mem_cons_of_mem _ hb)

/-- The right leaf sequent `z, Γ ⊢ p` is initial exactly when `z = ⊥` or
`⊥ ∈ Γ` (a shared atom is impossible: the right context is the single atom `p`,
absent from `z` and from `Γ`). -/
theorem right_leaf_initial_iff {Γ : List Formula} {n : Nat} {z : Formula}
    (hpn : Formula.atom n ∉ Γ) (hzn : z ≠ Formula.atom n) :
    ((∃ q, Formula.atom q ∈ z :: Γ ∧ Formula.atom q ∈ [Formula.atom n]) ∨
      Formula.bot ∈ z :: Γ) ↔ (z = Formula.bot ∨ Formula.bot ∈ Γ) := by
  constructor
  · rintro (⟨q, hq1, hq2⟩ | hb)
    · rw [List.mem_singleton] at hq2
      rcases List.mem_cons.mp hq1 with h1 | h1
      · exact absurd (h1.symm.trans hq2) hzn
      · exact absurd (hq2 ▸ h1) hpn
    · rcases List.mem_cons.mp hb with h | h
      · exact Or.inl h.symm
      · exact Or.inr h
  · rintro (rfl | hb)
    · exact Or.inr List.mem_cons_self
    · exact Or.inr (List.mem_cons_of_mem _ hb)

/-- A sub-context of `[p → y, z → p]` missing both principals is empty. -/
theorem eq_nil_of_subset_twoΔ {Δ1 : List Formula} {n : Nat} {y z : Formula}
    (hsub : ∀ c ∈ Δ1, c ∈ twoΔ n y z)
    (h1 : Formula.imp (Formula.atom n) y ∉ Δ1)
    (h2 : Formula.imp z (Formula.atom n) ∉ Δ1) : Δ1 = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  rcases mem_twoΔ_cases (hsub c hc) with h | h
  · exact h1 (h ▸ hc)
  · exact h2 (h ▸ hc)

/-! ### 4.3 The complete decision -/

/-- **The complete decision.**  For a member over the two-principal context
`[p → y, z → p]` with atomic left context and atomic-or-`⊥` principals, the cut
node is settled **iff** some explicit tail contains one of the two principals
**or** one of the two leaf sequents is initial.

The forward direction is the alphabet criterion: a settled node has a cut-free
reconstruction whose tails avoid everything the node's tails avoid; if no tail
contains a principal, the reconstruction's root tail must be empty, and the
immediate premise is the atomic leaf, decided by identity completeness.  The
converse is one of the three explicit reconstructions `reconRight`, `reconLeft`,
`reconLeafLeft`/`reconLeafRight`, all of weight at most three. -/
theorem settled_iff_tail_or_leaf {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : AtomicF y) (hyn : y ≠ Formula.atom n)
    (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
      ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
          (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot)) := by
  have hpmem : Formula.atom n ∈ Δu := by
    rcases List.mem_cons.mp hq with h | h
    · exact absurd h.symm hyn
    · exact h
  constructor
  · -- the necessary direction: the alphabet criterion
    intro hs
    obtain ⟨w, hcut, hav⟩ := settled_cutfree_avoids hs
    by_cases hP : ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))
    · exact Or.inl hP
    · refine Or.inr ?_
      have hPy : NoCopy (Formula.imp (Formula.atom n) y) w := by
        refine hav _ ?_
        rw [leafCut_noCopy_iff]
        exact ⟨fun h' => hP ⟨_, Or.inl h', Or.inl rfl⟩,
          fun h' => hP ⟨_, Or.inr h', Or.inl rfl⟩⟩
      have hPz : NoCopy (Formula.imp z (Formula.atom n)) w := by
        refine hav _ ?_
        rw [leafCut_noCopy_iff]
        exact ⟨fun h' => hP ⟨_, Or.inl h', Or.inr rfl⟩,
          fun h' => hP ⟨_, Or.inr h', Or.inr rfl⟩⟩
      cases w with
      | ax hpw hqw =>
          rcases mem_twoΔ_cases hqw with h' | h' <;> cases h'
      | botL hb => exact Or.inl hb
      | sImpL hmw hsubw s1 s2 =>
          exact absurd (hΓ _ hmw) (by simp [AtomicF])
      | sFour hmw hsubw s0 =>
          rcases mem_twoΔ_cases hmw with h' | h' <;> cases h'
      | sT hmw hsubw s0 =>
          exact absurd (hΓ _ hmw) (by simp [AtomicF])
      | sMon h1 h2 hsubm s1 s2 s3 =>
          exact absurd (hΓ _ h1) (by simp [AtomicF])
      | sD1 h1 hsubm s0 =>
          exact absurd (hΓ _ h1) (by simp [AtomicF])
      | sD2 h1 h2 hsubm s1 s2 s3 =>
          exact absurd (hΓ _ h1) (by simp [AtomicF])
      | sCut hcw u' v' =>
          rw [cutCount_sCut] at hcut
          omega
      | sImpR hmw hsubw s0 =>
          rename_i Δ1 xv yv
          rcases mem_twoΔ_cases hmw with hxy | hxy
          · cases hxy
            rw [noCopy_sImpR_iff] at hPy hPz
            have hΔ1 : Δ1 = [] := eq_nil_of_subset_twoΔ hsubw hPy.1 hPz.1
            subst hΔ1
            have hleaf := atomic_cutfree_ax_or_bot s0
              (by rw [cutCount_sImpR] at hcut; exact hcut)
              (atomicList_atom_cons_iff.mpr hΓ)
              (atomicList_cons_iff.mpr ⟨hy, atomicList_nil⟩)
            rcases (left_leaf_initial_iff hpn hy hyn).mp hleaf with hyl | hbl
            · exact Or.inr (Or.inl hyl)
            · exact Or.inl hbl
          · cases hxy
            rw [noCopy_sImpR_iff] at hPy hPz
            have hΔ1 : Δ1 = [] := eq_nil_of_subset_twoΔ hsubw hPy.1 hPz.1
            subst hΔ1
            have hleaf := atomic_cutfree_ax_or_bot s0
              (by rw [cutCount_sImpR] at hcut; exact hcut)
              (atomicList_cons_iff.mpr ⟨hz, hΓ⟩)
              (atomicList_cons_iff.mpr ⟨trivial, atomicList_nil⟩)
            rcases (right_leaf_initial_iff hpn hzn).mp hleaf with hzbot' | hbl
            · exact Or.inr (Or.inr hzbot')
            · exact Or.inl hbl
  · -- the sufficient direction: the explicit reconstructions
    rintro (⟨c, hmem, hc | hc⟩ | hbl | hyl | hzbot)
    · -- the left principal `p → y` is an explicit tail
      subst hc
      refine settled_of_cutfree_avoids (w := reconLeft Γ n y z) ?_ ?_
        (reconLeft_cutCount Γ n y z)
      · rw [leafCut_weight, reconLeft_weight]
        omega
      · intro a ha
        rw [leafCut_noCopy_iff] at ha
        exact reconLeft_noCopy Γ n y z
          (fun h' => by
            rcases hmem with hm | hm
            · exact ha.1 (h'.symm ▸ hm)
            · exact ha.2 (h'.symm ▸ hm))
          (fun h' => ha.1 (h'.symm ▸ hpmem))
    · -- the right principal `z → p` is an explicit tail
      subst hc
      refine settled_of_cutfree_avoids (w := reconRight Γ n y z) ?_ ?_
        (reconRight_cutCount Γ n y z)
      · rw [leafCut_weight, reconRight_weight]
        omega
      · intro a ha
        rw [leafCut_noCopy_iff] at ha
        exact reconRight_noCopy Γ n y z
          (fun h' => by
            rcases hmem with hm | hm
            · exact ha.1 (h'.symm ▸ hm)
            · exact ha.2 (h'.symm ▸ hm))
    · -- `⊥` on the left
      refine settled_of_cutfree_avoids (w := .botL hbl) ?_ ?_ (by simp)
      · rw [leafCut_weight, weight_botL]
        omega
      · intro a _
        rw [noCopy_botL]
        trivial
    · -- the left leaf closes with `y`
      rcases atomicF_cases hy with hyb | ⟨m, hym⟩
      · have hb : Formula.bot ∈ Γ := by rwa [hyb] at hyl
        refine settled_of_cutfree_avoids (w := .botL hb) ?_ ?_ (by simp)
        · rw [leafCut_weight, weight_botL]
          omega
        · intro a _
          rw [noCopy_botL]
          trivial
      · have hmΓ : Formula.atom m ∈ Γ := by rwa [hym] at hyl
        refine settled_of_cutfree_avoids (w := reconLeafLeft Γ n y z m hym hmΓ) ?_ ?_
          (reconLeafLeft_cutCount Γ n y z m hym hmΓ)
        · rw [leafCut_weight, reconLeafLeft_weight]
          omega
        · intro a _
          exact reconLeafLeft_noCopy Γ n y z m hym hmΓ a
    · -- the right leaf closes with `z = ⊥`
      subst hzbot
      refine settled_of_cutfree_avoids (w := reconLeafRight Γ n y) ?_ ?_
        (reconLeafRight_cutCount Γ n y)
      · rw [leafCut_weight, reconLeafRight_weight]
        omega
      · intro a _
        exact reconLeafRight_noCopy Γ n y a

/-! ### 4.4 The residual side: no principal in a tail and no initial leaf -/

/-- **Every tail-minimal atom-free member is a residual.**  If no explicit tail of
the cut node contains a principal and neither leaf sequent is initial, the
decision theorem rules out `Settled`, and the cut-node dichotomy turns that into
the residual shape. -/
theorem leafCut_cutResidual_of_no_principal {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : AtomicF y) (hyn : y ≠ Formula.atom n)
    (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hnoP : ¬ ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
      (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n)))
    (hnoleaf : ¬ (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot)) :
    CutResidual rfl (leftPrem Γ n y z Δu hsub hp hq) (rightPrem Γ n y z Δv hsub' hp' hq') := by
  have hns : ¬ Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    intro hs
    rcases (settled_iff_tail_or_leaf hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq').mp hs with
      h | h
    · exact hnoP h
    · exact hnoleaf h
  rcases settled_or_residual rfl (leftPrem Γ n y z Δu hsub hp hq)
    (rightPrem Γ n y z Δv hsub' hp' hq') with h | h
  · exact absurd h hns
  · exact h

/-! ## 5. The split decided on the named instances

The three instances below are the whole content of the seventh rung's split:
the canonical tail-minimal member (residual), the redundant-tail member
(settled, StripeSeven §1), and the member whose left tail exposes the *left*
principal `[p, p → q]` — the case StripeSeven left open, now settled. -/

/-- The canonical tail-minimal member over `[] ⊢ [p → q, r → p]` is not settled;
its alphabet is `{p}` and neither leaf is initial. -/
theorem hard_not_settled : ¬ Settled (SDer.sCut rfl hardU hardV) := by
  intro hs
  have hs' : Settled (leafCut hardΓ 0 (Formula.atom 1) (Formula.atom 2) [hardA] []
      hardU_hsub (by simp [hardΓ]) (by simp [hardA])
      hardV_hsub (by simp [hardA, hardΓ]) (by simp [hardA])) := hs
  have h := (settled_iff_tail_or_leaf (Γ := hardΓ) (n := 0) (y := Formula.atom 1)
    (z := Formula.atom 2) (Δu := [hardA]) (Δv := [])
    (hΓ := atomicList_nil) (hpn := by simp)
    (hy := trivial) (hyn := by decide) (hz := trivial) (hzn := by decide)
    (hsub := hardU_hsub) (hp := by simp [hardΓ]) (hq := by simp [hardA])
    (hsub' := hardV_hsub) (hp' := by simp [hardA, hardΓ]) (hq' := by simp)).mp hs'
  rcases h with hP | hleaf
  · rcases hP with ⟨c, hmem, hc | hc⟩
    · rcases hmem with hm | hm
      · rw [List.mem_singleton] at hm
        subst hm
        rcases hc with h' | h' <;> cases h'
      · simp at hm
    · rcases hmem with hm | hm
      · rw [List.mem_singleton] at hm
        subst hm
        rcases hc with h' | h' <;> cases h'
      · simp at hm
  · rcases hleaf with hb | hrest
    · simp [hardΓ] at hb
    · rcases hrest with hyl | hzbot
      · simp [hardΓ] at hyl
      · cases hzbot

/-- **The canonical instance is a residual**, rederived from the decision
theorem. -/
theorem hard_cutResidual_leaf : CutResidual rfl hardU hardV := by
  rcases settled_or_residual rfl hardU hardV with h | h
  · exact absurd h hard_not_settled
  · exact h

/-- **The redundant-tail member is settled** — rederived from the decision
theorem: its left tail contains the right principal `r → p`. -/
theorem red_settled_leaf : Settled (SDer.sCut rfl redU redV) := by
  have h := (settled_iff_tail_or_leaf (Γ := hardΓ) (n := 0) (y := Formula.atom 1)
    (z := Formula.atom 2) (Δu := redΔu) (Δv := [])
    (hΓ := atomicList_nil) (hpn := by simp)
    (hy := trivial) (hyn := by decide) (hz := trivial) (hzn := by decide)
    (hsub := redU_hsub) (hp := by simp [hardΓ]) (hq := by simp [hardA])
    (hsub' := hardV_hsub) (hp' := by simp [hardA, hardΓ]) (hq' := by simp)).mpr
    (Or.inl ⟨Formula.imp (Formula.atom 2) (Formula.atom 0), by simp [redΔu], Or.inr rfl⟩)
  exact h

/-- The left explicit tail `[p, p → q]`, which exposes the *left* principal
itself.  This is the case StripeSeven explicitly left open. -/
abbrev selfΔu : List Formula :=
  [hardA, Formula.imp (Formula.atom 0) (Formula.atom 1)]

/-- The left premise with the self-exposing tail `[p, p → q]`. -/
abbrev selfU : SDer true hardΓ (hardA :: hardΔ) :=
  leftPrem hardΓ 0 (Formula.atom 1) (Formula.atom 2) selfΔu
    (by
      intro c hc
      rw [selfΔu] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · rw [List.mem_singleton] at hc
        subst hc
        exact List.mem_cons_of_mem _ List.mem_cons_self)
    (by simp [hardΓ]) (by simp [hardA])

/-- **The self-exposing member inhabits the surviving shape.** -/
theorem self_hardShape : HardShape selfU hardV := by
  refine ⟨selfΔu, Formula.atom 1, Formula.atom 2, ([] : List Formula), ?_, by decide,
    by decide, by simp [hardΓ], by simp [hardA, hardΔ], ?_, ?_⟩
  · rw [selfΔu]
    exact List.mem_cons_self
  · exact ⟨hardU_hm, _, by simp [hardΓ], by simp [hardA], rfl⟩
  · exact ⟨hardV_hm, hardV_hsub, by simp [hardA, hardΓ], by simp [hardA], rfl⟩

/-- **The self-exposing member is settled.**  The left-principal reconstruction
`reconLeft` uses the exposed `p → q` as the outer tail and the cut atom `p` as the
inner tail: `→R` at `r → p` with tail `[p → q]`, then `→R` at `p → q` with tail
`[p]`, then the initial `p, r ⊢ q, p`. -/
theorem self_settled : Settled (SDer.sCut rfl selfU hardV) := by
  have h := (settled_iff_tail_or_leaf (Γ := hardΓ) (n := 0) (y := Formula.atom 1)
    (z := Formula.atom 2) (Δu := selfΔu) (Δv := [])
    (hΓ := atomicList_nil) (hpn := by simp)
    (hy := trivial) (hyn := by decide) (hz := trivial) (hzn := by decide)
    (hsub := (show ∀ c ∈ selfΔu, c ∈ Formula.atom 0 :: twoΔ 0 (Formula.atom 1) (Formula.atom 2) from
      by
        intro c hc
        rw [selfΔu] at hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact List.mem_cons_self
        · rw [List.mem_singleton] at hc
          subst hc
          exact List.mem_cons_of_mem _ List.mem_cons_self))
    (hp := by simp [hardΓ]) (hq := by simp [hardA])
    (hsub' := hardV_hsub) (hp' := by simp [hardA, hardΓ]) (hq' := by simp)).mpr
    (Or.inl ⟨Formula.imp (Formula.atom 0) (Formula.atom 1), by simp [selfΔu], Or.inl rfl⟩)
  exact h

/-! ### 5.1 The decision stated on `HardShape` itself -/

/-- **The alphabet condition in witness-free form**: some explicit tail contains
one of the two principals iff the cut node fails to avoid at least one of them. -/
theorem alphabet_iff_noCopy {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ↔
      (¬ NoCopy (Formula.imp (Formula.atom n) y)
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n))
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq'))) := by
  constructor
  · rintro ⟨c, hmem, rfl | rfl⟩
    · left
      intro hn
      rw [leafCut_noCopy_iff] at hn
      rcases hmem with h' | h'
      · exact hn.1 h'
      · exact hn.2 h'
    · right
      intro hn
      rw [leafCut_noCopy_iff] at hn
      rcases hmem with h' | h'
      · exact hn.1 h'
      · exact hn.2 h'
  · rintro (hn | hn)
    · have hmem : Formula.imp (Formula.atom n) y ∈ Δu ∨
          Formula.imp (Formula.atom n) y ∈ Δv := by
        by_cases h1 : Formula.imp (Formula.atom n) y ∈ Δu
        · exact Or.inl h1
        · refine Or.inr ?_
          by_cases h2 : Formula.imp (Formula.atom n) y ∈ Δv
          · exact h2
          · exact absurd ((leafCut_noCopy_iff Γ n y z Δu Δv hsub hp hq hsub' hp' hq' _).mpr
              ⟨h1, h2⟩) hn
      exact ⟨Formula.imp (Formula.atom n) y, hmem, Or.inl rfl⟩
    · have hmem : Formula.imp z (Formula.atom n) ∈ Δu ∨
          Formula.imp z (Formula.atom n) ∈ Δv := by
        by_cases h1 : Formula.imp z (Formula.atom n) ∈ Δu
        · exact Or.inl h1
        · refine Or.inr ?_
          by_cases h2 : Formula.imp z (Formula.atom n) ∈ Δv
          · exact h2
          · exact absurd ((leafCut_noCopy_iff Γ n y z Δu Δv hsub hp hq hsub' hp' hq' _).mpr
              ⟨h1, h2⟩) hn
      exact ⟨Formula.imp z (Formula.atom n), hmem, Or.inr rfl⟩

/-- **The decision, stated on `HardShape` itself.**  Every surviving-shape member
whose conclusion context is the two-principal context `[p → y, z → p]`, whose left
context is atomic and whose principals are atomic-or-`⊥`, is settled exactly when

* some explicit tail of the cut node contains one of the two principals (the
  witness-free form of "the tail alphabet is not `{p}`"), or
* one of the two leaf sequents `p, Γ ⊢ y` / `z, Γ ⊢ p` is an initial sequent
  (`y ∈ Γ`, `z = ⊥`, or `⊥ ∈ Γ`).

This is the `HardShape` form of the split the seventh rung left open. -/
theorem hardShape_settled_iff_leaf {Γ Δ : List Formula} {n : Nat} {y z : Formula}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) (hΔ : Δ = twoΔ n y z)
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : AtomicF y) (hyn : y ≠ Formula.atom n)
    (hz : AtomicF z) (hzn : z ≠ Formula.atom n) :
    Settled (SDer.sCut rfl u v) ↔
      ((¬ NoCopy (Formula.imp (Formula.atom n) y) (SDer.sCut rfl u v) ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n)) (SDer.sCut rfl u v)) ∨
        (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot)) := by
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
  subst y'
  subst z'
  have hmain := settled_iff_tail_or_leaf hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq'
  have hgoal : Settled (SDer.sCut rfl (SDer.sImpR hm hsub (SDer.ax hp hq))
        (SDer.sImpR hm' hsub' (SDer.ax hp' hq'))) ↔
      ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
          (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot)) := hmain
  have hcond : ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot)) ↔
      ((¬ NoCopy (Formula.imp (Formula.atom n) y)
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n))
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) ∨
        (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot)) := by
    rw [alphabet_iff_noCopy hsub hp hq hsub' hp' hq']
  exact hgoal.trans hcond

/-! ### 5.2 The tail condition is decidable

The criterion is a bounded search over the two explicit tails, so it is a
decision procedure, not merely a characterization: `settled_decidable` below
gives `Decidable (Settled …)` for every member of the atomic two-principal
family. -/

/-- **The tail condition is decidable**: `p → y` or `z → p` occurs in one of the
two explicit tails. -/
def tailConditionDecidable (A B : Formula) (Δu Δv : List Formula) :
    Decidable (∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧ (c = A ∨ c = B)) :=
  if hA : A ∈ Δu ∨ A ∈ Δv then
    isTrue ⟨A, hA, Or.inl rfl⟩
  else if hB : B ∈ Δu ∨ B ∈ Δv then
    isTrue ⟨B, hB, Or.inr rfl⟩
  else
    isFalse (by
      rintro ⟨c, hc, rfl | rfl⟩
      · exact hA hc
      · exact hB hc)

/-- **`Settled` is decidable on the atomic two-principal family.**  The decision
result turns settledness into the decidable tail condition together with the
decidable leaf condition `⊥ ∈ Γ ∨ y ∈ Γ ∨ z = ⊥`. -/
def settled_decidable {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : AtomicF y) (hyn : y ≠ Formula.atom n)
    (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    Decidable (Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) :=
  haveI := tailConditionDecidable (Formula.imp (Formula.atom n) y)
    (Formula.imp z (Formula.atom n)) Δu Δv
  decidable_of_iff _
    (settled_iff_tail_or_leaf hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq').symm

/-! ## 6. The seventh rung, restated as a condition on the tails -/

/-- **The seventh rung.**  The `HardShape` split is decided at the leaf:

* **identity completeness** on atomic sequents: cut-free derivability is exactly
  the initial rule (`∃ s, cutCount s = 0 ↔ shared atom ∨ ⊥ ∈ Γ`);
* **the atomic leaf no-go**: no cut-free derivation concludes `Γ ⊢ y, p → y, …,
  p → y` with `Γ` atomic missing `y` and `⊥`, so the frontier's `p ⊢ y` really is
  a leaf;
* **the alphabet criterion** (necessary form): every settled cut node has a
  cut-free same-conclusion derivation whose tails avoid everything the node's own
  tails avoid;
* **the complete decision** on the two-principal atomic family: settled iff some
  explicit tail contains `p → y` or `z → p`, or one of the leaf sequents
  `p, Γ ⊢ y` / `z, Γ ⊢ p` is initial;
* the same, **stated on `HardShape` itself** with the witness-free `NoCopy` form
  of the tail condition;
* the **residual corollary**: no principal in a tail and no initial leaf gives a
  residual;
* the three instances: the redundant-tail member is settled, the previously open
  self-exposing member `[p, p → q]` is settled, and the tail-minimal canonical
  member is a residual.

This replaces the seventh rung's derivational disjunction
(`hardShape_settled_iff`, "closed or a settled relocation target") by a
condition that reads off the *explicit tails* and the two leaf sequents. -/
theorem stripe_seven_leaf_exact :
    -- 1. identity completeness for atomic sequents
    (∀ {Γ Δ : List Formula}, AtomicList Γ → AtomicList Δ →
      ((∃ s : SDer true Γ Δ, cutCount s = 0) ↔
        ((∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ) ∨ Formula.bot ∈ Γ))) ∧
    -- 2. the atomic leaf no-go
    (∀ {p : Nat} {y : Formula} {Γ Δ : List Formula} (s : SDer true Γ Δ), cutCount s = 0 →
      AtomicList Γ → y ∉ Γ → Formula.bot ∉ Γ → AtomicF y → y ≠ Formula.atom p →
      (∀ c ∈ Δ, c = y ∨ c = Formula.imp (Formula.atom p) y) → False) ∧
    -- 3. the tail-alphabet criterion (necessary form)
    (∀ {Γ Δ : List Formula} {n : Nat} {u : SDer true Γ (Formula.atom n :: Δ)}
      {v : SDer true (Formula.atom n :: Γ) Δ}, Settled (SDer.sCut rfl u v) →
      ∃ w : SDer true Γ Δ, cutCount w = 0 ∧ AvoidsOf u v w) ∧
    -- 4. the complete decision on the explicit family
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
      (hy : AtomicF y) (hyn : y ≠ Formula.atom n)
      (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
        ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
            (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
          (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot))) ∧
    -- 5. the decision on `HardShape` itself
    (∀ {Γ Δ : List Formula} {n : Nat} {y z : Formula}
      {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ},
      HardShape u v → Δ = twoΔ n y z →
      AtomicList Γ → Formula.atom n ∉ Γ → AtomicF y → y ≠ Formula.atom n →
      AtomicF z → z ≠ Formula.atom n →
      (Settled (SDer.sCut rfl u v) ↔
        ((¬ NoCopy (Formula.imp (Formula.atom n) y) (SDer.sCut rfl u v) ∨
          ¬ NoCopy (Formula.imp z (Formula.atom n)) (SDer.sCut rfl u v)) ∨
          (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot)))) ∧
    -- 6. the residual corollary
    (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
      (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
      (hy : AtomicF y) (hyn : y ≠ Formula.atom n)
      (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
      (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
      (hp : Formula.atom n ∈ Formula.atom n :: Γ)
      (hq : Formula.atom n ∈ y :: Δu)
      (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
      (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
      (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
      (¬ ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) →
      ¬ (Formula.bot ∈ Γ ∨ y ∈ Γ ∨ z = Formula.bot) →
      CutResidual rfl (leftPrem Γ n y z Δu hsub hp hq)
        (rightPrem Γ n y z Δv hsub' hp' hq')) ∧
    -- 7. the three instances
    (HardShape redU redV ∧ Settled (SDer.sCut rfl redU redV)) ∧
    (HardShape selfU hardV ∧ Settled (SDer.sCut rfl selfU hardV)) ∧
    (HardShape hardU hardV ∧ CutResidual rfl hardU hardV) :=
  ⟨fun hΓ hΔ => exists_cutfree_atomic_iff hΓ hΔ,
    fun s hcut hΓ hyl hbl hy hyp hΔ => no_cutfree_of_atom_tail s hcut hΓ hyl hbl hy hyp hΔ,
    fun hs => settled_cutfree_avoids hs,
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      settled_iff_tail_or_leaf hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq',
    fun h hΔ hΓ hpn hy hyn hz hzn => hardShape_settled_iff_leaf h hΔ hΓ hpn hy hyn hz hzn,
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      leafCut_cutResidual_of_no_principal hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq',
    ⟨red_hardShape, red_settled_leaf⟩,
    ⟨self_hardShape, self_settled⟩,
    ⟨hard_shape, hard_cutResidual_leaf⟩⟩
