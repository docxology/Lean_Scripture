import Scripture.Core.Logic.Syadvada
import Scripture.Jain.Saptabhangi

/-!
# Layer 4 — *Nayavāda*: standpoint-indexed connectives for compound *bhaṅga*s

`Core.Logic.Syadvada.not_compositional` shows that the *bhaṅga* of a conjunction
is not a function of the *bhaṅga*s of its conjuncts.  This module locates the
missing information and says exactly when it is not missing.

* **Connectives act on standpoints, not on *bhaṅga*s.**  A proposition is a
  standpoint-indexed valuation `σ → V3` (each *naya* a standpoint); negation,
  conjunction and disjunction act standpoint by standpoint (strong Kleene).
* **Standpoint-level compositionality** (`compound_of_joint`, general for every
  binary connective): the *bhaṅga* of `p ∘ q` is a function of the **joint
  pattern** — which value *pairs* `(p s, q s)` occur at some standpoint.  The
  component *bhaṅga*s are the two projections of that pattern
  (`bhanga_eq_marg₁`, `bhanga_eq_marg₂`).
* **Unary connectives are compositional** (`neg_compositional`): the *bhaṅga*
  of `¬p` is the *bhaṅga* of `p` with `t` and `f` swapped.
* **The projection forgets** (`projection_forgets`): two families with the same
  component *bhaṅga*s but different joint patterns give different compound
  *bhaṅga*s — `not_compositional` recovered as a statement about projections.
* **Exactly when the *bhaṅga*s suffice** (`conj_determined_iff`,
  `disj_determined_iff`, decided over all 7 × 7 pairs and all 511 non-empty
  joint patterns): the compound *bhaṅga* is determined iff one component is a
  single-valued predication (*asti*, *nāsti* or *avaktavya*), or the pair is
  {*asti-avaktavya*, *nāsti-avaktavya*}.  That holds for 35 of the 49 pairs
  (`conj_determined_count`).  `determined_sound` transfers the table to every
  standpoint family of every type; `realize_*` shows every joint pattern is
  realised by a family, so the table is exact, not merely sufficient.
* General corollaries: an *asti* conjunct is neutral and a *nāsti* conjunct is
  absorbing (`conj_asti_left`, `conj_nasti_left`), for every family.

Not modelled: the doctrinal ordering of the seven *naya*s (from *naigama* to
*evaṃbhūta*, broader to narrower) as a refinement relation on standpoints;
connectives other than the strong-Kleene ones.

Layer: **L4** (logic engine; no premises, no custom axioms).
-/

namespace Scripture.Jain.Nayavada

open Scripture.Core.Logic.Syadvada

/-! ## Standpoint-indexed propositions and connectives -/

/-- A proposition evaluated at every standpoint. -/
abbrev SVal (σ : Type) := σ → V3

def V3.neg : V3 → V3 | .t => .f | .f => .t | .u => .u

/-- Strong-Kleene disjunction (De Morgan dual of `V3.conj`). -/
def V3.disj (a b : V3) : V3 := V3.neg (V3.conj (V3.neg a) (V3.neg b))

/-- Finite quantification over the three values and the seven predications
(Mathlib-free stand-ins for `Fintype` decidability). -/
instance decForallV3 (P : V3 → Prop) [DecidablePred P] : Decidable (∀ a, P a) :=
  decidable_of_iff (P .t ∧ P .f ∧ P .u)
    ⟨fun ⟨h1, h2, h3⟩ a => by cases a <;> assumption, fun h => ⟨h _, h _, h _⟩⟩

instance decForallSapta (P : Saptabhangi → Prop) [DecidablePred P] : Decidable (∀ b, P b) :=
  decidable_of_iff (P .asti ∧ P .nasti ∧ P .astiNasti ∧ P .avaktavya ∧ P .astiAvaktavya ∧
      P .nastiAvaktavya ∧ P .allThree)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ b => by cases b <;> assumption,
     fun h => ⟨h _, h _, h _, h _, h _, h _, h _⟩⟩

variable {σ : Type}

def sneg (p : SVal σ) : SVal σ := fun s => V3.neg (p s)
def sconj (p q : SVal σ) : SVal σ := fun s => V3.conj (p s) (q s)
def sdisj (p q : SVal σ) : SVal σ := fun s => V3.disj (p s) (q s)

/-! ## Joint patterns -/

def allPairs : List (V3 × V3) :=
  [(.t, .t), (.t, .f), (.t, .u), (.f, .t), (.f, .f), (.f, .u), (.u, .t), (.u, .f), (.u, .u)]

theorem mem_allPairs : ∀ ab : V3 × V3, ab ∈ allPairs := by
  rintro ⟨a, b⟩; cases a <;> cases b <;> decide

/-- Which value pairs occur at some standpoint. -/
def joint (S : List σ) (p q : SVal σ) (a b : V3) : Bool := S.any fun s => p s == a && q s == b

theorem any_comp (S : List σ) (p q : SVal σ) (f : V3 → V3 → Bool) :
    S.any (fun s => f (p s) (q s)) = allPairs.any (fun ab => joint S p q ab.1 ab.2 && f ab.1 ab.2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, joint, beq_iff_eq]
  constructor
  · rintro ⟨s, hs, hf⟩
    exact ⟨(p s, q s), mem_allPairs _, ⟨s, hs, rfl, rfl⟩, hf⟩
  · rintro ⟨⟨a, b⟩, _, ⟨s, hs, hpa, hqb⟩, hf⟩
    exact ⟨s, hs, by simp only at hpa hqb; subst hpa; subst hqb; exact hf⟩

/-- The *bhaṅga* induced by a joint pattern on a binary connective. -/
def compJ (op : V3 → V3 → V3) (J : V3 → V3 → Bool) : Option Saptabhangi :=
  ofBits (allPairs.any (fun ab => J ab.1 ab.2 && op ab.1 ab.2 == .t),
          allPairs.any (fun ab => J ab.1 ab.2 && op ab.1 ab.2 == .f),
          allPairs.any (fun ab => J ab.1 ab.2 && op ab.1 ab.2 == .u))

/-- First and second projections of a joint pattern. -/
def marg₁ (J : V3 → V3 → Bool) : Option Saptabhangi :=
  ofBits (allPairs.any (fun ab => J ab.1 ab.2 && ab.1 == .t),
          allPairs.any (fun ab => J ab.1 ab.2 && ab.1 == .f),
          allPairs.any (fun ab => J ab.1 ab.2 && ab.1 == .u))

def marg₂ (J : V3 → V3 → Bool) : Option Saptabhangi :=
  ofBits (allPairs.any (fun ab => J ab.1 ab.2 && ab.2 == .t),
          allPairs.any (fun ab => J ab.1 ab.2 && ab.2 == .f),
          allPairs.any (fun ab => J ab.1 ab.2 && ab.2 == .u))

/-- **Standpoint-level compositionality.** For every binary connective acting
standpoint by standpoint, the compound *bhaṅga* is a function of the joint pattern. -/
theorem compound_of_joint (op : V3 → V3 → V3) (S : List σ) (p q : SVal σ) :
    bhanga S (fun s => op (p s) (q s)) = compJ op (joint S p q) := by
  unfold bhanga pattern compJ
  rw [any_comp S p q (fun a b => op a b == .t), any_comp S p q (fun a b => op a b == .f),
    any_comp S p q (fun a b => op a b == .u)]

theorem bhanga_eq_marg₁ (S : List σ) (p q : SVal σ) : bhanga S p = marg₁ (joint S p q) := by
  unfold bhanga pattern marg₁
  rw [any_comp S p q (fun a _ => a == .t), any_comp S p q (fun a _ => a == .f),
    any_comp S p q (fun a _ => a == .u)]

theorem bhanga_eq_marg₂ (S : List σ) (p q : SVal σ) : bhanga S q = marg₂ (joint S p q) := by
  unfold bhanga pattern marg₂
  rw [any_comp S p q (fun _ b => b == .t), any_comp S p q (fun _ b => b == .f),
    any_comp S p q (fun _ b => b == .u)]

/-! ## Unary connectives are compositional -/

def swapTF : Saptabhangi → Saptabhangi
  | .asti => .nasti | .nasti => .asti | .astiNasti => .astiNasti | .avaktavya => .avaktavya
  | .astiAvaktavya => .nastiAvaktavya | .nastiAvaktavya => .astiAvaktavya | .allThree => .allThree

theorem neg_compositional (S : List σ) (p : SVal σ) :
    bhanga S (sneg p) = (bhanga S p).map swapTF := by
  have ht : S.any (fun s => sneg p s == .t) = S.any (fun s => p s == .f) := by
    congr 1; funext s; unfold sneg; cases p s <;> rfl
  have hf : S.any (fun s => sneg p s == .f) = S.any (fun s => p s == .t) := by
    congr 1; funext s; unfold sneg; cases p s <;> rfl
  have hu : S.any (fun s => sneg p s == .u) = S.any (fun s => p s == .u) := by
    congr 1; funext s; unfold sneg; cases p s <;> rfl
  unfold bhanga pattern
  rw [ht, hf, hu]
  generalize S.any (fun s => p s == .t) = x
  generalize S.any (fun s => p s == .f) = y
  generalize S.any (fun s => p s == .u) = z
  revert x y z; decide

/-! ## The projection forgets -/

/-- `not_compositional`, restated: equal projections, different joint patterns,
different compound *bhaṅga*s. -/
theorem projection_forgets :
    marg₁ (joint two tf tf) = marg₁ (joint two tf ft) ∧
    marg₂ (joint two tf tf) = marg₂ (joint two tf ft) ∧
    joint two tf tf .t .t = true ∧ joint two tf ft .t .t = false ∧
    compJ V3.conj (joint two tf tf) ≠ compJ V3.conj (joint two tf ft) := by decide

/-! ## Finite enumeration of joint patterns -/

def idx : V3 → Nat | .t => 0 | .f => 1 | .u => 2

/-- The joint pattern coded by a 9-bit mask. -/
def maskJ (m : Nat) (a b : V3) : Bool := m.testBit (3 * idx a + idx b)

def code (x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) : Nat :=
  (if x1 then 1 else 0) + (if x2 then 2 else 0) + (if x3 then 4 else 0) +
  (if x4 then 8 else 0) + (if x5 then 16 else 0) + (if x6 then 32 else 0) +
  (if x7 then 64 else 0) + (if x8 then 128 else 0) + (if x9 then 256 else 0)

def pick (x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool) : V3 → V3 → Bool
  | .t, .t => x1 | .t, .f => x2 | .t, .u => x3
  | .f, .t => x4 | .f, .f => x5 | .f, .u => x6
  | .u, .t => x7 | .u, .f => x8 | .u, .u => x9

/-- The mask of a joint pattern. -/
def maskOf (J : V3 → V3 → Bool) : Nat :=
  code (J .t .t) (J .t .f) (J .t .u) (J .f .t) (J .f .f) (J .f .u) (J .u .t) (J .u .f) (J .u .u)

theorem code_spec : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool, ∀ a b : V3,
    maskJ (code x1 x2 x3 x4 x5 x6 x7 x8 x9) a b = pick x1 x2 x3 x4 x5 x6 x7 x8 x9 a b := by
  decide

theorem code_lt : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : Bool, code x1 x2 x3 x4 x5 x6 x7 x8 x9 < 512 := by
  decide

theorem maskOf_spec (J : V3 → V3 → Bool) : maskJ (maskOf J) = J := by
  funext a b
  have hJ : J a b = pick (J .t .t) (J .t .f) (J .t .u) (J .f .t) (J .f .f) (J .f .u)
      (J .u .t) (J .u .f) (J .u .u) a b := by cases a <;> cases b <;> rfl
  rw [hJ]; exact code_spec _ _ _ _ _ _ _ _ _ a b

theorem maskOf_lt (J : V3 → V3 → Bool) : maskOf J < 512 := code_lt _ _ _ _ _ _ _ _ _

/-- The compound *bhaṅga*s attainable when the components have *bhaṅga*s `b₁`, `b₂`. -/
def outcomes (op : V3 → V3 → V3) (b₁ b₂ : Saptabhangi) : List (Option Saptabhangi) :=
  ((List.range 512).filter fun m => marg₁ (maskJ m) == some b₁ && marg₂ (maskJ m) == some b₂).map
    fun m => compJ op (maskJ m)

def allSame : List (Option Saptabhangi) → Bool
  | [] => false
  | o :: os => os.all (· == o)

theorem allSame_mem {l : List (Option Saptabhangi)} (h : allSame l = true) {x : Option Saptabhangi}
    (hx : x ∈ l) : some x = l.head? := by
  cases l with
  | nil => cases h
  | cons o os =>
    simp only [allSame, List.all_eq_true, beq_iff_eq] at h
    simp only [List.head?_cons, Option.some.injEq]
    cases hx with
    | head => rfl
    | tail _ hx' => exact h x hx'

/-- Whether the compound *bhaṅga* is determined by the component *bhaṅga*s. -/
def determined (op : V3 → V3 → V3) (b₁ b₂ : Saptabhangi) : Bool := allSame (outcomes op b₁ b₂)

/-- Single-valued predications: the proposition takes one value at every standpoint. -/
def single : Saptabhangi → Bool
  | .asti | .nasti | .avaktavya => true
  | _ => false

/-- The closed-form criterion. -/
def crit (b₁ b₂ : Saptabhangi) : Bool :=
  single b₁ || single b₂ ||
    (b₁ == .astiAvaktavya && b₂ == .nastiAvaktavya) || (b₁ == .nastiAvaktavya && b₂ == .astiAvaktavya)

set_option maxRecDepth 100000 in
/-- **When the *bhaṅga*s of the conjuncts suffice**, over all 7 × 7 pairs. -/
theorem conj_determined_iff : ∀ b₁ b₂ : Saptabhangi, determined V3.conj b₁ b₂ = crit b₁ b₂ := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem disj_determined_iff : ∀ b₁ b₂ : Saptabhangi, determined V3.disj b₁ b₂ = crit b₁ b₂ := by
  decide +kernel

/-- 35 of the 49 pairs determine the conjunction. -/
theorem conj_determined_count :
    ((all.flatMap fun b₁ => all.map fun b₂ => (b₁, b₂)).filter fun bb => crit bb.1 bb.2).length = 35 := by
  decide

set_option maxRecDepth 100000 in
/-- Every pair of component *bhaṅga*s is jointly realisable. -/
theorem outcomes_nonempty : ∀ b₁ b₂ : Saptabhangi, outcomes V3.conj b₁ b₂ ≠ [] := by decide +kernel

/-! ## Transfer to every standpoint family -/

theorem ofBits_fff : ofBits (false, false, false) = none := rfl

theorem joint_ne_zero (S : List σ) (p q : SVal σ) {b : Saptabhangi} (h : bhanga S p = some b) :
    maskOf (joint S p q) ≠ 0 := by
  intro h0
  have hJ : joint S p q = maskJ 0 := by rw [← h0, maskOf_spec]
  rw [bhanga_eq_marg₁ S p q, hJ] at h
  have h0' : marg₁ (maskJ 0) = none := by decide
  rw [h0'] at h; cases h

/-- **Soundness of the table for every family.** If the pair `(b₁, b₂)` is
determined, every standpoint family whose components have these *bhaṅga*s has
the tabulated compound *bhaṅga*. -/
theorem determined_sound (op : V3 → V3 → V3) (S : List σ) (p q : SVal σ) {b₁ b₂ : Saptabhangi}
    (h₁ : bhanga S p = some b₁) (h₂ : bhanga S q = some b₂) (hd : determined op b₁ b₂ = true) :
    some (bhanga S (fun s => op (p s) (q s))) = (outcomes op b₁ b₂).head? := by
  apply allSame_mem hd
  rw [compound_of_joint]
  have hm := maskOf_spec (joint S p q)
  rw [← hm]
  unfold outcomes
  refine List.mem_map.mpr ⟨maskOf (joint S p q), ?_, rfl⟩
  refine List.mem_filter.mpr ⟨List.mem_range.mpr (maskOf_lt _), ?_⟩
  rw [hm, ← bhanga_eq_marg₁ S p q, ← bhanga_eq_marg₂ S p q, h₁, h₂]
  simp

/-- The family realising a joint pattern: one standpoint per occurring pair. -/
def realize (m : Nat) : List (V3 × V3) := allPairs.filter fun ab => maskJ m ab.1 ab.2

theorem joint_realize (m : Nat) : joint (realize m) Prod.fst Prod.snd = maskJ m := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [joint, realize, List.any_eq_true, List.mem_filter, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a', b'⟩, ⟨_, h⟩, rfl, rfl⟩; exact h
  · intro h; exact ⟨(a, b), ⟨mem_allPairs _, h⟩, rfl, rfl⟩

/-- **Every joint pattern is realised**, so the table is exact: an undetermined
pair has two families with equal component *bhaṅga*s and unequal compounds. -/
theorem realize_spec (op : V3 → V3 → V3) (m : Nat) :
    bhanga (realize m) Prod.fst = marg₁ (maskJ m) ∧
    bhanga (realize m) Prod.snd = marg₂ (maskJ m) ∧
    bhanga (realize m) (fun s => op s.1 s.2) = compJ op (maskJ m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [bhanga_eq_marg₁ _ Prod.fst Prod.snd, joint_realize]
  · rw [bhanga_eq_marg₂ _ Prod.fst Prod.snd, joint_realize]
  · rw [compound_of_joint op _ Prod.fst Prod.snd, joint_realize]

/-! ## General corollaries -/

theorem conj_asti_left (S : List σ) (p q : SVal σ) (h : bhanga S p = some .asti) :
    bhanga S (sconj p q) = bhanga S q := by
  have hall : ∀ s ∈ S, p s = .t := by
    intro s hs
    unfold bhanga pattern at h
    cases hp : p s
    · rfl
    · have : S.any (fun s => p s == .f) = true := List.any_eq_true.mpr ⟨s, hs, by simp [hp]⟩
      rw [this] at h; revert h
      generalize S.any (fun s => p s == .t) = x; generalize S.any (fun s => p s == .u) = z
      revert x z; decide
    · have : S.any (fun s => p s == .u) = true := List.any_eq_true.mpr ⟨s, hs, by simp [hp]⟩
      rw [this] at h; revert h
      generalize S.any (fun s => p s == .t) = x; generalize S.any (fun s => p s == .f) = y
      revert x y; decide
  have key : ∀ v : V3, S.any (fun s => sconj p q s == v) = S.any (fun s => q s == v) := by
    intro v
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨s, hs, h'⟩
      refine ⟨s, hs, ?_⟩
      unfold sconj at h'; rw [hall s hs] at h'; rw [← h']; cases q s <;> rfl
    · rintro ⟨s, hs, h'⟩
      refine ⟨s, hs, ?_⟩
      unfold sconj; rw [hall s hs, ← h']; cases q s <;> rfl
  unfold bhanga pattern
  rw [key .t, key .f, key .u]

theorem conj_nasti_left (S : List σ) (p q : SVal σ) (h : bhanga S p = some .nasti) :
    bhanga S (sconj p q) = some .nasti := by
  have hall : ∀ s ∈ S, p s = .f := by
    intro s hs
    unfold bhanga pattern at h
    cases hp : p s
    · have : S.any (fun s => p s == .t) = true := List.any_eq_true.mpr ⟨s, hs, by simp [hp]⟩
      rw [this] at h; revert h
      generalize S.any (fun s => p s == .f) = y; generalize S.any (fun s => p s == .u) = z
      revert y z; decide
    · rfl
    · have : S.any (fun s => p s == .u) = true := List.any_eq_true.mpr ⟨s, hs, by simp [hp]⟩
      rw [this] at h; revert h
      generalize S.any (fun s => p s == .t) = x; generalize S.any (fun s => p s == .f) = y
      revert x y; decide
  have hne : S ≠ [] := by rintro rfl; cases h
  obtain ⟨s₀, hs₀⟩ := List.exists_mem_of_ne_nil S hne
  have hconj : ∀ s ∈ S, sconj p q s = .f := by
    intro s hs; unfold sconj; rw [hall s hs]; rfl
  have ht : S.any (fun s => sconj p q s == .t) = false := by
    apply Bool.eq_false_iff.mpr; intro h'
    obtain ⟨s, hs, h''⟩ := List.any_eq_true.mp h'
    rw [hconj s hs] at h''; cases h''
  have hf : S.any (fun s => sconj p q s == .f) = true :=
    List.any_eq_true.mpr ⟨s₀, hs₀, by rw [hconj s₀ hs₀]; rfl⟩
  have hu : S.any (fun s => sconj p q s == .u) = false := by
    apply Bool.eq_false_iff.mpr; intro h'
    obtain ⟨s, hs, h''⟩ := List.any_eq_true.mp h'
    rw [hconj s hs] at h''; cases h''
  unfold bhanga pattern
  rw [ht, hf, hu]; rfl

/-! ## The seven *naya*s as standpoints -/

open Scripture.Jain.Saptabhangi in
/-- Over the seven *naya*s, a compound whose conjunct is *asti* inherits the other
conjunct's *bhaṅga*, whatever the valuation. -/
theorem naya_conj_asti (p q : Naya → V3) (h : bhanga nayas p = some .asti) :
    bhanga nayas (sconj p q) = bhanga nayas q := conj_asti_left nayas p q h

end Scripture.Jain.Nayavada
