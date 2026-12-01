/-!
# Layer 4 — Standpoint semantics for *syādvāda* (sevenfold predication)

Each standpoint evaluates a proposition to one of three values: true (`t`),
false (`f`), or non-assertible (`u`, *avaktavya*).  The *bhaṅga* of a
proposition across a non-empty family of standpoints is the **set of values
attained** — a non-empty subset of `{t, f, u}`, hence one of exactly
`2³ − 1 = 7` predications (*saptabhaṅgī*).  *Syāt* ("from some standpoint") is a
standpoint-indexed possibility operator `◇_S`.

Results (cf. Ganeri 2002; Priest 2008; Schang 2013):

* `bhanga_total` / `bhanga_surjective`: every non-empty family yields exactly one
  of the seven, and all seven occur;
* `seven`: there are exactly seven non-empty value patterns;
* `not_compositional`: the *bhaṅga* of a conjunction is **not** a function of
  the *bhaṅga*s of its conjuncts — compounds must be evaluated standpoint by
  standpoint, which is why a seven-valued truth table cannot replace the
  standpoint semantics;
* `syat_nontrivial`: *syāt* is not "anything goes" — some propositions are
  not true from any standpoint in a family, and no standpoint is inconsistent.

Layer: **L4** (logic engine; no premises, no custom axioms).
-/

namespace Scripture.Core.Logic.Syadvada

inductive V3 | t | f | u
  deriving DecidableEq, Repr

/-- The seven predications. -/
inductive Saptabhangi
  | asti            -- {t}
  | nasti           -- {f}
  | astiNasti       -- {t, f}
  | avaktavya       -- {u}
  | astiAvaktavya   -- {t, u}
  | nastiAvaktavya  -- {f, u}
  | allThree        -- {t, f, u}
  deriving DecidableEq, Repr

/-- Value pattern `(t attained?, f attained?, u attained?)`. -/
def Saptabhangi.bits : Saptabhangi → Bool × Bool × Bool
  | .asti => (true, false, false) | .nasti => (false, true, false)
  | .astiNasti => (true, true, false) | .avaktavya => (false, false, true)
  | .astiAvaktavya => (true, false, true) | .nastiAvaktavya => (false, true, true)
  | .allThree => (true, true, true)

def ofBits : Bool × Bool × Bool → Option Saptabhangi
  | (true, false, false) => some .asti | (false, true, false) => some .nasti
  | (true, true, false) => some .astiNasti | (false, false, true) => some .avaktavya
  | (true, false, true) => some .astiAvaktavya | (false, true, true) => some .nastiAvaktavya
  | (true, true, true) => some .allThree | (false, false, false) => none

def all : List Saptabhangi :=
  [.asti, .nasti, .astiNasti, .avaktavya, .astiAvaktavya, .nastiAvaktavya, .allThree]

/-- **Exactly seven.** The predications correspond one-to-one with the non-empty patterns. -/
theorem seven : all.length = 7 ∧ (∀ c : Saptabhangi, ofBits c.bits = some c) ∧
    (∀ x y z : Bool, (x || y || z) = true → (ofBits (x, y, z)).isSome = true) := by
  refine ⟨rfl, fun c => by cases c <;> rfl, ?_⟩
  decide

variable {σ : Type}

/-- Values attained over a standpoint family. -/
def pattern (S : List σ) (val : σ → V3) : Bool × Bool × Bool :=
  (S.any (val · == .t), S.any (val · == .f), S.any (val · == .u))

def bhanga (S : List σ) (val : σ → V3) : Option Saptabhangi := ofBits (pattern S val)

theorem bhanga_total (S : List σ) (val : σ → V3) (hS : S ≠ []) : (bhanga S val).isSome = true := by
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil S hS
  unfold bhanga pattern
  have : S.any (val · == .t) = true ∨ S.any (val · == .f) = true ∨ S.any (val · == .u) = true := by
    cases h : val s
    · exact Or.inl (List.any_eq_true.mpr ⟨s, hs, by simp [h]⟩)
    · exact Or.inr (Or.inl (List.any_eq_true.mpr ⟨s, hs, by simp [h]⟩))
    · exact Or.inr (Or.inr (List.any_eq_true.mpr ⟨s, hs, by simp [h]⟩))
  revert this
  generalize S.any (val · == .t) = x; generalize S.any (val · == .f) = y
  generalize S.any (val · == .u) = z
  revert x y z; decide

/-- A three-standpoint family realizing a pattern. -/
def witness : Saptabhangi → (Fin 3 → V3)
  | .asti => fun _ => .t
  | .nasti => fun _ => .f
  | .avaktavya => fun _ => .u
  | .astiNasti => fun i => if i.val = 0 then .t else .f
  | .astiAvaktavya => fun i => if i.val = 0 then .t else .u
  | .nastiAvaktavya => fun i => if i.val = 0 then .f else .u
  | .allThree => fun i => if i.val = 0 then .t else if i.val = 1 then .f else .u

/-- **All seven occur.** -/
theorem bhanga_surjective (c : Saptabhangi) : bhanga (List.finRange 3) (witness c) = some c := by
  cases c <;> decide

/-- Strong-Kleene conjunction per standpoint (`u` as the middle value). -/
def V3.conj : V3 → V3 → V3
  | .f, _ => .f | _, .f => .f
  | .t, .t => .t
  | _, _ => .u

def two : List (Fin 2) := List.finRange 2
def tf : Fin 2 → V3 := fun i => if i.val = 0 then .t else .f
def ft : Fin 2 → V3 := fun i => if i.val = 0 then .f else .t

/-- **Non-compositionality.** Same component *bhaṅga*s, different compound *bhaṅga*. -/
theorem not_compositional :
    bhanga two tf = bhanga two tf ∧ bhanga two tf = bhanga two ft ∧
    bhanga two (fun i => (tf i).conj (tf i)) = some .astiNasti ∧
    bhanga two (fun i => (tf i).conj (ft i)) = some .nasti := by decide

/-- *Syāt asti*: true from some standpoint (the possibility operator `◇_S`). -/
def syatAsti (S : List σ) (val : σ → V3) : Prop := ∃ s ∈ S, val s = .t

/-- **Not trivial relativism.** A proposition false from every standpoint is not
"arguably true", and no standpoint asserts both truth and falsity. -/
theorem syat_nontrivial :
    ¬ syatAsti (List.finRange 3) (fun _ => V3.f) ∧
    ∀ (val : σ → V3) (s : σ), ¬ (val s = .t ∧ val s = .f) := by
  refine ⟨?_, fun val s h => ?_⟩
  · rintro ⟨s, _, h⟩; cases h
  · rw [h.1] at h; exact V3.noConfusion h.2

end Scripture.Core.Logic.Syadvada
