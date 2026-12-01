import Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/ScottVariantHOMLpossInS4.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.ScottVariantHOMLpossInS4

open Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt]

/-! ## ScottVariantHOMLpossInS4.lean
The same as ScottVariantHOMLposs, but now in logic S4, where `T3` and `MC` fail. -/

/-- Signature constant `P` (an `axiom` in the original), now a class field. -/
class D_P where
  /-- Positive property -/
  P : (e → σ) → σ
export D_P (P)
variable [D_P]

/-- Premise `A1` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A1 : Prop where
  A1 (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋
export Premise_A1 (A1)

/-- Premise `A2` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A2 : Prop where
  A2 (φ ψ : e → σ) : ⌊P φ ∧ᵐ □(∀ᵐ y, φ y →ᵐ ψ y) →ᵐ P ψ⌋
export Premise_A2 (A2)

theorem T1 [Premise_A1] [Premise_A2] (φ : e → σ) : ⌊P φ →ᵐ ◇(∃ᵐ x, φ x)⌋ := fun w h =>
  Classical.byContradiction fun hn =>
    (A1 φ w).2 (A2 φ ~ᵐφ w ⟨h, fun v hv y hφ _ => hn ⟨v, hv, y, hφ⟩⟩) h

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

/-- Premise `A3` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A3 : Prop where
  A3 : ⌊P G⌋
export Premise_A3 (A3)

theorem Coro [Premise_A1] [Premise_A2] [Premise_A3] : ⌊◇(∃ᵐ x, G x)⌋ := fun w => T1 G w (A3 w)

/-- Premise `A4` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A4 : Prop where
  A4 (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋
export Premise_A4 (A4)

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ □(∀ᵐ (y : e), φ y →ᵐ ψ y))

/-- A property exemplified by a God-like being is positive (a consequence of `A1`). -/
theorem PosOfGod [Premise_A1] {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((A1 ψ w).1 hn) h

theorem T2 [Premise_A1] [Premise_A4] (x : e) : ⌊G x →ᵐ Ess G x⌋ := fun w hG =>
  ⟨hG, fun ψ hψ v hv _y hGy => hGy ψ (A4 ψ w (PosOfGod hG hψ) v hv)⟩

/-- Necessary existence -/
def NE (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᵐ x, φ x)

/-- Premise `A5` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A5 : Prop where
  A5 : ⌊P NE⌋
export Premise_A5 (A5)

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)

-- T3 : ⌊□(∃ᵐ x, G x)⌋   -- `nitpick[card e=1, card i=2]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊□(∃ᵐ x, G x)⌋
-- MC : ⌊φ →ᵐ □φ⌋   -- `nitpick[card e=1, card i=2]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example (φ : σ) : Prop :=
  ⌊φ →ᵐ □φ⌋

end Scripture.Biblical.Theology.Notes.ScottVariantHOMLpossInS4
