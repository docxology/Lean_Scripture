import Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/GoedelVariantHOML3possInS4.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.GoedelVariantHOML3possInS4

open Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt]

/-! ## GoedelVariantHOML3possInS4.lean
The same as GoedelVariantHOML3poss, but now in logic S4, where the proof of theorem Th3 fails. -/

/-- Signature constant `P` (an `axiom` in the original), now a class field. -/
class D_P where
  /-- Positive property -/
  P : (e → σ) → σ
export D_P (P)
variable [D_P]

/-- Premise `Ax1` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax1 : Prop where
  Ax1 (φ ψ : e → σ) : ⌊P φ ∧ᵐ P ψ →ᵐ P (φ ⬝ᵐ ψ)⌋
export Premise_Ax1 (Ax1)

@[simp, grind] def PosProps (Φ : (e → σ) → σ) : σ := ∀ᵐ φ, Φ φ →ᵐ P φ
@[simp, grind] def ConjOfPropsFrom (φ : e → σ) (Φ : (e → σ) → σ) : σ :=
  □(∀ᵐ z, φ z ↔ᵐ (∀ᵐ ψ, Φ ψ →ᵐ ψ z))
/-- Premise `Ax1Gen` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax1Gen : Prop where
  Ax1Gen (Φ : (e → σ) → σ) (φ : e → σ) :
    ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋
export Premise_Ax1Gen (Ax1Gen)

/-- Premise `Ax2a` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax2a : Prop where
  Ax2a (φ : e → σ) : ⌊P φ ∨ᵉ P ~ᵐφ⌋
export Premise_Ax2a (Ax2a)

/-- Auxiliary reformulation of `Ax2a` (Lean has no `sledgehammer`). -/
theorem Ax2a' [Premise_Ax2a] (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋ :=
  fun w => ⟨(Ax2a φ w).1.resolve_left, fun hp hq => (Ax2a φ w).2 ⟨hq, hp⟩⟩

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

/-- Necessary property inclusion (modified: φ must be non-empty) -/
@[simp, grind] def PInc (φ ψ : e → σ) : σ :=
  □((φ ≠ᵐ (fun _ : e => ⊥ᵐ)) ∧ᵐ (∀ᵐ (y : e), φ y →ᵐ ψ y))
scoped infixr:48 " ⊃ᴺ " => PInc

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := ∀ᵐ (ψ : e → σ), ψ x →ᵐ (φ ⊃ᴺ ψ)

/-- Premise `Ax2b` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax2b : Prop where
  Ax2b (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋
export Premise_Ax2b (Ax2b)

theorem Ax2b' [Premise_Ax2a] [Premise_Ax2b] (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋ :=
  fun w hn v hv => (Ax2a' φ v).2 (Ax2b ~ᵐφ w ((Ax2a' φ w).1 hn) v hv)

/-- A property exemplified by a God-like being is positive (a consequence of `Ax2a`). -/
theorem PosOfGod [Premise_Ax2a] {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((Ax2a' ψ w).1 hn) h

theorem Th1 [Premise_Ax2a] [Premise_Ax2b] (x : e) : ⌊G x →ᵐ Ess G x⌋ := by
  intro w hG ψ hψ v hv
  refine ⟨fun heq => ?_, fun y hGy => hGy ψ (Ax2b ψ w (PosOfGod hG hψ) v hv)⟩
  rw [heq] at hG; exact hG                             -- `G` is non-empty since `G x` holds

/-- Necessary existence -/
def E (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᵐ x, φ x)

/-- Premise `Ax3` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax3 : Prop where
  Ax3 : ⌊P E⌋
export Premise_Ax3 (Ax3)

theorem Th2 [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] (x : e) : ⌊G x →ᵐ □(∃ᵐ y, G y)⌋ := fun w hG => hG E (Ax3 w) G (Th1 x w hG)

/-- Premise `Ax4` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax4 : Prop where
  Ax4 (φ ψ : e → σ) : ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋
export Premise_Ax4 (Ax4)

-- Th3 : ⌊◇(∃ᵐ x, G x) →ᵐ □(∃ᵐ y, G y)⌋   -- `nitpick`: open problem
-- Left open in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊◇(∃ᵐ x, G x) →ᵐ □(∃ᵐ y, G y)⌋

end Scripture.Biblical.Theology.Notes.GoedelVariantHOML3possInS4
