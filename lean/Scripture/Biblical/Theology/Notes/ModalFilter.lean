import Scripture.Biblical.Theology.Notes.HOMLinHOL

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/ModalFilter.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.ModalFilter

open Scripture.Biblical.Theology.Notes.HOMLinHOL

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt]

/-! ## ModalFilter.lean (Figure 5 of [J75])
Set filter and ultrafilter formalized for our modal logic setting. -/

@[simp, grind] def Element (φ : τ) (S : τ → σ) : σ := S φ
@[simp, grind] def EmptySet : τ := fun _ => ⊥ᵐ
@[simp, grind] def UniversalSet : τ := fun _ => ⊤ᵐ
@[simp, grind] def Subset (φ ψ : τ) : σ := ∀ᵐ x, (φ x) →ᵐ (ψ x)
@[simp, grind] def SubsetE (φ ψ : τ) : σ := ∀ᴱ x, (φ x) →ᵐ (ψ x)
@[simp, grind] def Intersection (φ ψ : τ) : τ := fun x => (φ x) ∧ᵐ (ψ x)
@[simp, grind] def Inverse (ψ : τ) : τ := fun x => ¬ᵐ(ψ x)

scoped infix:90 " ∈ᵐ " => Element
scoped notation:max "∅ᵐ" => EmptySet
scoped notation:max "Uᵐ" => UniversalSet
scoped infix:80 " ⊆ᵐ " => Subset
scoped infix:80 " ⊆ᴱ " => SubsetE
scoped infix:91 " ⊓ᵐ " => Intersection
scoped prefix:max "⁻" => Inverse

@[simp, grind] def Filter (Φ : τ → σ) : σ :=
  Uᵐ ∈ᵐ Φ ∧ᵐ ¬ᵐ(∅ᵐ ∈ᵐ Φ) ∧ᵐ
  (∀ᵐ φ, ∀ᵐ ψ, φ ∈ᵐ Φ ∧ᵐ φ ⊆ᴱ ψ →ᵐ ψ ∈ᵐ Φ) ∧ᵐ
  (∀ᵐ φ, ∀ᵐ ψ, φ ∈ᵐ Φ ∧ᵐ ψ ∈ᵐ Φ →ᵐ φ ⊓ᵐ ψ ∈ᵐ Φ)
@[simp, grind] def UFilter (Φ : τ → σ) : σ := Filter Φ ∧ᵐ (∀ᵐ φ, φ ∈ᵐ Φ ∨ᵐ (⁻φ) ∈ᵐ Φ)
@[simp, grind] def FilterP (Φ : τ → σ) : σ :=
  Uᵐ ∈ᵐ Φ ∧ᵐ ¬ᵐ(∅ᵐ ∈ᵐ Φ) ∧ᵐ
  (∀ᵐ φ, ∀ᵐ ψ, φ ∈ᵐ Φ ∧ᵐ φ ⊆ᵐ ψ →ᵐ ψ ∈ᵐ Φ) ∧ᵐ
  (∀ᵐ φ, ∀ᵐ ψ, φ ∈ᵐ Φ ∧ᵐ ψ ∈ᵐ Φ →ᵐ φ ⊓ᵐ ψ ∈ᵐ Φ)
@[simp, grind] def UFilterP (Φ : τ → σ) : σ := FilterP Φ ∧ᵐ (∀ᵐ φ, φ ∈ᵐ Φ ∨ᵐ (⁻φ) ∈ᵐ Φ)


end Scripture.Biblical.Theology.Notes.ModalFilter
