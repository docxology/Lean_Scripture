import Notes.HOMLinHOL
/-! ## ModalFilter.lean (Figure 5 of [J75])
Set filter and ultrafilter formalized for our modal logic setting. -/

@[simp, grind] def Element (φ : τ) (S : τ → σ) : σ := S φ
@[simp, grind] def EmptySet : τ := fun _ => ⊥ᵐ
@[simp, grind] def UniversalSet : τ := fun _ => ⊤ᵐ
@[simp, grind] def Subset (φ ψ : τ) : σ := ∀ᵐ x, (φ x) →ᵐ (ψ x)
@[simp, grind] def SubsetE (φ ψ : τ) : σ := ∀ᴱ x, (φ x) →ᵐ (ψ x)
@[simp, grind] def Intersection (φ ψ : τ) : τ := fun x => (φ x) ∧ᵐ (ψ x)
@[simp, grind] def Inverse (ψ : τ) : τ := fun x => ¬ᵐ(ψ x)

infix:90 " ∈ᵐ " => Element
notation:max "∅ᵐ" => EmptySet
notation:max "Uᵐ" => UniversalSet
infix:80 " ⊆ᵐ " => Subset
infix:80 " ⊆ᴱ " => SubsetE
infix:91 " ⊓ᵐ " => Intersection
prefix:max "⁻" => Inverse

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
