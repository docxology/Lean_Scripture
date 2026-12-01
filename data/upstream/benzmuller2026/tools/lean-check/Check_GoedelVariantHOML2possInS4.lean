import Notes.GoedelVariantHOML2possInS4
set_option linter.unusedVariables false

example : (∀ (φ ψ : e → σ), ⌊P φ ∧ᵐ P ψ →ᵐ P (φ ⬝ᵐ ψ)⌋) = (∀ (φ ψ : e → σ), ⌊(((P φ) ∧ᵐ (P ψ)) →ᵐ (P (φ ⬝ᵐ ψ)))⌋) := by with_reducible rfl  -- Ax1
example : (∀ (Φ : (e → σ) → σ) (φ : e → σ), ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋) = (∀ (Φ : (e → σ) → σ) (φ : e → σ), ⌊(((PosProps Φ) ∧ᵐ ((ConjOfPropsFrom φ) Φ)) →ᵐ (P φ))⌋) := by with_reducible rfl  -- Ax1Gen
example : (∀ (φ : e → σ), ⌊P φ ∨ᵉ P ~ᵐφ⌋) = (∀ (φ : e → σ), ⌊((P φ) ∨ᵉ (P (~ᵐφ)))⌋) := by with_reducible rfl  -- Ax2a
example : (∀ (φ : e → σ), ⌊P φ →ᵐ □ P φ⌋) = (∀ (φ : e → σ), ⌊((P φ) →ᵐ (□(P φ)))⌋) := by with_reducible rfl  -- Ax2b
example : (∀ (φ : e → σ), ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋) = (∀ (φ : e → σ), ⌊((¬ᵐ(P φ)) →ᵐ (□(¬ᵐ(P φ))))⌋) := by with_reducible rfl  -- Ax2b'
example : (⌊P E⌋) = (⌊(P E)⌋) := by with_reducible rfl  -- Ax3
example : (∀ (φ ψ : e → σ), ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋) = (∀ (φ ψ : e → σ), ⌊(((P φ) ∧ᵐ (φ ⊃ᴺ ψ)) →ᵐ (P ψ))⌋) := by with_reducible rfl  -- Ax4
example : (∀ (x : e), ⌊G x →ᵐ Ess G x⌋) = (∀ (x : e), ⌊((G x) →ᵐ ((Ess G) x))⌋) := by with_reducible rfl  -- Th1
example : (∀ (x : e), ⌊G x →ᵐ □(∃ᵐ y, G y)⌋) = (∀ (x : e), ⌊((G x) →ᵐ (□(∃ᵐ b1, (G b1))))⌋) := by with_reducible rfl  -- Th2
example : (⌊◇(∃ᵐ x, G x) →ᵐ □(∃ᵐ y, G y)⌋) = (⌊((◇(∃ᵐ b1, (G b1))) →ᵐ (□(∃ᵐ b2, (G b2))))⌋) := by with_reducible rfl  -- Th3
