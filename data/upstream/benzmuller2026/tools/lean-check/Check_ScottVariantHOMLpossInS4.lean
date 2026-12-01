import Notes.ScottVariantHOMLpossInS4
set_option linter.unusedVariables false

example : (∀ (φ : e → σ), ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋) = (∀ (φ : e → σ), ⌊((¬ᵐ(P φ)) ↔ᵐ (P (~ᵐφ)))⌋) := by with_reducible rfl  -- A1
example : (∀ (φ ψ : e → σ), ⌊P φ ∧ᵐ □(∀ᵐ y, φ y →ᵐ ψ y) →ᵐ P ψ⌋) = (∀ (φ ψ : e → σ), ⌊(((P φ) ∧ᵐ (□(∀ᵐ b1, ((φ b1) →ᵐ (ψ b1))))) →ᵐ (P ψ))⌋) := by with_reducible rfl  -- A2
example : (⌊P G⌋) = (⌊(P G)⌋) := by with_reducible rfl  -- A3
example : (∀ (φ : e → σ), ⌊P φ →ᵐ □ P φ⌋) = (∀ (φ : e → σ), ⌊((P φ) →ᵐ (□(P φ)))⌋) := by with_reducible rfl  -- A4
example : (⌊P NE⌋) = (⌊(P NE)⌋) := by with_reducible rfl  -- A5
example : (⌊◇(∃ᵐ x, G x)⌋) = (⌊(◇(∃ᵐ b1, (G b1)))⌋) := by with_reducible rfl  -- Coro
example : (∀ (φ : σ), ⌊φ →ᵐ □φ⌋) = (∀ (φ : σ), ⌊(φ →ᵐ (□φ))⌋) := by with_reducible rfl  -- MC
example : (∀ (φ : e → σ), ⌊P φ →ᵐ ◇(∃ᵐ x, φ x)⌋) = (∀ (φ : e → σ), ⌊((P φ) →ᵐ (◇(∃ᵐ b1, (φ b1))))⌋) := by with_reducible rfl  -- T1
example : (∀ (x : e), ⌊G x →ᵐ Ess G x⌋) = (∀ (x : e), ⌊((G x) →ᵐ ((Ess G) x))⌋) := by with_reducible rfl  -- T2
example : (⌊□(∃ᵐ x, G x)⌋) = (⌊(□(∃ᵐ b1, (G b1)))⌋) := by with_reducible rfl  -- T3
