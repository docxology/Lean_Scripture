import Notes.ScottVariantHOMLAndersonQuant
set_option linter.unusedVariables false

example : (∀ (φ : e → σ), ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋) = (∀ (φ : e → σ), ⌊((¬ᵐ(P φ)) ↔ᵐ (P (~ᵐφ)))⌋) := by with_reducible rfl  -- A1
example : (∀ (φ ψ : e → σ), ⌊P φ ∧ᵐ □(∀ᵐ y, φ y →ᵐ ψ y) →ᵐ P ψ⌋) = (∀ (φ ψ : e → σ), ⌊(((P φ) ∧ᵐ (□(∀ᵐ b1, ((φ b1) →ᵐ (ψ b1))))) →ᵐ (P ψ))⌋) := by with_reducible rfl  -- A2
example : (⌊P G⌋) = (⌊(P G)⌋) := by with_reducible rfl  -- A3
example : (∀ (φ : e → σ), ⌊P φ →ᵐ □ P φ⌋) = (∀ (φ : e → σ), ⌊((P φ) →ᵐ (□(P φ)))⌋) := by with_reducible rfl  -- A4
example : (⌊P NE⌋) = (⌊(P NE)⌋) := by with_reducible rfl  -- A5
example : (⌊◇(∃ᵐ x, G x)⌋) = (⌊(◇(∃ᵐ b1, (G b1)))⌋) := by with_reducible rfl  -- Coro
example : (∀ (φ : σ), ⌊φ →ᵐ □φ⌋) = (∀ (φ : σ), ⌊(φ →ᵐ (□φ))⌋) := by with_reducible rfl  -- MC
example : (∀ (x y : e), ⌊G x ∧ᵐ G y →ᵐ x ≡ᵐ y⌋) = (∀ (x y : e), ⌊(((G x) ∧ᵐ (G y)) →ᵐ (x ≡ᵐ y))⌋) := by with_reducible rfl  -- Monotheism
example : (⌊¬ᵐP (fun _ : e => ⊥ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x ≠ᵐ x)⌋) = (⌊((¬ᵐ(P (fun (b1 : e) => ⊥ᵐ))) ∧ᵐ (¬ᵐ(P (fun (b2 : e) => (b2 ≠ᵐ b2)))))⌋) := by with_reducible rfl  -- NegProps
example : (⌊Filter P⌋) = (⌊(Filter P)⌋) := by with_reducible rfl  -- PisFilter
example : (⌊UFilter P⌋) = (⌊(UFilter P)⌋) := by with_reducible rfl  -- PisUFilter
example : (⌊P (fun _ : e => ⊤ᵐ) ∧ᵐ P (fun x : e => x =ᵐ x)⌋) = (⌊((P (fun (b1 : e) => ⊤ᵐ)) ∧ᵐ (P (fun (b2 : e) => (b2 =ᵐ b2))))⌋) := by with_reducible rfl  -- PosProps
example : (∀ (φ : e → σ), ⌊P φ →ᵐ ◇(∃ᵐ x, φ x)⌋) = (∀ (φ : e → σ), ⌊((P φ) →ᵐ (◇(∃ᵐ b1, (φ b1))))⌋) := by with_reducible rfl  -- T1
example : (∀ (x : e), ⌊G x →ᵐ Ess G x⌋) = (∀ (x : e), ⌊((G x) →ᵐ ((Ess G) x))⌋) := by with_reducible rfl  -- T2
example : (⌊□(∃ᴱ x, G x)⌋) = (⌊(□(∃ᴱ b1, (G b1)))⌋) := by with_reducible rfl  -- T3
example : (∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᵐ y, φ y ↔ᵐ ψ y)⌋) = (∀ (φ ψ : e → σ) (x : e), ⌊((((Ess φ) x) ∧ᵐ ((Ess ψ) x)) →ᵐ (□(∀ᵐ b1, ((φ b1) ↔ᵐ (ψ b1)))))⌋) := by with_reducible rfl  -- UniqueEss1
example : (∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋) = (∀ (φ ψ : e → σ) (x : e), ⌊((((Ess φ) x) ∧ᵐ ((Ess ψ) x)) →ᵐ (□(φ =ᵐ ψ)))⌋) := by with_reducible rfl  -- UniqueEss2
example : (∀ (φ : e → σ) (x : e), ⌊Ess φ x →ᵐ □(∀ᵐ y, φ y →ᵐ y ≡ᵐ x)⌋) = (∀ (φ : e → σ) (x : e), ⌊(((Ess φ) x) →ᵐ (□(∀ᵐ b1, ((φ b1) →ᵐ (b1 ≡ᵐ x)))))⌋) := by with_reducible rfl  -- UniqueEss3
