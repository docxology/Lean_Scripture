import Notes.EvilDerivable
set_option linter.unusedVariables false

example : (∀ (φ : e → σ), ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋) = (∀ (φ : e → σ), ⌊((¬ᵐ(P φ)) ↔ᵐ (P (~ᵐφ)))⌋) := by with_reducible rfl  -- A1
example : (∀ (φ ψ : e → σ), ⌊¬ᵐ(P φ) ∧ᵐ □(∀ᴱ y, φ y →ᵐ ψ y) →ᵐ ¬ᵐ(P ψ)⌋) = (∀ (φ ψ : e → σ), ⌊(((¬ᵐ(P φ)) ∧ᵐ (□(∀ᴱ b1, ((φ b1) →ᵐ (ψ b1))))) →ᵐ (¬ᵐ(P ψ)))⌋) := by with_reducible rfl  -- A2
example : (∀ (φ : e → σ), ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋) = (∀ (φ : e → σ), ⌊((¬ᵐ(P φ)) →ᵐ (□(¬ᵐ(P φ))))⌋) := by with_reducible rfl  -- A3
example : (⌊¬ᵐ(P Evil)⌋) = (⌊(¬ᵐ(P Evil))⌋) := by with_reducible rfl  -- A4
example : (⌊¬ᵐ(P E)⌋) = (⌊(¬ᵐ(P E))⌋) := by with_reducible rfl  -- A5
example : (∀ (φ : σ), ⌊φ →ᵐ □φ⌋) = (∀ (φ : σ), ⌊(φ →ᵐ (□φ))⌋) := by with_reducible rfl  -- MC
example : (∀ (x y : e), ⌊Evil x ∧ᵐ Evil y →ᵐ x ≡ᵐ y⌋) = (∀ (x y : e), ⌊(((Evil x) ∧ᵐ (Evil y)) →ᵐ (x ≡ᵐ y))⌋) := by with_reducible rfl  -- Monoevilism
example : (⌊¬ᵐP (fun _ : e => ⊤ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x =ᵐ x)⌋) = (⌊((¬ᵐ(P (fun (b1 : e) => ⊤ᵐ))) ∧ᵐ (¬ᵐ(P (fun (b2 : e) => (b2 =ᵐ b2)))))⌋) := by with_reducible rfl  -- NegProps
example : (⌊Filter (fun φ => ¬ᵐ(P φ))⌋) = (⌊(Filter (fun b1 => (¬ᵐ(P b1))))⌋) := by with_reducible rfl  -- NisFilter
example : (⌊UFilter (fun φ => ¬ᵐ(P φ))⌋) = (⌊(UFilter (fun b1 => (¬ᵐ(P b1))))⌋) := by with_reducible rfl  -- NisUFilter
example : (⌊P (fun _ : e => ⊥ᵐ) ∧ᵐ P (fun x : e => x ≠ᵐ x)⌋) = (⌊((P (fun (b1 : e) => ⊥ᵐ)) ∧ᵐ (P (fun (b2 : e) => (b2 ≠ᵐ b2))))⌋) := by with_reducible rfl  -- PosProps
example : (∀ (φ : e → σ), ⌊¬ᵐ(P φ) →ᵐ ◇(∃ᴱ x, φ x)⌋) = (∀ (φ : e → σ), ⌊((¬ᵐ(P φ)) →ᵐ (◇(∃ᴱ b1, (φ b1))))⌋) := by with_reducible rfl  -- T1
example : (⌊◇(∃ᴱ x, Evil x)⌋) = (⌊(◇(∃ᴱ b1, (Evil b1)))⌋) := by with_reducible rfl  -- T2
example : (∀ (x : e), ⌊Evil x →ᵐ Ess Evil x⌋) = (∀ (x : e), ⌊((Evil x) →ᵐ ((Ess Evil) x))⌋) := by with_reducible rfl  -- T3
example : (⌊◇(∃ᴱ x, Evil x) →ᵐ □(∃ᴱ y, Evil y)⌋) = (⌊((◇(∃ᴱ b1, (Evil b1))) →ᵐ (□(∃ᴱ b2, (Evil b2))))⌋) := by with_reducible rfl  -- T4
example : (⌊□(∃ᴱ x, Evil x)⌋) = (⌊(□(∃ᴱ b1, (Evil b1)))⌋) := by with_reducible rfl  -- T5
example : (∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᴱ y, φ y ↔ᵐ ψ y)⌋) = (∀ (φ ψ : e → σ) (x : e), ⌊((((Ess φ) x) ∧ᵐ ((Ess ψ) x)) →ᵐ (□(∀ᴱ b1, ((φ b1) ↔ᵐ (ψ b1)))))⌋) := by with_reducible rfl  -- UniqueEss1
example : (∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋) = (∀ (φ ψ : e → σ) (x : e), ⌊((((Ess φ) x) ∧ᵐ ((Ess ψ) x)) →ᵐ (□(φ =ᵐ ψ)))⌋) := by with_reducible rfl  -- UniqueEss2
