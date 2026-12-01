import Notes.GoedelVariantHOML3AndersonQuant
set_option linter.unusedVariables false

example : (∀ (φ ψ : e → σ), ⌊P φ ∧ᵐ P ψ →ᵐ P (φ ⬝ᵐ ψ)⌋) = (∀ (φ ψ : e → σ), ⌊(((P φ) ∧ᵐ (P ψ)) →ᵐ (P (φ ⬝ᵐ ψ)))⌋) := by with_reducible rfl  -- Ax1
example : (∀ (Φ : (e → σ) → σ) (φ : e → σ), ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋) = (∀ (Φ : (e → σ) → σ) (φ : e → σ), ⌊(((PosProps Φ) ∧ᵐ ((ConjOfPropsFrom φ) Φ)) →ᵐ (P φ))⌋) := by with_reducible rfl  -- Ax1Gen
example : (∀ (φ : e → σ), ⌊P φ ∨ᵉ P ~ᵐφ⌋) = (∀ (φ : e → σ), ⌊((P φ) ∨ᵉ (P (~ᵐφ)))⌋) := by with_reducible rfl  -- Ax2a
example : (∀ (φ : e → σ), ⌊P φ →ᵐ □ P φ⌋) = (∀ (φ : e → σ), ⌊((P φ) →ᵐ (□(P φ)))⌋) := by with_reducible rfl  -- Ax2b
example : (∀ (φ : e → σ), ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋) = (∀ (φ : e → σ), ⌊((¬ᵐ(P φ)) →ᵐ (□(¬ᵐ(P φ))))⌋) := by with_reducible rfl  -- Ax2b'
example : (⌊P E⌋) = (⌊(P E)⌋) := by with_reducible rfl  -- Ax3
example : (∀ (φ ψ : e → σ), ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋) = (∀ (φ ψ : e → σ), ⌊(((P φ) ∧ᵐ (φ ⊃ᴺ ψ)) →ᵐ (P ψ))⌋) := by with_reducible rfl  -- Ax4
example : (⌊P G⌋) = (⌊(P G)⌋) := by with_reducible rfl  -- L
example : (∀ (φ : σ), ⌊φ →ᵐ □φ⌋) = (∀ (φ : σ), ⌊(φ →ᵐ (□φ))⌋) := by with_reducible rfl  -- MC
example : (∀ (x y : e), ⌊G x ∧ᵐ G y →ᵐ x ≡ᵐ y⌋) = (∀ (x y : e), ⌊(((G x) ∧ᵐ (G y)) →ᵐ (x ≡ᵐ y))⌋) := by with_reducible rfl  -- Monotheism
example : (⌊¬ᵐP (fun _ : e => ⊥ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x ≠ᵐ x)⌋) = (⌊((¬ᵐ(P (fun (b1 : e) => ⊥ᵐ))) ∧ᵐ (¬ᵐ(P (fun (b2 : e) => (b2 ≠ᵐ b2)))))⌋) := by with_reducible rfl  -- NegProps
example : (⌊Filter P⌋) = (⌊(Filter P)⌋) := by with_reducible rfl  -- PisFilter
example : (⌊UFilter P⌋) = (⌊(UFilter P)⌋) := by with_reducible rfl  -- PisUFilter
example : (⌊P (fun _ : e => ⊤ᵐ) ∧ᵐ P (fun x : e => x =ᵐ x)⌋) = (⌊((P (fun (b1 : e) => ⊤ᵐ)) ∧ᵐ (P (fun (b2 : e) => (b2 =ᵐ b2))))⌋) := by with_reducible rfl  -- PosProps'
example : (∀ (x : e), ⌊G x →ᵐ Ess G x⌋) = (∀ (x : e), ⌊((G x) →ᵐ ((Ess G) x))⌋) := by with_reducible rfl  -- Th1
example : (∀ (x : e), ⌊G x →ᵐ □(∃ᴱ y, G y)⌋) = (∀ (x : e), ⌊((G x) →ᵐ (□(∃ᴱ b1, (G b1))))⌋) := by with_reducible rfl  -- Th2
example : (⌊◇(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋) = (⌊((◇(∃ᴱ b1, (G b1))) →ᵐ (□(∃ᴱ b2, (G b2))))⌋) := by with_reducible rfl  -- Th3
example : (⌊◇(∃ᴱ x, G x)⌋) = (⌊(◇(∃ᴱ b1, (G b1)))⌋) := by with_reducible rfl  -- Th4
example : (⌊□(∃ᴱ x, G x)⌋) = (⌊(□(∃ᴱ b1, (G b1)))⌋) := by with_reducible rfl  -- Th5
example : (∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᵐ y, φ y ↔ᵐ ψ y)⌋) = (∀ (φ ψ : e → σ) (x : e), ⌊((((Ess φ) x) ∧ᵐ ((Ess ψ) x)) →ᵐ (□(∀ᵐ b1, ((φ b1) ↔ᵐ (ψ b1)))))⌋) := by with_reducible rfl  -- UniqueEss1
example : (∀ (φ ψ : e → σ) (x : e), ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋) = (∀ (φ ψ : e → σ) (x : e), ⌊((((Ess φ) x) ∧ᵐ ((Ess ψ) x)) →ᵐ (□(φ ≡ᵐ ψ)))⌋) := by with_reducible rfl  -- UniqueEss2
example : (∀ (φ : e → σ) (x : e), ⌊Ess φ x →ᵐ □(∀ᵐ y, φ y →ᵐ y ≡ᵐ x)⌋) = (∀ (φ : e → σ) (x : e), ⌊(((Ess φ) x) →ᵐ (□(∀ᵐ b1, ((φ b1) →ᵐ (b1 ≡ᵐ x)))))⌋) := by with_reducible rfl  -- UniqueEss3
