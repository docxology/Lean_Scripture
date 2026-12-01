import Notes.TestsHOMLinS4
set_option linter.unusedVariables false
variable {α : Type} {A B C φ ψ : σ} {p q : α → σ} {P Q : e → σ} {x y z t : α}

example : (⌊(∀ᴱ x, □(P x)) →ᵐ □(∀ᴱ x, P x)⌋) = (⌊((∀ᴱ b1, (□(P b1))) →ᵐ (□(∀ᴱ b2, (P b2))))⌋) := by with_reducible rfl  -- BarcanAct
example : (⌊(∀ᵐ x, □(p x)) →ᵐ □(∀ᵐ x, p x)⌋) = (⌊((∀ᵐ b1, (□(p b1))) →ᵐ (□(∀ᵐ b2, (p b2))))⌋) := by with_reducible rfl  -- BarcanPoss
example : (⌊∃ᵐ (f : α → σ), ∀ᵐ x, (f x) ↔ᵐ A⌋) = (⌊(∃ᵐ (b1 : α → σ), (∀ᵐ b2, ((b1 b2) ↔ᵐ A)))⌋) := by with_reducible rfl  -- Comprehension1
example : (∀ {A1 : α → σ}, ⌊∃ᵐ (f : α → σ), ∀ᵐ x, (f x) ↔ᵐ (A1 x)⌋) = (∀ {A1 : α → σ}, ⌊(∃ᵐ (b1 : α → σ), (∀ᵐ b2, ((b1 b2) ↔ᵐ (A1 b2))))⌋) := by with_reducible rfl  -- Comprehension2
example : (∀ {β : Type} {A2 : α → β → σ}, ⌊∃ᵐ (f : α → β → σ), ∀ᵐ x, ∀ᵐ y, (f x y) ↔ᵐ (A2 x y)⌋) = (∀ {β : Type} {A2 : α → β → σ}, ⌊(∃ᵐ (b1 : α → β → σ), (∀ᵐ b2 b3, (((b1 b2) b3) ↔ᵐ ((A2 b2) b3))))⌋) := by with_reducible rfl  -- Comprehension3
example : (⌊□(∀ᴱ x, P x) →ᵐ (∀ᴱ x, □(P x))⌋) = (⌊((□(∀ᴱ b1, (P b1))) →ᵐ (∀ᴱ b2, (□(P b2))))⌋) := by with_reducible rfl  -- ConvBarcanAct
example : (⌊□(∀ᵐ x, p x) →ᵐ (∀ᵐ x, □(p x))⌋) = (⌊((□(∀ᵐ b1, (p b1))) →ᵐ (∀ᵐ b2, (□(p b2))))⌋) := by with_reducible rfl  -- ConvBarcanPoss
example : (⌊(φ =ᵐ ψ) →ᵐ (φ ↔ᵐ ψ)⌋) = (⌊((φ =ᵐ ψ) →ᵐ (φ ↔ᵐ ψ))⌋) := by with_reducible rfl  -- EQBoolExt1
example : (⌊(φ ↔ᵐ ψ) →ᵐ (φ =ᵐ ψ)⌋) = (⌊((φ ↔ᵐ ψ) →ᵐ (φ =ᵐ ψ))⌋) := by with_reducible rfl  -- EQBoolExt2
example : (⌊φ ↔ᵐ ψ⌋ → ⌊φ =ᵐ ψ⌋) = (⌊(φ ↔ᵐ ψ)⌋ → ⌊(φ =ᵐ ψ)⌋) := by with_reducible rfl  -- EQBoolExt3
example : (∀ {β : Type} {f : α → β}, ⌊(x =ᵐ y) →ᵐ ((f x) =ᵐ (f y))⌋) = (∀ {β : Type} {f : α → β}, ⌊((x =ᵐ y) →ᵐ ((f x) =ᵐ (f y)))⌋) := by with_reducible rfl  -- EQCong
example : (⌊(p =ᵐ q) →ᵐ (∀ᵐ x, ((p x) =ᵐ (q x)))⌋) = (⌊((p =ᵐ q) →ᵐ (∀ᵐ b1, ((p b1) =ᵐ (q b1))))⌋) := by with_reducible rfl  -- EQFuncExt
example : (⌊∃ᵐ x, P x⌋ → ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋) = (⌊(∃ᵐ b1, (P b1))⌋ → ⌊(P ≠ᵐ (fun (b1 : e) => ⊥ᵐ))⌋) := by with_reducible rfl  -- EmptyProperty2
example : (⌊∃ᴱ x, P x⌋ → ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋) = (⌊(∃ᴱ b1, (P b1))⌋ → ⌊(P ≠ᵐ (fun (b1 : e) => ⊥ᵐ))⌋) := by with_reducible rfl  -- EmptyProperty3
example : (⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᵐ x, P x⌋) = (⌊(P ≠ᵐ (fun (b1 : e) => ⊥ᵐ))⌋ → ⌊(∃ᵐ b1, (P b1))⌋) := by with_reducible rfl  -- EmptyProperty4
example : (⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᴱ x, P x⌋) = (⌊(P ≠ᵐ (fun (b1 : e) => ⊥ᵐ))⌋ → ⌊(∃ᴱ b1, (P b1))⌋) := by with_reducible rfl  -- EmptyProperty5
example : (⌊(fun _ : e => ⊥ᵐ) =ᵐ (fun x : e => x ≠ᵐ x)⌋) = (⌊((fun (b1 : e) => ⊥ᵐ) =ᵐ (fun (b2 : e) => (b2 ≠ᵐ b2)))⌋) := by with_reducible rfl  -- EmptyPropertyAndSelfDifference
example : (⌊(x =ᵐ y) ↔ᵐ (x ≡ᵐ y)⌋) = (⌊((x =ᵐ y) ↔ᵐ (x ≡ᵐ y))⌋) := by with_reducible rfl  -- EqPrimLeib
example : (⌊x =ᵐ x⌋) = (⌊(x =ᵐ x)⌋) := by with_reducible rfl  -- EqRefl
example : (⌊(x =ᵐ y) ↔ᵐ (y =ᵐ x)⌋) = (⌊((x =ᵐ y) ↔ᵐ (y =ᵐ x))⌋) := by with_reducible rfl  -- EqSym
example : (⌊((x =ᵐ y) ∧ᵐ (y =ᵐ z)) →ᵐ (x =ᵐ z)⌋) = (⌊(((x =ᵐ y) ∧ᵐ (y =ᵐ z)) →ᵐ (x =ᵐ z))⌋) := by with_reducible rfl  -- EqTrans
example : (⌊∃ᴱ (_ : e), ⊤ᵐ⌋) = (⌊(∃ᴱ (b1 : e), ⊤ᵐ)⌋) := by with_reducible rfl  -- ExImActualist
example : (⌊∃ᴱ (x : e), x =ᵐ x⌋) = (⌊(∃ᴱ (b1 : e), (b1 =ᵐ b1))⌋) := by with_reducible rfl  -- ExImActualist1
example : (⌊∃ᴱ (x : e), x ≡ᵐ x⌋) = (⌊(∃ᴱ (b1 : e), (b1 ≡ᵐ b1))⌋) := by with_reducible rfl  -- ExImActualist2
example : (∀ {t : e}, ⌊∃ᴱ (x : e), x =ᵐ t⌋) = (∀ {t : e}, ⌊(∃ᴱ (b1 : e), (b1 =ᵐ t))⌋) := by with_reducible rfl  -- ExImActualist3
example : (∀ [Nonempty α], ⌊∃ᵐ (_ : α), ⊤ᵐ⌋) = (∀ [Nonempty α], ⌊(∃ᵐ (b1 : α), ⊤ᵐ)⌋) := by with_reducible rfl  -- ExImPossibilist
example : (⌊∃ᵐ (x : e), x =ᵐ x⌋) = (⌊(∃ᵐ (b1 : e), (b1 =ᵐ b1))⌋) := by with_reducible rfl  -- ExImPossibilist1
example : (⌊∃ᵐ (x : e), x ≡ᵐ x⌋) = (⌊(∃ᵐ (b1 : e), (b1 ≡ᵐ b1))⌋) := by with_reducible rfl  -- ExImPossibilist2
example : (∀ {t : e}, ⌊∃ᵐ (x : e), x =ᵐ t⌋) = (∀ {t : e}, ⌊(∃ᵐ (b1 : e), (b1 =ᵐ t))⌋) := by with_reducible rfl  -- ExImPossibilist3
example : (⌊∃ᵐ (x : α), x ≡ᵐ t⌋) = (⌊(∃ᵐ (b1 : α), (b1 ≡ᵐ t))⌋) := by with_reducible rfl  -- ExImPossibilist4
example : (⌊A →ᵐ (B →ᵐ A)⌋) = (⌊(A →ᵐ (B →ᵐ A))⌋) := by with_reducible rfl  -- Hilbert_A1
example : (⌊(A →ᵐ (B →ᵐ C)) →ᵐ ((A →ᵐ B) →ᵐ (A →ᵐ C))⌋) = (⌊((A →ᵐ (B →ᵐ C)) →ᵐ ((A →ᵐ B) →ᵐ (A →ᵐ C)))⌋) := by with_reducible rfl  -- Hilbert_A2
example : (∀ (h1 : ⌊A⌋) (h2 : ⌊A →ᵐ B⌋), ⌊B⌋) = (∀ (h1 : ⌊A⌋) (h2 : ⌊(A →ᵐ B)⌋), ⌊B⌋) := by with_reducible rfl  -- Hilbert_MP
example : (⌊∀ᵐ (f : σ), f →ᵐ □f⌋) = (⌊(∀ᵐ (b1 : σ), (b1 →ᵐ (□b1)))⌋) := by with_reducible rfl  -- ModalCollapse
example : (∀ (h : ⌊A⌋), ⌊∀ᵐ (_ : α), A⌋) = (∀ (h : ⌊A⌋), ⌊(∀ᵐ (b1 : α), A)⌋) := by with_reducible rfl  -- Quant_1
example : (∀ (h : ⌊A⌋), ⌊∀ᴱ (_ : e), A⌋) = (∀ (h : ⌊A⌋), ⌊(∀ᴱ (b1 : e), A)⌋) := by with_reducible rfl  -- Quant_2
example : (⌊(fun _ : e => ⊤ᵐ) =ᵐ (fun x : e => x =ᵐ x)⌋) = (⌊((fun (b1 : e) => ⊤ᵐ) =ᵐ (fun (b2 : e) => (b2 =ᵐ b2)))⌋) := by with_reducible rfl  -- TruePropertyAndSelfIdentity
example : (⌊□φ →ᵐ □□φ⌋) = (⌊((□φ) →ᵐ (□(□φ)))⌋) := by with_reducible rfl  -- ax4
example : (⌊◇φ →ᵐ □◇φ⌋) = (⌊((◇φ) →ᵐ (□(◇φ)))⌋) := by with_reducible rfl  -- ax5
example : (⌊φ →ᵐ □◇φ⌋) = (⌊(φ →ᵐ (□(◇φ)))⌋) := by with_reducible rfl  -- axB
example : (⌊□φ →ᵐ ◇φ⌋) = (⌊((□φ) →ᵐ (◇φ))⌋) := by with_reducible rfl  -- axD
example : (⌊□φ →ᵐ φ⌋) = (⌊((□φ) →ᵐ φ)⌋) := by with_reducible rfl  -- axM
