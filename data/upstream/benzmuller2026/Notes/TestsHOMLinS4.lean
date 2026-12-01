import Notes.HOMLinHOLonlyS4
/-! ## TestsHOMLinS4.lean
Tests and verifications of properties for the embedding of HOML (S4) in HOL. -/

variable {α : Type} {A B C φ ψ : σ} {p q : α → σ} {P Q : e → σ} {x y z t : α}

/-! Test for S4 modal logic -/
theorem axM : ⌊□φ →ᵐ φ⌋ := fun w h => h w (Rrefl w)
theorem axD : ⌊□φ →ᵐ ◇φ⌋ := fun w h => ⟨w, Rrefl w, h w (Rrefl w)⟩
-- axB   -- `nitpick[expect=genuine]`: countermodel found
example : ⌊φ →ᵐ □◇φ⌋ := by countermodel
theorem ax4 : ⌊□φ →ᵐ □□φ⌋ := fun w h v hv u hu => h u (Rtrans w v u ⟨hv, hu⟩)
-- ax5   -- `nitpick[expect=genuine]`: countermodel found
example : ⌊◇φ →ᵐ □◇φ⌋ := by countermodel

/-! Test for Barcan and converse Barcan formula -/
-- BarcanAct   -- `nitpick[expect=genuine]`: countermodel found
example : ⌊(∀ᴱ x, □(P x)) →ᵐ □(∀ᴱ x, P x)⌋ := by countermodel
-- ConvBarcanAct   -- `nitpick[expect=genuine]`: countermodel found
example : ⌊□(∀ᴱ x, P x) →ᵐ (∀ᴱ x, □(P x))⌋ := by countermodel
theorem BarcanPoss : ⌊(∀ᵐ x, □(p x)) →ᵐ □(∀ᵐ x, p x)⌋ := fun _ h v hv x => h x v hv
theorem ConvBarcanPoss : ⌊□(∀ᵐ x, p x) →ᵐ (∀ᵐ x, □(p x))⌋ := fun _ h x v hv => h v hv x

/-! A simple Hilbert system for classical propositional logic is derived -/
theorem Hilbert_A1 : ⌊A →ᵐ (B →ᵐ A)⌋ := by grind
theorem Hilbert_A2 : ⌊(A →ᵐ (B →ᵐ C)) →ᵐ ((A →ᵐ B) →ᵐ (A →ᵐ C))⌋ := by grind
theorem Hilbert_MP (h1 : ⌊A⌋) (h2 : ⌊A →ᵐ B⌋) : ⌊B⌋ := fun w => h2 w (h1 w)

/-! We have a polymorphic possibilist quantifier for which existential import holds -/
theorem Quant_1 (h : ⌊A⌋) : ⌊∀ᵐ (_ : α), A⌋ := by grind

/-! Existential import holds for possibilist quantifiers -/
theorem ExImPossibilist1 : ⌊∃ᵐ (x : e), x =ᵐ x⌋ := fun _ => ⟨Classical.ofNonempty, rfl⟩
theorem ExImPossibilist2 : ⌊∃ᵐ (x : e), x ≡ᵐ x⌋ := fun _ => ⟨Classical.ofNonempty, fun _ h => h⟩
theorem ExImPossibilist3 {t : e} : ⌊∃ᵐ (x : e), x =ᵐ t⌋ := fun _ => ⟨t, rfl⟩
theorem ExImPossibilist4 : ⌊∃ᵐ (x : α), x ≡ᵐ t⌋ := fun _ => ⟨t, fun _ h => h⟩
theorem ExImPossibilist [Nonempty α] : ⌊∃ᵐ (_ : α), ⊤ᵐ⌋ := fun _ => ⟨Classical.ofNonempty, trivial⟩

/-! We have an actualist quantifier for individuals for which existential import does not hold -/
theorem Quant_2 (h : ⌊A⌋) : ⌊∀ᴱ (_ : e), A⌋ := by grind

/-! Existential import does not hold for our actualist quantifiers (for individuals) -/
-- ExImActualist1   -- `nitpick[card=1,expect=genuine]`: countermodel found
example : ⌊∃ᴱ (x : e), x =ᵐ x⌋ := by countermodel
-- ExImActualist2   -- `nitpick[card=1,expect=genuine]`: countermodel found
example : ⌊∃ᴱ (x : e), x ≡ᵐ x⌋ := by countermodel
-- ExImActualist3   -- `nitpick[card=1,expect=genuine]`: countermodel found
example {t : e} : ⌊∃ᴱ (x : e), x =ᵐ t⌋ := by countermodel
-- ExImActualist   -- `nitpick[card=1,expect=genuine]`: countermodel found
example : ⌊∃ᴱ (_ : e), ⊤ᵐ⌋ := by countermodel

/-! Properties of the embedded primitive equality, which coincides with Leibniz equality -/
theorem EqRefl : ⌊x =ᵐ x⌋ := by grind
theorem EqSym : ⌊(x =ᵐ y) ↔ᵐ (y =ᵐ x)⌋ := by grind
theorem EqTrans : ⌊((x =ᵐ y) ∧ᵐ (y =ᵐ z)) →ᵐ (x =ᵐ z)⌋ := by grind
theorem EQCong {β} {f : α → β} : ⌊(x =ᵐ y) →ᵐ ((f x) =ᵐ (f y))⌋ := by grind
theorem EQFuncExt : ⌊(p =ᵐ q) →ᵐ (∀ᵐ x, ((p x) =ᵐ (q x)))⌋ := by grind
theorem EQBoolExt1 : ⌊(φ =ᵐ ψ) →ᵐ (φ ↔ᵐ ψ)⌋ := by grind
-- EQBoolExt2   -- `nitpick[card=2]`: countermodel found
example : ⌊(φ ↔ᵐ ψ) →ᵐ (φ =ᵐ ψ)⌋ := by countermodel
theorem EQBoolExt3 : ⌊φ ↔ᵐ ψ⌋ → ⌊φ =ᵐ ψ⌋ := fun h _ => funext fun v => propext (h v)
theorem EqPrimLeib : ⌊(x =ᵐ y) ↔ᵐ (x ≡ᵐ y)⌋ :=
  fun _ => ⟨fun h _ hp => h ▸ hp, fun h => h (fun z _ => x = z) rfl⟩

/-! Comprehension is natively supported in HOL (due to lambda-abstraction) -/
theorem Comprehension1 : ⌊∃ᵐ (f : α → σ), ∀ᵐ x, (f x) ↔ᵐ A⌋ :=
  fun _ => ⟨fun _ => A, fun _ => Iff.rfl⟩
theorem Comprehension2 {A1 : α → σ} : ⌊∃ᵐ (f : α → σ), ∀ᵐ x, (f x) ↔ᵐ (A1 x)⌋ :=
  fun _ => ⟨A1, fun _ => Iff.rfl⟩
theorem Comprehension3 {β} {A2 : α → β → σ} :
    ⌊∃ᵐ (f : α → β → σ), ∀ᵐ x, ∀ᵐ y, (f x y) ↔ᵐ (A2 x y)⌋ := fun _ => ⟨A2, fun _ _ => Iff.rfl⟩

/-! Modal collapse does not hold -/
-- ModalCollapse   -- `nitpick[card=2,expect=genuine]`: countermodel found
example : ⌊∀ᵐ (f : σ), f →ᵐ □f⌋ := by countermodel

/-! Empty property and self-difference -/
theorem TruePropertyAndSelfIdentity : ⌊(fun _ : e => ⊤ᵐ) =ᵐ (fun x : e => x =ᵐ x)⌋ := by
  intro _; funext x v; simp
theorem EmptyPropertyAndSelfDifference : ⌊(fun _ : e => ⊥ᵐ) =ᵐ (fun x : e => x ≠ᵐ x)⌋ := by
  intro _; funext x v; simp
theorem EmptyProperty2 : ⌊∃ᵐ x, P x⌋ → ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ := by
  intro h w hEq; have ⟨x, hx⟩ := h w; rw [hEq] at hx; exact hx
theorem EmptyProperty3 : ⌊∃ᴱ x, P x⌋ → ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ := by
  intro h w hEq; have ⟨x, _, hx⟩ := h w; rw [hEq] at hx; exact hx
-- EmptyProperty4   -- `nitpick[expect=genuine]`: countermodel found
example : ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᵐ x, P x⌋ := by countermodel
-- EmptyProperty5   -- `nitpick[expect=genuine]`: countermodel found
example : ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᴱ x, P x⌋ := by countermodel
