import Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/TestsHOMLinS4.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.TestsHOMLinS4

open Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt]

/-! ## TestsHOMLinS4.lean
Tests and verifications of properties for the embedding of HOML (S4) in HOL. -/

variable {α : Type} {A B C φ ψ : σ} {p q : α → σ} {P Q : e → σ} {x y z t : α}

/-! Test for S4 modal logic -/
theorem axM [Premise_Rrefl] : ⌊□φ →ᵐ φ⌋ := fun w h => h w (Rrefl w)
theorem axD [Premise_Rrefl] : ⌊□φ →ᵐ ◇φ⌋ := fun w h => ⟨w, Rrefl w, h w (Rrefl w)⟩
-- axB   -- `nitpick[expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊φ →ᵐ □◇φ⌋
theorem ax4 [Premise_Rtrans] : ⌊□φ →ᵐ □□φ⌋ := fun w h v hv u hu => h u (Rtrans w v u ⟨hv, hu⟩)
-- ax5   -- `nitpick[expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊◇φ →ᵐ □◇φ⌋
/-! Test for Barcan and converse Barcan formula -/
-- BarcanAct   -- `nitpick[expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊(∀ᴱ x, □(P x)) →ᵐ □(∀ᴱ x, P x)⌋
-- ConvBarcanAct   -- `nitpick[expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊□(∀ᴱ x, P x) →ᵐ (∀ᴱ x, □(P x))⌋
theorem BarcanPoss : ⌊(∀ᵐ x, □(p x)) →ᵐ □(∀ᵐ x, p x)⌋ := fun _ h v hv x => h x v hv
theorem ConvBarcanPoss : ⌊□(∀ᵐ x, p x) →ᵐ (∀ᵐ x, □(p x))⌋ := fun _ h x v hv => h v hv x

/-! A simple Hilbert system for classical propositional logic is derived -/
theorem Hilbert_A1 : ⌊A →ᵐ (B →ᵐ A)⌋ := by grind
theorem Hilbert_A2 : ⌊(A →ᵐ (B →ᵐ C)) →ᵐ ((A →ᵐ B) →ᵐ (A →ᵐ C))⌋ := by grind
theorem Hilbert_MP (h1 : ⌊A⌋) (h2 : ⌊A →ᵐ B⌋) : ⌊B⌋ := fun w => h2 w (h1 w)

/-! We have a polymorphic possibilist quantifier for which existential import holds -/
theorem Quant_1 (h : ⌊A⌋) : ⌊∀ᵐ (_ : α), A⌋ := by grind

/-! Existential import holds for possibilist quantifiers -/
theorem ExImPossibilist1 [Nonempty e] : ⌊∃ᵐ (x : e), x =ᵐ x⌋ := fun _ => ⟨Classical.ofNonempty, rfl⟩
theorem ExImPossibilist2 [Nonempty e] : ⌊∃ᵐ (x : e), x ≡ᵐ x⌋ := fun _ => ⟨Classical.ofNonempty, fun _ h => h⟩
theorem ExImPossibilist3 {t : e} : ⌊∃ᵐ (x : e), x =ᵐ t⌋ := fun _ => ⟨t, rfl⟩
theorem ExImPossibilist4 : ⌊∃ᵐ (x : α), x ≡ᵐ t⌋ := fun _ => ⟨t, fun _ h => h⟩
theorem ExImPossibilist [Nonempty α] : ⌊∃ᵐ (_ : α), ⊤ᵐ⌋ := fun _ => ⟨Classical.ofNonempty, trivial⟩

/-! We have an actualist quantifier for individuals for which existential import does not hold -/
theorem Quant_2 (h : ⌊A⌋) : ⌊∀ᴱ (_ : e), A⌋ := by grind

/-! Existential import does not hold for our actualist quantifiers (for individuals) -/
-- ExImActualist1   -- `nitpick[card=1,expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊∃ᴱ (x : e), x =ᵐ x⌋
-- ExImActualist2   -- `nitpick[card=1,expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊∃ᴱ (x : e), x ≡ᵐ x⌋
-- ExImActualist3   -- `nitpick[card=1,expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example {t : e} : Prop :=
  ⌊∃ᴱ (x : e), x =ᵐ t⌋
-- ExImActualist   -- `nitpick[card=1,expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊∃ᴱ (_ : e), ⊤ᵐ⌋
/-! Properties of the embedded primitive equality, which coincides with Leibniz equality -/
theorem EqRefl : ⌊x =ᵐ x⌋ := by grind
theorem EqSym : ⌊(x =ᵐ y) ↔ᵐ (y =ᵐ x)⌋ := by grind
theorem EqTrans : ⌊((x =ᵐ y) ∧ᵐ (y =ᵐ z)) →ᵐ (x =ᵐ z)⌋ := by grind
theorem EQCong {β} {f : α → β} : ⌊(x =ᵐ y) →ᵐ ((f x) =ᵐ (f y))⌋ := by grind
theorem EQFuncExt : ⌊(p =ᵐ q) →ᵐ (∀ᵐ x, ((p x) =ᵐ (q x)))⌋ := by grind
theorem EQBoolExt1 : ⌊(φ =ᵐ ψ) →ᵐ (φ ↔ᵐ ψ)⌋ := by grind
-- EQBoolExt2   -- `nitpick[card=2]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊(φ ↔ᵐ ψ) →ᵐ (φ =ᵐ ψ)⌋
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
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊∀ᵐ (f : σ), f →ᵐ □f⌋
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
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᵐ x, P x⌋
-- EmptyProperty5   -- `nitpick[expect=genuine]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example : Prop :=
  ⌊P ≠ᵐ (fun _ : e => ⊥ᵐ)⌋ → ⌊∃ᴱ x, P x⌋

end Scripture.Biblical.Theology.Notes.TestsHOMLinS4
