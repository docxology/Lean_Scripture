import Notes.HOMLinHOLonlyS4
/-! ## ScottVariantHOMLinS4.lean
The same as ScottVariantHOML, but now in logic S4, where `T3` and `MC` fail. -/

/-- Positive property -/
axiom P : (e → σ) → σ

axiom A1 (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋

axiom A2 (φ ψ : e → σ) : ⌊P φ ∧ᵐ □(∀ᴱ y, φ y →ᵐ ψ y) →ᵐ P ψ⌋

theorem T1 (φ : e → σ) : ⌊P φ →ᵐ ◇(∃ᴱ x, φ x)⌋ := fun w h =>
  Classical.byContradiction fun hn =>
    (A1 φ w).2 (A2 φ ~ᵐφ w ⟨h, fun v hv y hy hφ _ => hn ⟨v, hv, y, hy, hφ⟩⟩) h

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

axiom A3 : ⌊P G⌋

theorem Coro : ⌊◇(∃ᴱ x, G x)⌋ := fun w => T1 G w (A3 w)

axiom A4 (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ □(∀ᴱ y, φ y →ᵐ ψ y))

/-- A property exemplified by a God-like being is positive (a consequence of `A1`). -/
theorem PosOfGod {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((A1 ψ w).1 hn) h

theorem T2 (x : e) : ⌊G x →ᵐ Ess G x⌋ := fun w hG =>
  ⟨hG, fun ψ hψ v hv _y _ hGy => hGy ψ (A4 ψ w (PosOfGod hG hψ) v hv)⟩

/-- Necessary existence -/
def NE (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᴱ x, φ x)

axiom A5 : ⌊P NE⌋

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊤)⌋"] oops`
--   One model found of cardinality one (consistency check)

-- T3 : ⌊□(∃ᴱ x, G x)⌋   -- `nitpick[card e=1, card i=2]`: countermodel found
example : ⌊□(∃ᴱ x, G x)⌋ := by countermodel

-- MC : ⌊φ →ᵐ □φ⌋   -- `nitpick[card e=1, card i=2]`: countermodel found
example (φ : σ) : ⌊φ →ᵐ □φ⌋ := by countermodel
