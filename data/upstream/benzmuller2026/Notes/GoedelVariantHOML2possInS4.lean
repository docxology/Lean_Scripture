import Notes.HOMLinHOLonlyS4
/-! ## GoedelVariantHOML2possInS4.lean
The same as GoedelVariantHOML2poss, but now in logic S4, where the proof of theorem Th3 fails. -/

/-- Positive property -/
axiom P : (e → σ) → σ

axiom Ax1 (φ ψ : e → σ) : ⌊P φ ∧ᵐ P ψ →ᵐ P (φ ⬝ᵐ ψ)⌋

@[simp, grind] def PosProps (Φ : (e → σ) → σ) : σ := ∀ᵐ φ, Φ φ →ᵐ P φ
@[simp, grind] def ConjOfPropsFrom (φ : e → σ) (Φ : (e → σ) → σ) : σ :=
  □(∀ᵐ z, φ z ↔ᵐ (∀ᵐ ψ, Φ ψ →ᵐ ψ z))
axiom Ax1Gen (Φ : (e → σ) → σ) (φ : e → σ) :
  ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋

axiom Ax2a (φ : e → σ) : ⌊P φ ∨ᵉ P ~ᵐφ⌋

/-- Auxiliary reformulation of `Ax2a` (Lean has no `sledgehammer`). -/
theorem Ax2a' (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋ :=
  fun w => ⟨(Ax2a φ w).1.resolve_left, fun hp hq => (Ax2a φ w).2 ⟨hq, hp⟩⟩

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

/-- Necessary property inclusion -/
@[simp, grind] def PInc (φ ψ : e → σ) : σ := □(∀ᵐ (y : e), φ y →ᵐ ψ y)
infixr:48 " ⊃ᴺ " => PInc

/-- `Ess φ x`: φ is an essence of x (modified: φ must be exemplified by x) -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ (φ ⊃ᴺ ψ))

axiom Ax2b (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋

theorem Ax2b' (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋ :=
  fun w hn v hv => (Ax2a' φ v).2 (Ax2b ~ᵐφ w ((Ax2a' φ w).1 hn) v hv)

/-- A property exemplified by a God-like being is positive (a consequence of `Ax2a`). -/
theorem PosOfGod {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((Ax2a' ψ w).1 hn) h

theorem Th1 (x : e) : ⌊G x →ᵐ Ess G x⌋ := fun w hG =>
  ⟨hG, fun ψ hψ v hv _y hGy => hGy ψ (Ax2b ψ w (PosOfGod hG hψ) v hv)⟩

/-- Necessary existence -/
def E (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᵐ x, φ x)

axiom Ax3 : ⌊P E⌋

theorem Th2 (x : e) : ⌊G x →ᵐ □(∃ᵐ y, G y)⌋ := fun w hG => hG E (Ax3 w) G (Th1 x w hG)

axiom Ax4 (φ ψ : e → σ) : ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋

-- Th3 : ⌊◇(∃ᵐ x, G x) →ᵐ □(∃ᵐ y, G y)⌋   -- `nitpick`: open problem
example : ⌊◇(∃ᵐ x, G x) →ᵐ □(∃ᵐ y, G y)⌋ := by openproblem
