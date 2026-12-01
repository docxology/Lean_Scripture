import Notes.HOMLinHOLonlyS4
/-! ## GoedelVariantHOML1inS4.lean
The same as GoedelVariantHOML1, but now in logic S4. -/

/-- Positive property -/
axiom P : (e → σ) → σ

axiom Ax1 (φ ψ : e → σ) : ⌊P φ ∧ᵐ P ψ →ᵐ P (φ ⬝ᵐ ψ)⌋

axiom Ax2a (φ : e → σ) : ⌊P φ ∨ᵉ P ~ᵐφ⌋

/-- Auxiliary reformulation of `Ax2a` (Lean has no `sledgehammer`). -/
theorem Ax2a' (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋ :=
  fun w => ⟨(Ax2a φ w).1.resolve_left, fun hp hq => (Ax2a φ w).2 ⟨hq, hp⟩⟩

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

/-- Necessary property inclusion -/
@[simp, grind] def PInc (φ ψ : e → σ) : σ := □(∀ᴱ y, φ y →ᵐ ψ y)
infixr:48 " ⊃ᴺ " => PInc

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := ∀ᵐ (ψ : e → σ), ψ x →ᵐ (φ ⊃ᴺ ψ)

axiom Ax2b (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋

theorem Ax2b' (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋ :=
  fun w hn v hv => (Ax2a' φ v).2 (Ax2b ~ᵐφ w ((Ax2a' φ w).1 hn) v hv)

/-- A property exemplified by a God-like being is positive (a consequence of `Ax2a`). -/
theorem PosOfGod {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((Ax2a' ψ w).1 hn) h

theorem Th1 (x : e) : ⌊G x →ᵐ Ess G x⌋ :=
  fun w hG ψ hψ v hv _y _ hGy => hGy ψ (Ax2b ψ w (PosOfGod hG hψ) v hv)

/-- Necessary existence -/
def E (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᴱ x, φ x)

axiom Ax3 : ⌊P E⌋

theorem Th2 (x : e) : ⌊G x →ᵐ □(∃ᴱ y, G y)⌋ := fun w hG => hG E (Ax3 w) G (Th1 x w hG)

axiom Ax4 (φ ψ : e → σ) : ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋

/-- Auxiliary (as in Figure 6): the empty property is an essence of anything. -/
theorem EmptyEssL (x : e) : ⌊Ess (fun _ : e => ⊥ᵐ) x⌋ := fun _ _ _ _ _ _ _ h => h.elim

theorem Th3 : ⌊◇(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋ := by
  intro _ ⟨v, _, x, _, hG⟩                             -- a God-like `x` at the reachable world `v`
  -- `E x v` applied to the empty essence says `v` has no successor, contradicting reflexivity
  have ⟨_, _, h⟩ := hG E (Ax3 v) (fun _ : e => ⊥ᵐ) (EmptyEssL x v) v (Rrefl v)
  exact h.elim
