import Notes.HOMLinHOL
/-! # Gödel's ontological argument -- 1970 manuscript
## GoedelVariantHOML1.lean (Figure 6 of [J75])
Gödel's axioms and definitions, as presented in the 1970 manuscript, are inconsistent.  Actualist
quantifiers (avoiding existential import) are used for quantification over entities, otherwise
possibilist quantifiers are used. -/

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

theorem Th3 : ⌊◇(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋ := by
  have h1 : ⌊(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋ := fun _ ⟨x, _, hG⟩ => Th2 x _ hG
  intro w ⟨v, hv, hex⟩
  exact h1 w (h1 v hex w (Rsymm w v hv))               -- only symmetry of `𝗿` is needed

axiom Ax4 (φ ψ : e → σ) : ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋

-- `lemma True nitpick[satisfy,expect=unknown] oops`
--   No model found (consistency check)

theorem EmptyEssL (x : e) : ⌊Ess (fun _ : e => ⊥ᵐ) x⌋ := fun _ _ _ _ _ _ _ h => h.elim

-- Like the Isabelle original, this proof uses no frame condition at all: the axioms are
-- inconsistent already in K.  (Verified by replaying the Isabelle proof over `HOMLinHOLonlyK`.)
theorem Inconsistency : False := by
  have h1 : ⌊¬ᵐ(P (fun _ : e => ⊥ᵐ))⌋ := fun w hp =>
    (Ax2a _ w).2 ⟨hp, Ax4 (fun _ : e => ⊥ᵐ) _ w ⟨hp, fun _ _ _ _ h => h.elim⟩⟩
  have h2 : ⌊P (fun x : e => Ess (fun _ : e => ⊥ᵐ) x →ᵐ □(∃ᴱ z, (fun _ : e => ⊥ᵐ) z))⌋ :=
    fun w => Ax4 E _ w ⟨Ax3 w, fun _ _ _ _ hE => hE (fun _ => ⊥ᵐ)⟩
  have h3 : ⌊P (fun _ : e => □(∃ᴱ z, (fun _ : e => ⊥ᵐ) z))⌋ :=
    fun w => Ax4 _ _ w ⟨h2 w, fun v _ y _ h => h (EmptyEssL y v)⟩
  have h4 : ⌊P (fun _ : e => □ ⊥ᵐ)⌋ := by
    have heq : (fun _ : e => □(∃ᴱ z, (fun _ : e => ⊥ᵐ) z)) = (fun _ : e => □ ⊥ᵐ) := by
      -- an explicit term rather than `simp`: `simp` would draw in `eNonempty`, which the
      -- argument does not need (`#print axioms`)
      funext _ w; exact propext ⟨fun h v hv => match h v hv with | ⟨_, _, hf⟩ => hf, fun h v hv => (h v hv).elim⟩
    exact heq ▸ h3
  -- Isabelle discharges this with `smt` from `4 Ax2a Ax4`; no frame condition is needed.
  have h5 : ⌊P (fun _ : e => ⊥ᵐ)⌋ := by
    intro w
    by_cases hdead : ∃ v : i, ∀ u, ¬ v 𝗿 u
    · -- some world is a dead end: there `Ax4`'s premise is vacuous, so `Ax2a` is violated
      have ⟨v, hv⟩ := hdead
      exact ((Ax2a (fun _ : e => □ ⊥ᵐ) v).2
        ⟨h4 v, Ax4 _ _ v ⟨h4 v, fun u hu => absurd hu (hv u)⟩⟩).elim
    · -- otherwise every world has a successor, so `□⊥` is false and the properties coincide
      have ser : ∀ v : i, ∃ u, v 𝗿 u := fun v =>
        Classical.byContradiction fun h => hdead ⟨v, fun u hu => h ⟨u, hu⟩⟩
      have heq : (fun _ : e => □ ⊥ᵐ) = (fun _ : e => ⊥ᵐ) := by
        funext _ v
        have ⟨u, hu⟩ := ser v
        exact propext ⟨fun h => h u hu, fun h => h.elim⟩
      exact heq ▸ h4 w
  have w : i := Classical.ofNonempty
  exact h1 w (h5 w)
