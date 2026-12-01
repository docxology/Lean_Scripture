import Notes.HOMLinHOL
import Notes.ModalFilter
/-! ## ScottVariantHOMLposs.lean (Figure 19 of [J75])
Scott's variant of Gödel's ontological proof is still valid when using possibilist quantifiers only. -/

/-- Positive property -/
axiom P : (e → σ) → σ

axiom A1 (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋

axiom A2 (φ ψ : e → σ) : ⌊P φ ∧ᵐ □(∀ᵐ y, φ y →ᵐ ψ y) →ᵐ P ψ⌋

theorem T1 (φ : e → σ) : ⌊P φ →ᵐ ◇(∃ᵐ x, φ x)⌋ := fun w h =>
  Classical.byContradiction fun hn =>
    (A1 φ w).2 (A2 φ ~ᵐφ w ⟨h, fun v hv y hφ _ => hn ⟨v, hv, y, hφ⟩⟩) h

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

axiom A3 : ⌊P G⌋

theorem Coro : ⌊◇(∃ᵐ x, G x)⌋ := fun w => T1 G w (A3 w)

axiom A4 (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ □(∀ᵐ (y : e), φ y →ᵐ ψ y))

/-- A property exemplified by a God-like being is positive (a consequence of `A1`). -/
theorem PosOfGod {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((A1 ψ w).1 hn) h

theorem T2 (x : e) : ⌊G x →ᵐ Ess G x⌋ := fun w hG =>
  ⟨hG, fun ψ hψ v hv _y hGy => hGy ψ (A4 ψ w (PosOfGod hG hψ) v hv)⟩

/-- Necessary existence -/
def NE (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᵐ x, φ x)

axiom A5 : ⌊P NE⌋

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)

theorem T3 : ⌊□(∃ᵐ x, G x)⌋ := by
  have h2 : ⌊(∃ᵐ x, G x) →ᵐ □(∃ᵐ x, G x)⌋ :=
    fun _ ⟨x, hG⟩ => hG NE (A5 _) G (T2 x _ hG)
  intro w
  have ⟨v, hv, hex⟩ := Coro w
  exact h2 w (h2 v hex w (Rsymm w v hv))

theorem MC (φ : σ) : ⌊φ →ᵐ □φ⌋ := by                   -- modal collapse
  intro w hφ v hv
  have ⟨x, hGx⟩ := T3 v w (Rsymm w v hv)
  have ⟨z, hGz⟩ := T3 w v hv
  exact (T2 x w hGx).2 (fun _ => φ) hφ v hv z hGz

theorem PosProps : ⌊P (fun _ : e => ⊤ᵐ) ∧ᵐ P (fun x : e => x =ᵐ x)⌋ := fun w =>
  ⟨Classical.byContradiction fun hn => let ⟨_, _, _, hx⟩ := T1 _ w ((A1 _ w).1 hn); hx trivial,
   Classical.byContradiction fun hn => let ⟨_, _, _, hx⟩ := T1 _ w ((A1 _ w).1 hn); hx rfl⟩

theorem NegProps : ⌊¬ᵐP (fun _ : e => ⊥ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x ≠ᵐ x)⌋ := fun w =>
  ⟨fun hp => let ⟨_, _, _, hx⟩ := T1 _ w hp; hx,
   fun hp => let ⟨_, _, _, hx⟩ := T1 _ w hp; hx rfl⟩

theorem UniqueEss1 (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᵐ y, φ y ↔ᵐ ψ y)⌋ :=
  fun _ ⟨⟨hφx, hφ⟩, ⟨hψx, hψ⟩⟩ v hv y => ⟨hφ ψ hψx v hv y, hψ φ hφx v hv y⟩

-- UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋   -- `nitpick[card i=2]`: countermodel found
example (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋ := by countermodel

theorem UniqueEss3 (φ : e → σ) (x : e) : ⌊Ess φ x →ᵐ □(∀ᵐ y, φ y →ᵐ y ≡ᵐ x)⌋ :=
  fun _ ⟨_, h⟩ => h (fun z => z ≡ᵐ x) (fun _ hp => hp)

theorem Monotheism (x y : e) : ⌊G x ∧ᵐ G y →ᵐ x ≡ᵐ y⌋ :=
  fun _ ⟨hx, hy⟩ Q hQ => hy Q (PosOfGod hx hQ)

/-- Everything true of every God-like being at every successor world is positive: by `Coro`
some successor holds a God-like being, which has every positive property, and positivity is
necessary (`A4`).  No frame condition is used. -/
theorem Pos (χ : e → σ) (w : i) (h : ∀ v, w 𝗿 v → ∀ x, G x v → χ x v) : P χ w :=
  Classical.byContradiction fun hn =>
    let ⟨v, hv, x, hG⟩ := Coro w
    hG ~ᵐχ (A4 ~ᵐχ w ((A1 χ w).1 hn) v hv) (h v hv x hG)

theorem PisFilterP : ⌊FilterP P⌋ := fun w =>
  ⟨⟨⟨(PosProps w).1, (NegProps w).1⟩,
    -- the inclusion holds at `w`; `MC` carries it to the successor worlds, then `A2` applies
    fun φ ψ ⟨hφ, hsub⟩ => A2 φ ψ w ⟨hφ, MC (∀ᵐ x, φ x →ᵐ ψ x) w hsub⟩⟩,
   fun φ ψ ⟨hφ, hψ⟩ => Pos _ w (fun v hv _ hG => ⟨hG φ (A4 φ w hφ v hv), hG ψ (A4 ψ w hψ v hv)⟩)⟩

theorem PisUFilterP : ⌊UFilterP P⌋ := fun w =>
  ⟨PisFilterP w, fun φ => (Classical.em (P φ w)).imp id (A1 φ w).1⟩

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)
