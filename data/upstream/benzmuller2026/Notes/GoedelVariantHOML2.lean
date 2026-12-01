import Notes.HOMLinHOL
import Notes.ModalFilter
/-! ## GoedelVariantHOML2.lean (Figure 7 of [J75])
After an appropriate modification of the definition of essence in Gödel's 1970 ontological proof,
the inconsistency revealed in Figure 6 is avoided, and the argument can be successfully verified in
modal logic S5 (indeed, as shown, only symmetry of the accessibility relation is actually needed).
Actualist quantifiers (avoiding existential import) are used for quantification over entities,
otherwise possibilist quantifiers are used. -/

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

/-- `Ess φ x`: φ is an essence of x (modified: φ must be exemplified by x) -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ (φ ⊃ᴺ ψ))

axiom Ax2b (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋

theorem Ax2b' (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋ :=
  fun w hn v hv => (Ax2a' φ v).2 (Ax2b ~ᵐφ w ((Ax2a' φ w).1 hn) v hv)

/-- A property exemplified by a God-like being is positive (a consequence of `Ax2a`). -/
theorem PosOfGod {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((Ax2a' ψ w).1 hn) h

theorem Th1 (x : e) : ⌊G x →ᵐ Ess G x⌋ := fun w hG =>
  ⟨hG, fun ψ hψ v hv _y _ hGy => hGy ψ (Ax2b ψ w (PosOfGod hG hψ) v hv)⟩

/-- Necessary existence -/
def E (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᴱ x, φ x)

axiom Ax3 : ⌊P E⌋

theorem Th2 (x : e) : ⌊G x →ᵐ □(∃ᴱ y, G y)⌋ := fun w hG => hG E (Ax3 w) G (Th1 x w hG)

theorem Th3 : ⌊◇(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋ := by
  have h1 : ⌊(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋ := fun _ ⟨x, _, hG⟩ => Th2 x _ hG
  intro w ⟨v, hv, hex⟩
  exact h1 w (h1 v hex w (Rsymm w v hv))               -- only symmetry of `𝗿` is needed

axiom Ax4 (φ ψ : e → σ) : ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)

@[simp, grind] def PosProps (Φ : (e → σ) → σ) : σ := ∀ᵐ φ, Φ φ →ᵐ P φ
@[simp, grind] def ConjOfPropsFrom (φ : e → σ) (Φ : (e → σ) → σ) : σ :=
  □(∀ᴱ z, φ z ↔ᵐ (∀ᵐ ψ, Φ ψ →ᵐ ψ z))
axiom Ax1Gen (Φ : (e → σ) → σ) (φ : e → σ) :
  ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋

theorem L : ⌊P G⌋ := fun w => Ax1Gen P G w ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩

/-- Possibly there is a God-like being.  The Isabelle proof cites `Ax2a`, `Ax4` and `L`; `Ax4` is
dispensable: if no God-like being were possible, `Ax1Gen` would make the empty property
positive, as the conjunction of the positive properties `{G}`, while it makes the universal
property positive as the conjunction of `∅`, against the exclusivity in `Ax2a`.  Only `Ax1Gen`
and `Ax2a` are used, and no frame condition. -/
theorem Th4 : ⌊◇(∃ᴱ x, G x)⌋ := fun w =>
  Classical.byContradiction fun hn =>
    have hbot : P (fun _ : e => ⊥ᵐ) w :=
      Ax1Gen (fun ψ => ψ =ᵐ G) (fun _ => ⊥ᵐ) w
        ⟨fun ψ hψ => by simp only [Mprimeq] at hψ; subst hψ; exact L w,
         fun v hv z hz => ⟨fun h => h.elim, fun h => hn ⟨v, hv, z, hz, h G rfl⟩⟩⟩
    have htop : P (fun _ : e => ⊤ᵐ) w :=
      Ax1Gen (fun _ => ⊥ᵐ) (fun _ => ⊤ᵐ) w
        ⟨fun _ h => h.elim, fun _ _ _ _ => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
    have heq : (~ᵐ(fun _ : e => ⊥ᵐ)) = (fun _ : e => ⊤ᵐ) := by funext x v; simp
    (Ax2a (fun _ => ⊥ᵐ) w).2 ⟨hbot, heq ▸ htop⟩

theorem Th5 : ⌊□(∃ᴱ x, G x)⌋ := fun w => Th3 w (Th4 w)

theorem MC (φ : σ) : ⌊φ →ᵐ □φ⌋ := by                   -- modal collapse
  intro w hφ v hv
  have ⟨x, _, hGx⟩ := Th5 v w (Rsymm w v hv)
  have ⟨z, hzv, hGz⟩ := Th5 w v hv
  exact (Th1 x w hGx).2 (fun _ => φ) hφ v hv z hzv hGz

/-- The universal property is positive, from `Ax2a` and `Ax4` alone: were its complement
positive, `Ax4` would make every property positive, against the exclusivity in `Ax2a`. -/
theorem PosTop (w : i) : P (fun _ : e => ⊤ᵐ) w :=
  (Ax2a (fun _ : e => ⊤ᵐ) w).1.elim id fun hB =>
    ((Ax2a (fun _ : e => ⊤ᵐ) w).2 ⟨Ax4 _ _ w ⟨hB, fun _ _ _ _ _ => trivial⟩, hB⟩).elim

theorem PosProps' : ⌊P (fun _ : e => ⊤ᵐ) ∧ᵐ P (fun x : e => x =ᵐ x)⌋ := fun w =>
  ⟨PosTop w, Ax4 _ _ w ⟨PosTop w, fun _ _ _ _ _ => rfl⟩⟩

theorem NegProps : ⌊¬ᵐP (fun _ : e => ⊥ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x ≠ᵐ x)⌋ := fun w =>
  ⟨fun hp => (Ax2a _ w).2 ⟨hp, Ax4 _ _ w ⟨hp, fun _ _ _ _ h => h.elim⟩⟩,
   fun hp => (Ax2a _ w).2 ⟨hp, Ax4 _ _ w ⟨hp, fun _ _ _ _ h => (h rfl).elim⟩⟩⟩

theorem UniqueEss1 (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᴱ y, φ y ↔ᵐ ψ y)⌋ :=
  fun _ ⟨⟨hφx, hφ⟩, ⟨hψx, hψ⟩⟩ v hv y hy => ⟨hφ ψ hψx v hv y hy, hψ φ hφx v hv y hy⟩

-- UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋   -- `nitpick[card i=1]`: countermodel found
example (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋ := by countermodel

theorem UniqueEss3 (φ : e → σ) (x : e) : ⌊Ess φ x →ᵐ □(∀ᴱ y, φ y →ᵐ y ≡ᵐ x)⌋ :=
  fun _ ⟨_, h⟩ => h (fun z => z ≡ᵐ x) (fun _ hp => hp)

theorem Monotheism (x y : e) : ⌊G x ∧ᵐ G y →ᵐ x ≡ᵐ y⌋ :=
  fun _ ⟨hx, hy⟩ Q hQ => hy Q (PosOfGod hx hQ)

theorem PisFilter : ⌊Filter P⌋ := fun w =>
  ⟨⟨⟨(PosProps' w).1, (NegProps w).1⟩,
    -- the inclusion holds at `w`; `MC` carries it to the successor worlds, then `Ax4` applies
    fun φ ψ ⟨hφ, hsub⟩ => Ax4 φ ψ w ⟨hφ, MC (∀ᴱ x, φ x →ᵐ ψ x) w hsub⟩⟩,
   fun φ ψ ⟨hφ, hψ⟩ => Ax1 φ ψ w ⟨hφ, hψ⟩⟩

theorem PisUFilter : ⌊UFilter P⌋ := fun w =>
  ⟨PisFilter w, fun φ => (Classical.em (P φ w)).imp id (Ax2a' φ w).1⟩

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)
