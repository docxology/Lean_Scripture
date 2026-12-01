import Notes.HOMLinHOL
import Notes.ModalFilter
/-! ## EvilDerivable.lean (Figure 20 of [J75])
The necessary existence of an Evil-like entity proved from (controversially) modified assumptions.
By rejecting Gödel's assumptions and instead postulating corresponding negative versions of them,
the necessary existence of Evil becomes derivable.  The non-positive properties of this Evil-like
entity are however identical to the positive properties of Gödel's God-like entity. -/

/-- Positive property -/
axiom P : (e → σ) → σ

/-- An entity possessing all non-positive properties -/
def Evil (x : e) : σ := ∀ᵐ (φ : e → σ), ¬ᵐ(P φ) →ᵐ φ x

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ □(∀ᴱ y, φ y →ᵐ ψ y))

/-- Necessary existence -/
def E (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᴱ x, φ x)

axiom A1 (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋

axiom A2 (φ ψ : e → σ) : ⌊¬ᵐ(P φ) ∧ᵐ □(∀ᴱ y, φ y →ᵐ ψ y) →ᵐ ¬ᵐ(P ψ)⌋

axiom A4 : ⌊¬ᵐ(P Evil)⌋

axiom A3 (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋

axiom A5 : ⌊¬ᵐ(P E)⌋

-- `lemma True nitpick[satisfy,card i=1,eval="⌊P (λx.⊥)⌋",eval="⌊P (λx.⊤)⌋"] oops`
--   Model found (consistency check)

theorem T1 (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ ◇(∃ᴱ x, φ x)⌋ := fun w h =>
  Classical.byContradiction fun hn =>
    A2 φ ~ᵐφ w ⟨h, fun v hv y hy hφ _ => hn ⟨v, hv, y, hy, hφ⟩⟩ ((A1 φ w).1 h)

theorem T2 : ⌊◇(∃ᴱ x, Evil x)⌋ := fun w => T1 Evil w (A4 w)

/-- A property exemplified by an Evil-like being is non-positive (a consequence of `A1`). -/
theorem NegOfEvil {x : e} {ψ : e → σ} {w : i} (hE : Evil x w) (h : ψ x w) : (¬ᵐ(P ψ)) w :=
  (A1 ψ w).2 (Classical.byContradiction fun hn => hE ~ᵐψ hn h)

theorem T3 (x : e) : ⌊Evil x →ᵐ Ess Evil x⌋ := fun w hE =>
  ⟨hE, fun ψ hψ v hv _y _ hEy => hEy ψ (A3 ψ w (NegOfEvil hE hψ) v hv)⟩

theorem T4 : ⌊◇(∃ᴱ x, Evil x) →ᵐ □(∃ᴱ y, Evil y)⌋ := by
  have h1 : ⌊(∃ᴱ x, Evil x) →ᵐ □(∃ᴱ y, Evil y)⌋ :=
    fun _ ⟨x, _, hE⟩ => hE E (A5 _) Evil (T3 x _ hE)
  intro w ⟨v, hv, hex⟩
  exact h1 w (h1 v hex w (Rsymm w v hv))

theorem T5 : ⌊□(∃ᴱ x, Evil x)⌋ := fun w => T4 w (T2 w)

/-- Modal collapse.  The AFP sources leave it unreplayed (`oops`), although sledgehammer
reports a proof from `A1`, `A3`, `T5`, `Evil_def` and `Rsymm`.  It is the modal-collapse proof
of the God-like variants with `Evil` in place of `G`: an actual Evil-like being exists at `w`
(by `T5` and symmetry) and at every successor `v` (by `T5`); the former has the essence `Evil`
(`T3`), whose necessary implication of `φ` then delivers `φ` at `v`. -/
theorem MC (φ : σ) : ⌊φ →ᵐ □φ⌋ := by
  intro w hφ v hv
  have ⟨x, _, hEx⟩ := T5 v w (Rsymm w v hv)
  have ⟨z, hzv, hEz⟩ := T5 w v hv
  exact (T3 x w hEx).2 (fun _ => φ) hφ v hv z hzv hEz

theorem PosProps : ⌊P (fun _ : e => ⊥ᵐ) ∧ᵐ P (fun x : e => x ≠ᵐ x)⌋ := fun w =>
  ⟨Classical.byContradiction fun hn => let ⟨_, _, _, _, h⟩ := T1 _ w hn; h,
   Classical.byContradiction fun hn => let ⟨_, _, _, _, h⟩ := T1 _ w hn; h rfl⟩

theorem NegProps : ⌊¬ᵐP (fun _ : e => ⊤ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x =ᵐ x)⌋ := fun w =>
  ⟨(A1 _ w).2 (Classical.byContradiction fun hn => let ⟨_, _, _, _, h⟩ := T1 _ w hn; h trivial),
   (A1 _ w).2 (Classical.byContradiction fun hn => let ⟨_, _, _, _, h⟩ := T1 _ w hn; h rfl)⟩

theorem UniqueEss1 (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᴱ y, φ y ↔ᵐ ψ y)⌋ :=
  fun _ ⟨⟨hφx, hφ⟩, ⟨hψx, hψ⟩⟩ v hv y hy => ⟨hφ ψ hψx v hv y hy, hψ φ hφx v hv y hy⟩

-- UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋   -- `nitpick[card i=2]`: countermodel found
example (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ =ᵐ ψ)⌋ := by countermodel

theorem Monoevilism (x y : e) : ⌊Evil x ∧ᵐ Evil y →ᵐ x ≡ᵐ y⌋ :=
  fun _ ⟨hx, hy⟩ Q hQ => hy Q (NegOfEvil hx hQ)

/-- Everything true of every actual Evil-like being at every successor world is non-positive:
by `T2` some successor holds an actual Evil-like being, which has every non-positive property,
and non-positivity is necessary (`A3`).  No frame condition is used. -/
theorem NegP (χ : e → σ) (w : i) (h : ∀ v, w 𝗿 v → ∀ x, x @ᵐ v → Evil x v → χ x v) :
    (¬ᵐ(P χ)) w := fun hp =>
  let ⟨v, hv, x, hxa, hE⟩ := T2 w
  hE ~ᵐχ (A3 ~ᵐχ w (fun hn => (A1 χ w).2 hn hp) v hv) (h v hv x hxa hE)

theorem NisFilter : ⌊Filter (fun φ => ¬ᵐ(P φ))⌋ := fun w =>
  ⟨⟨⟨(NegProps w).1, fun hn => hn (PosProps w).1⟩,
    -- the inclusion holds at `w`; `MC` carries it to the successor worlds, then `A2` applies
    fun φ ψ ⟨hφ, hsub⟩ => A2 φ ψ w ⟨hφ, MC (∀ᴱ x, φ x →ᵐ ψ x) w hsub⟩⟩,
   fun φ ψ ⟨hφ, hψ⟩ => NegP _ w (fun v hv _ _ hE => ⟨hE φ (A3 φ w hφ v hv), hE ψ (A3 ψ w hψ v hv)⟩)⟩

theorem NisUFilter : ⌊UFilter (fun φ => ¬ᵐ(P φ))⌋ := fun w =>
  ⟨NisFilter w, fun φ => (Classical.em ((¬ᵐ(P φ)) w)).imp id
    (fun hnn hp => (A1 φ w).2 hp (Classical.byContradiction hnn))⟩
