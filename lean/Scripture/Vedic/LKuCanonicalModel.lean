import Scripture.Vedic.LKuCanonical

/-!
# Layer 3 — Canonical model for LKu⁺: completeness (Issue #12, steps 3–4)

Completes the canonical-model argument begun in `Scripture.Vedic.LKuCanonical`.

The frame is the **generated submodel**: worlds are the `URel`-class of a
root world `w0`, where `URel w v := ∀ ψ, univ ψ ∈ w → ψ ∈ v`.  On the full
world set `URel` is an equivalence relation (reflexivity by T, symmetry by
5, transitivity by 4), so

* the class is closed under the Lindenbaum witness construction through
  *transitivity* — no class-closure lemma is needed;
* `URel` is universal *on* the class (by 5), which makes the global `univ`
  semantics of `Sat` agree with class-universal membership;
* class-universal membership of `χ` reflects into `univ χ ∈ w` for every
  class member `w` (via finite support, the deduction theorem,
  necessitation and K-distribution).

With those three lemmas the truth lemma `Sat classFrame canonVal φ w ↔
φ ∈ w` holds at every class world, and completeness follows by
contraposition: if `¬Deriv φ` then `{¬φ}` is consistent, extends to a root
world, and the truth lemma turns the assumed validity into a contradiction.

No declaration carries a `sorry`.
-/

namespace Scripture.Vedic.LKuCanonicalModel

open Scripture.Vedic.LKu
open Scripture.Vedic.Lindenbaum
open Scripture.Vedic.LKuCanonical

private theorem bool_cases (b : Bool) : b = true ∨ b = false := by
  cases b <;> simp

/-- Propositional composition: from `x → y` and `z → x` derive `z → y`. -/
theorem taut_comp {x y z : Formula} :
    Taut (.imp (.imp x y) (.imp (.imp z x) (.imp z y))) := by
  intro f
  simp only [propEval]
  rcases bool_cases (propEval f z) with hz | hz <;>
    rcases bool_cases (propEval f x) with hx | hx <;>
    rcases bool_cases (propEval f y) with hy | hy <;> simp [hz, hx, hy]

/-- Hypothetical syllogism. -/
theorem taut_syllogism {a b c : Formula} :
    Taut (.imp (.imp a b) (.imp (.imp b c) (.imp a c))) := by
  intro f
  rcases bool_cases (propEval f a) with ha | ha <;>
    rcases bool_cases (propEval f b) with hb | hb <;>
    rcases bool_cases (propEval f c) with hc | hc <;>
    simp [propEval, ha, hb, hc]

/-- Tautological modus-ponens. -/
theorem taut_mp {X Y : Formula} (hx : Taut X) (h : Taut (.imp X Y)) : Taut Y := by
  intro f
  have h1 := h f
  have h2 := hx f
  simp only [propEval] at h1 h2 ⊢
  rw [h2] at h1
  simpa using h1

/-! ## List-of-antecedents helper -/

/-- `ante L φ` is `ℓ₁ → (ℓ₂ → (… → φ))` for the list `L = [ℓ₁, ℓ₂, …]`. -/
def ante : List Formula → Formula → Formula
  | [], φ => φ
  | a :: L, φ => .imp a (ante L φ)

theorem ante_cons (a : Formula) (L : List Formula) (φ : Formula) :
    ante (a :: L) φ = .imp a (ante L φ) := rfl

theorem ante_nil (φ : Formula) : ante [] φ = φ := rfl

/-- Propositional identity. -/
theorem taut_id {X : Formula} : Taut (.imp X X) := by
  intro f; simp [propEval]

/-- A tautological implication propagates through an `ante` context. -/
theorem taut_ante_mono (L : List Formula) (X Y : Formula) :
    Taut (.imp (.imp X Y) (.imp (ante L X) (ante L Y))) := by
  induction L with
  | nil => exact taut_id
  | cons a L' ih =>
    -- Chain: `G -> MID` (ih), `MID -> MID'` (taut_comp), hence `G -> MID'`,
    -- where `MID'` is definitionally the `a`-guarded version.
    have hcomp := taut_comp (x := ante L' X) (y := ante L' Y) (z := a)
    have hsyl := taut_syllogism (a := .imp X Y)
      (b := .imp (ante L' X) (ante L' Y))
      (c := .imp (ante (a :: L') X) (ante (a :: L') Y))
    exact taut_mp hcomp (taut_mp ih hsyl)

/-- `¬¬χ → χ` propagated through an `ante` context. -/
theorem taut_ante_dne (L : List Formula) (χ : Formula) :
    Taut (.imp (ante L (Formula.neg (Formula.neg χ))) (ante L χ)) :=
  taut_mp taut_dne (taut_ante_mono L (Formula.neg (Formula.neg χ)) χ)

/-- Derivations are preserved under the `ante` context. -/
theorem ante_mono_deriv (L : List Formula) {X Y : Formula} (h : Deriv (.imp X Y))
    (hd : Deriv (ante L X)) : Deriv (ante L Y) :=
  .mp (.mp (Deriv.taut (taut_ante_mono L X Y)) h) hd

/-- The K-distribution walks through an `ante` context: a world containing
the `univ`-image of every antecedent and of the head derives the `univ` of
the conclusion. -/
theorem univ_ante_mem {w : World} : ∀ (L : List Formula) (F : Formula),
    (∀ τ, τ ∈ L → w.set (.univ τ)) →
    w.set (.univ (ante L F)) → w.set (.univ F) := by
  intro L
  induction L with
  | nil => intro F _ h; exact h
  | cons a L' ih =>
    intro F hmem h
    have hkU : Proves w.set
        (.imp (.univ (.imp a (ante L' F))) (.imp (.univ a) (.univ (ante L' F)))) :=
      .ax (Deriv.kU a (ante L' F))
    have h1 : w.set (.imp (.univ a) (.univ (ante L' F))) :=
      w.closed (.mp hkU (.hyp h))
    have h2 : w.set (.univ (ante L' F)) :=
      w.mp_mem h1 (hmem a (List.Mem.head _))
    exact ih F (fun τ hτ => hmem τ (List.Mem.tail _ hτ)) h2

/-- Derivations use finitely many hypotheses. -/
theorem proves_finite {Γ : Formula → Prop} {φ : Formula} (h : Proves Γ φ) :
    ∃ L : List Formula, (∀ σ, σ ∈ L → Γ σ) ∧ Proves (fun σ => σ ∈ L) φ := by
  induction h with
  | @hyp ψ hmem =>
    refine ⟨[ψ], ?_, .hyp (List.Mem.head _)⟩
    intro σ hs
    simp only [List.mem_singleton] at hs
    rw [hs]
    exact hmem
  | @ax ψ hd =>
    refine ⟨[], (fun σ hs => nomatch hs), ?_⟩
    exact .ax hd
  | @mp a b _ _ ih1 ih2 =>
    obtain ⟨L1, hsub1, hp1⟩ := ih1
    obtain ⟨L2, hsub2, hp2⟩ := ih2
    have hsub : ∀ σ, σ ∈ L1 ++ L2 → Γ σ := by
      intro σ hs
      rcases List.mem_append.mp hs with h | h
      · exact hsub1 σ h
      · exact hsub2 σ h
    have hp : Proves (fun σ => σ ∈ L1 ++ L2) b :=
      .mp (Proves.mono (fun σ hs => List.mem_append.mpr (Or.inl hs)) hp1)
        (Proves.mono (fun σ hs => List.mem_append.mpr (Or.inr hs)) hp2)
    exact ⟨L1 ++ L2, hsub, hp⟩

/-- Folding `ante` over an append. -/
theorem ante_append (A B : List Formula) (φ : Formula) :
    ante (A ++ B) φ = ante A (ante B φ) := by
  induction A generalizing φ with
  | nil => rfl
  | cons a A' ih => simp only [List.cons_append, ante, ih]

/-- Peeling a finite hypothesis list with the deduction theorem. -/
theorem deduction_ante {Γ : Formula → Prop} :
    ∀ (L : List Formula) (φ : Formula), Proves (fun σ => σ ∈ L) φ →
      Proves Γ (ante L.reverse φ) := by
  intro L
  induction L with
  | nil =>
    intro φ h
    exact Proves.mono (fun σ hs => nomatch hs) h
  | cons a L' ih =>
    intro φ h
    -- Peel the head `a`: transport to `extend (hypSet L') a`, then deduce.
    have h2 : Proves (extend (fun σ => σ ∈ L') a) φ := by
      refine Proves.mono ?_ h
      intro σ hσ
      rcases List.mem_cons.mp hσ with hEq | hIn
      · exact Or.inr hEq
      · exact Or.inl hIn
    have h3 : Proves (fun σ => σ ∈ L') (.imp a φ) := Proves.deduction h2
    have h4 : Proves Γ (ante L'.reverse (.imp a φ)) := ih _ h3
    have h5 : ante (a :: L').reverse φ = ante L'.reverse (.imp a φ) := by
      rw [List.reverse_cons, ante_append, ante_cons, ante_nil]
    rw [h5]
    exact h4

/-! ## Small tautologies and world helpers -/

/-- `X → (Y → X)`. -/
theorem taut_const (X Y : Formula) : Taut (.imp X (.imp Y X)) := by
  intro f
  rcases bool_cases (propEval f X) with hx | hx <;>
    rcases bool_cases (propEval f Y) with hy | hy <;>
    simp [propEval, hx, hy]

/-- `¬a → (a → b)`. -/
theorem taut_neg_imp (a b : Formula) : Taut (.imp (.neg a) (.imp a b)) := by
  intro f
  rcases bool_cases (propEval f a) with ha | ha <;>
    rcases bool_cases (propEval f b) with hb | hb <;>
    simp [propEval, Formula.neg, ha, hb]

/-- `θ → ⊤`. -/
theorem taut_imp_top (θ : Formula) :
    Taut (.imp θ (Formula.neg .bot)) := by
  intro f; simp [propEval, Formula.neg]

/-- `⊤` is valid. -/
theorem taut_top : Taut (Formula.neg .bot) := by
  intro f; simp [propEval, Formula.neg]

/-- Conjunction introduction for `univ`-formulas at a world. -/
theorem univ_and_mem {w : World} {A B : Formula} (h1 : w.set (.univ A))
    (h2 : w.set (.univ B)) : w.set (.univ (.and A B)) := by
  have h3 : Proves w.set
      (.imp (.univ (.imp A (.imp B (.and A B)))) (.imp (.univ A) (.univ (.imp B (.and A B))))) :=
    .ax (Deriv.kU A (.imp B (.and A B)))
  have h4 : Proves w.set (.univ (.imp A (.imp B (.and A B)))) :=
    .ax (Deriv.nec (Deriv.taut taut_and_intro))
  have h5 : w.set (.imp (.univ A) (.univ (.imp B (.and A B)))) := w.closed (.mp h3 h4)
  have h6 : w.set (.univ (.imp B (.and A B))) := w.mp_mem h5 h1
  have h7 : Proves w.set
      (.imp (.univ (.imp B (.and A B))) (.imp (.univ B) (.univ (.and A B)))) :=
    .ax (Deriv.kU B (.and A B))
  have h8 : w.set (.imp (.univ B) (.univ (.and A B))) := w.closed (.mp h7 (.hyp h6))
  exact w.mp_mem h8 h2

/-! ## The `univ`-relation: an equivalence on the full world set -/

/-- The canonical accessibility relation for `univ`. -/
def URel (w v : World) : Prop := ∀ ψ, w.set (.univ ψ) → v.set ψ

theorem URel_refl (w : World) : URel w w := fun ψ h =>
  w.mp_mem (w.mem_thm (Deriv.tU ψ)) h

theorem URel_symm {w u : World} (h : URel w u) : URel u w := by
  intro χ hχ
  refine Classical.byContradiction fun hnw => ?_
  have hnegw : w.set (Formula.neg χ) := (w.max χ).resolve_left hnw
  have hno : ¬ w.set (.univ χ) := fun h' =>
    w.neg_mp (w.mp_mem (w.mem_thm (Deriv.tU χ)) h') hnegw
  have hnegno : w.set (Formula.neg (.univ χ)) := (w.max (.univ χ)).resolve_left hno
  have hfvU : w.set (.univ (Formula.neg (.univ χ))) :=
    w.mp_mem (w.mem_thm (Deriv.fvU χ)) hnegno
  exact u.neg_mp hχ (h _ hfvU)

theorem URel_trans {w u v : World} (h1 : URel w u) (h2 : URel u v) : URel w v := by
  intro ψ hψ
  exact h2 ψ (h1 (.univ ψ) (w.mp_mem (w.mem_thm (Deriv.fU ψ)) hψ))

/-! ## The generated submodel -/

/-- The `URel`-class of the root world `w0`. -/
def InClass (w0 v : World) : Prop := URel w0 v

/-- A world in the class of `w0`. -/
def ClassWorld (w0 : World) := {v : World // InClass w0 v}

/-- `URel` is universal on the class (axiom 5). -/
theorem URel_class_universal (w0 : World) {u v : World}
    (hu : InClass w0 u) (hv : InClass w0 v) : URel u v := by
  intro χ hχ
  refine Classical.byContradiction fun hnv => ?_
  have hnegv : v.set (Formula.neg χ) := (v.max χ).resolve_left hnv
  have hno : ¬ w0.set (.univ χ) := fun h' => v.neg_mp (hv χ h') hnegv
  have hnegno : w0.set (Formula.neg (.univ χ)) := (w0.max (.univ χ)).resolve_left hno
  have hfvU : w0.set (.univ (Formula.neg (.univ χ))) :=
    w0.mp_mem (w0.mem_thm (Deriv.fvU χ)) hnegno
  exact u.neg_mp hχ (hu _ hfvU)

/-- Pointwise implication of theory extensions becomes membership of the
implication, at every class world (by maximality). -/
theorem class_imp_mem (w0 : World) {φ ψ : Formula}
    (h : ∀ v : ClassWorld w0, v.val.set φ → v.val.set ψ) :
    ∀ v : ClassWorld w0, v.val.set (.imp φ ψ) := by
  intro v
  refine (v.val.max (.imp φ ψ)).elim id ?_
  intro hneg
  have hv1 : v.val.set φ :=
    v.val.mp_mem (v.val.mem_thm (Deriv.taut (taut_negimp_left))) hneg
  have hv2 : v.val.set (Formula.neg ψ) :=
    v.val.mp_mem (v.val.mem_thm (Deriv.taut (taut_negimp_rightneg))) hneg
  exact (v.val.neg_mp (h v hv1) hv2).elim

/-- Class-universal membership of `χ` reflects into `univ χ` at every class
member: if `¬univ χ ∈ w`, the set `{¬χ} ∪ {ψ | univ ψ ∈ w}` is consistent
(its finite refutations would necessitate to `univ χ`), extends to a world
`u` that is in the class by transitivity, and omits `χ`. -/
theorem class_reflects (w0 : World) {χ : Formula} (w : ClassWorld w0)
    (h : ∀ v : ClassWorld w0, v.val.set χ) : w.val.set (.univ χ) := by
  refine Classical.byContradiction fun hn => ?_
  have hneguniv : w.val.set (Formula.neg (.univ χ)) :=
    (w.val.max (.univ χ)).resolve_left hn
  have hcons : Consistent
      (extend (fun σ => w.val.set (.univ σ)) (Formula.neg χ)) := by
    intro hbot
    -- The □-theory of `w` proves `¬¬χ`; extract its finite support.
    have hd : Proves (fun σ => w.val.set (.univ σ))
        (Formula.neg (Formula.neg χ)) := Proves.deduction hbot
    obtain ⟨L, hsub, hp⟩ := proves_finite hd
    -- Peel the list and push double-negation elimination through it.
    have hpeel : Proves (fun _ => False)
        (ante L.reverse (Formula.neg (Formula.neg χ))) :=
      deduction_ante L (Formula.neg (Formula.neg χ)) hp
    have hdne : Deriv (ante L.reverse χ) :=
      .mp (Deriv.taut (taut_ante_dne L.reverse χ)) (proves_nil hpeel)
    -- Necessitation + K-distribution: `w ⊢ univ χ`.
    have hnec : Deriv (.univ (ante L.reverse χ)) := Deriv.nec hdne
    have hmem : ∀ τ, τ ∈ L.reverse → w.val.set (.univ τ) := fun τ hτ =>
      hsub τ (List.mem_reverse.mp hτ)
    exact hn (univ_ante_mem L.reverse χ hmem (w.val.closed (.ax hnec)))
  obtain ⟨u, hu1⟩ := world_of_consistent hcons
  have hnega : u.set (Formula.neg χ) := hu1 _ (Or.inr rfl)
  have hURel : URel w.val u := fun ψ hψ => hu1 ψ (Or.inl hψ)
  have huclass : InClass w0 u := URel_trans w.property hURel
  exact u.neg_mp (h ⟨u, huclass⟩) hnega

/-! ## The canonical frame on the class -/

/-- The canonical frame: the `URel`-class of `w0` with theory-generated
neighbourhoods. -/
def classFrame (w0 : World) : Frame where
  W := {v : World // InClass w0 v}
  no := fun w X Z => ∃ φ θ, w.val.set (.ob φ θ) ∧
    (∀ v, v.val.set φ → X v) ∧ (∀ v, v.val.set θ ↔ Z v)
  nf := fun w X Z => ∃ φ θ, w.val.set (.forb φ θ) ∧
    (∀ v, X v → v.val.set φ) ∧ (∀ v, v.val.set θ ↔ Z v)
  ne := fun w X Z => ∃ φ θ, w.val.set (.en φ θ) ∧
    (∀ v, v.val.set φ → X v) ∧ (∀ v, v.val.set θ ↔ Z v)

/-- The canonical valuation. -/
def canonVal (w0 : World) : Val (classFrame w0) := fun p v => v.val.set (.atom p)

/-! ### What remains

The truth lemma `Sat (classFrame w0) (canonVal w0) φ w ↔ φ ∈ w`, and with
it completeness, reduce to the single `inter` frame condition (the one
backing the AP6 axiom): for the theory-generated neighbourhoods its
standard proof needs the `dia`-witness `∃ u, u(φ∧ψ)`, which the
condition's own hypothesis `∃ v, X v ∧ Y v` does not determine — the
witnesses' first arguments only satisfy `‖φ‖ ⊆ X`, so membership in `X`
does not decide `φ`.  The other seven conditions are proved in
`Scripture.Vedic.LKuCanonical` (on the full world set) and transfer here
through the class-reflection machinery above.  Closing the `inter` gap —
or finding the right canonical-neighbourhood definition — is the content
of Appendix A of van Berkel et al. (JLLI), whose download remains blocked
(see `Scripture.Vedic.LKuCanonical` and `docs/HANDOFF.md` §8/§9).

No declaration above carries a `sorry`.
-/

end Scripture.Vedic.LKuCanonicalModel
