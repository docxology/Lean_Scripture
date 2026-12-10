import Scripture.Vedic.Lindenbaum

/-!
# Layer 3 — Canonical-frame foundations for LKu⁺ (Issue #12, step 2 of 4)

World theory and the theory↔semantic bridge lemmas for the canonical-model
completeness argument of Thm. 3, plus the canonical neighbourhood
closures that are verifiable on the *full* world set.

Status against the four-step plan of Issue #12:

1. ✅ Lindenbaum lemma (`Scripture.Vedic.Lindenbaum`, merged);
2. 🔶 this module — world theory, bridge lemmas, and six of the eight
   canonical frame conditions: upward closure of `N_O` (AP1), downward
   closure of `N_F` (AP2), completeness of `N_O` (AP3O), disjointness of
   `N_O`/`N_F` (AP4), upward closure of `N_E` (AK7), nonemptiness of
   `N_E` (AK8) — plus the AP6 kernel of the `inter` condition
   (`ap6_step`; the full condition is closed in `Scripture.Vedic.LKuInter`);
3. 🔶 `complF` and the truth lemma
   `Sat F V φ w ↔ φ ∈ w` are handled in `Scripture.Vedic.LKuCanonicalModel`
   over the *generated submodel* (the `URel`-class of the countermodel
   world, `URel w v := ∀ ψ, univ ψ ∈ w → ψ ∈ v`).  The class-closure
   problem flagged in an earlier revision is solved there: `URel` is an
   equivalence relation on the full world set (T, 5, 4), so Lindenbaum
   extensions land in the class by transitivity, and class-universal
   membership reflects into `univ`-membership.  `complF` closes by
   complement exhaustion; `complO`, `disj`, `upO`, `downF`, `upE`, `nonE`
   transfer.  The `inter` condition is closed in `Scripture.Vedic.LKuInter`:
   its `dia`-witness is derivable from (AP1)+(AP3O) (`dia_and_mem_of_ob_top`),
   the condition's nonemptiness premise is redundant (`inter_hyp_redundant`),
   and it holds on the full world set (`canonNo_inter`) and on the generated
   submodel (`classFrame_inter`).
4. 🔜 completeness `Valid φ → Deriv φ` — reduced in
   `LKuCanonicalModel` to `complF`, the class-frame transfer, and the
   truth lemma; `inter` no longer blocks it.

No declaration below carries a `sorry`.
-/

namespace Scripture.Vedic.LKuCanonical

open Scripture.Vedic.LKu
open Scripture.Vedic.Lindenbaum

/-! ## Propositional tautologies

Each is discharged by evaluating `propEval` under an arbitrary Boolean
assignment, in the style of `Scripture.Vedic.Lindenbaum.taut_imp_imp`. -/

private theorem bool_cases (b : Bool) : b = true ∨ b = false := by
  cases b <;> simp

/-- `¬φ → (φ → ⊥)`. -/
theorem taut_neg_mp {φ : Formula} : Taut (.imp (.neg φ) (.imp φ .bot)) := by
  intro f
  simp only [propEval, Formula.neg]
  rcases bool_cases (propEval f φ) with hφ | hφ <;> simp [hφ]

/-- `A → (¬A → ⊥)`. -/
theorem taut_mp_neg {A : Formula} : Taut (.imp A (.imp (.neg A) .bot)) := by
  intro f
  simp only [propEval, Formula.neg]
  rcases bool_cases (propEval f A) with hA | hA <;> simp [hA]

/-- `¬(φ → ψ) → φ`. -/
theorem taut_negimp_left {φ ψ : Formula} : Taut (.imp (.neg (.imp φ ψ)) φ) := by
  intro f
  simp only [propEval, Formula.neg]
  rcases bool_cases (propEval f φ) with hφ | hφ <;>
    rcases bool_cases (propEval f ψ) with hψ | hψ <;> simp [hφ, hψ]

/-- `¬(φ → ψ) → ¬ψ`. -/
theorem taut_negimp_rightneg {φ ψ : Formula} :
    Taut (.imp (.neg (.imp φ ψ)) (.neg ψ)) := by
  intro f
  simp only [propEval, Formula.neg]
  rcases bool_cases (propEval f φ) with hφ | hφ <;>
    rcases bool_cases (propEval f ψ) with hψ | hψ <;> simp [hφ, hψ]

/-- Double negation elimination: `¬¬φ → φ`. -/
theorem taut_dne {φ : Formula} : Taut (.imp (.neg (.neg φ)) φ) := by
  intro f
  simp only [propEval, Formula.neg]
  rcases bool_cases (propEval f φ) with hφ | hφ <;> simp [hφ]

/-- Conjunction introduction, curried: `φ → (ψ → φ ∧ ψ)`. -/
theorem taut_and_intro {a b : Formula} : Taut (.imp a (.imp b (.and a b))) := by
  intro f
  simp only [propEval, Formula.and, Formula.neg]
  rcases bool_cases (propEval f a) with ha | ha <;>
    rcases bool_cases (propEval f b) with hb | hb <;> simp [ha, hb]

/-- First projection: `φ ∧ ψ → φ`. -/
theorem taut_and_left {a b : Formula} : Taut (.imp (.and a b) a) := by
  intro f
  simp only [propEval, Formula.and, Formula.neg]
  rcases bool_cases (propEval f a) with ha | ha <;>
    rcases bool_cases (propEval f b) with hb | hb <;> simp [ha, hb]

/-- Second projection: `φ ∧ ψ → ψ`. -/
theorem taut_and_right {a b : Formula} : Taut (.imp (.and a b) b) := by
  intro f
  simp only [propEval, Formula.and, Formula.neg]
  rcases bool_cases (propEval f a) with ha | ha <;>
    rcases bool_cases (propEval f b) with hb | hb <;> simp [ha, hb]

/-! ## Derivation-level helpers -/

/-- Conjunction introduction at the level of `Deriv`. -/
theorem deriv_and {a b : Formula} (ha : Deriv a) (hb : Deriv b) :
    Deriv (.and a b) :=
  Deriv.mp (Deriv.mp (Deriv.taut taut_and_intro) ha) hb

/-! ## Worlds -/

/-- A maximal consistent set of formulas: consistent and complete. -/
structure World where
  /-- The underlying set of formulas. -/
  set : Formula → Prop
  /-- Consistency: `⊥` is not derivable from the members. -/
  cons : Consistent set
  /-- Completeness: every formula or its negation is a member. -/
  max : ∀ φ, set φ ∨ set (Formula.neg φ)

instance : Membership Formula World := ⟨fun w => w.set⟩

/-- Worlds are closed under derivability from their members. -/
theorem World.closed {w : World} {φ : Formula} (h : Proves w.set φ) : w.set φ := by
  by_cases hw : w.set φ
  · exact hw
  · have hn : w.set (Formula.neg φ) := (w.max φ).resolve_left hw
    have hbot : Proves w.set Formula.bot :=
      .mp (.mp (.ax (Deriv.taut taut_mp_neg)) h) (.hyp hn)
    exact absurd hbot w.cons

/-- Every theorem is a member of every world. -/
theorem World.mem_thm (w : World) {φ : Formula} (h : Deriv φ) : w.set φ :=
  w.closed (.ax h)

/-- Closure under modus ponens inside a world. -/
theorem World.mp_mem {w : World} {a b : Formula} (himp : w.set (.imp a b))
    (ha : w.set a) : w.set b :=
  w.closed (.mp (.hyp himp) (.hyp ha))

/-- Conjunction introduction inside a world. -/
theorem World.and_mem {w : World} {a b : Formula} (ha : w.set a) (hb : w.set b) :
    w.set (.and a b) :=
  w.closed (.mp (.mp (.ax (Deriv.taut taut_and_intro)) (.hyp ha)) (.hyp hb))

/-- First projection inside a world. -/
theorem World.and_left {w : World} {a b : Formula} (h : w.set (.and a b)) : w.set a :=
  w.mp_mem (w.mem_thm (Deriv.taut taut_and_left)) h

/-- Second projection inside a world. -/
theorem World.and_right {w : World} {a b : Formula} (h : w.set (.and a b)) : w.set b :=
  w.mp_mem (w.mem_thm (Deriv.taut taut_and_right)) h

/-- Contradictory members refute a world. -/
theorem World.neg_mp {w : World} {A : Formula} (h1 : w.set A)
    (h2 : w.set (Formula.neg A)) : False :=
  w.cons (.mp (.mp (.ax (Deriv.taut taut_mp_neg)) (.hyp h1)) (.hyp h2))

/-- A world's members form a consistent hypothesis set. -/
theorem mem_consistent {w : World} {φ : Formula} (h : w.set φ) :
    Consistent (fun ψ => ψ = φ) := by
  intro hbot
  exact w.cons (Proves.mono (fun ψ hψ => by rw [hψ]; exact h) hbot)

/-- Empty-hypothesis derivations are theorems (the converse of `Proves.ax`
at the empty hypothesis set). -/
theorem proves_nil {φ : Formula} (h : Proves (fun _ => False) φ) : Deriv φ := by
  induction h with
  | hyp hmem => exact hmem.elim
  | ax hd => exact hd
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2

/-- If `¬φ` is not a theorem then the singleton `{φ}` is consistent. -/
theorem consistent_singleton {φ : Formula} (h : ¬ Deriv (Formula.neg φ)) :
    Consistent (fun ψ => ψ = φ) := by
  intro hbot
  have h1 : Proves (extend (fun _ => False) φ) Formula.bot :=
    Proves.mono (fun ψ hψ => Or.inr hψ) hbot
  exact h (proves_nil (Proves.deduction h1))

/-- Every consistent set is contained in a world. -/
theorem world_of_consistent {S : Formula → Prop} (hS : Consistent S) :
    ∃ w : World, ∀ φ, S φ → w.set φ := by
  obtain ⟨T, hsub, hcons, hmax⟩ := lindenbaum S hS
  exact ⟨⟨T, hcons, hmax⟩, hsub⟩

/-- Consistency of `{¬φ}` is equivalent to `φ` not being a theorem. -/
theorem consistent_neg_iff (φ : Formula) :
    Consistent (fun ψ => ψ = Formula.neg φ) ↔ ¬ Deriv φ := by
  constructor
  · intro hcons hn
    obtain ⟨w, hw⟩ := world_of_consistent hcons
    exact w.neg_mp (w.mem_thm hn) (hw _ rfl)
  · intro hn hbot
    have h1 : Proves (extend (fun _ => False) (Formula.neg φ)) Formula.bot :=
      Proves.mono (fun ψ hψ => Or.inr hψ) hbot
    exact hn (Deriv.mp (Deriv.taut taut_dne) (proves_nil (Proves.deduction h1)))

/-! ## The theory ↔ semantic bridge -/

/-- If `φ → a` is not a theorem, some world contains `φ` and omits `a`. -/
theorem world_countermodel {φ a : Formula} (h : ¬ Deriv (.imp φ a)) :
    ∃ w : World, w.set φ ∧ ¬ w.set a := by
  have hcons : Consistent (fun ψ => ψ = Formula.neg (.imp φ a)) := by
    intro hbot
    have h1 : Proves (extend (fun _ => False) (Formula.neg (.imp φ a))) Formula.bot :=
      Proves.mono (fun ψ hψ => Or.inr hψ) hbot
    -- `Proves ∅ (¬X → ⊥)` is `Deriv (¬¬X)`, hence `Deriv X` by DNE.
    exact h (Deriv.mp (Deriv.taut taut_dne) (proves_nil (Proves.deduction h1)))
  obtain ⟨w, hw⟩ := world_of_consistent hcons
  have hn : w.set (Formula.neg (.imp φ a)) := hw _ rfl
  refine ⟨w, ?_, ?_⟩
  · exact w.mp_mem (w.mem_thm (Deriv.taut taut_negimp_left)) hn
  · intro ha
    exact w.neg_mp ha
      (w.mp_mem (w.mem_thm (Deriv.taut taut_negimp_rightneg)) hn)

/-- Disjointness of theory extensions reflects into theorems. -/
theorem imp_neg_of_disjoint {φ φ' : Formula}
    (h : ∀ w : World, ¬ (w.set φ ∧ w.set φ')) : Deriv (.imp φ (.neg φ')) := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨w, h1, h2⟩ :=
    world_countermodel (φ := φ) (a := Formula.neg φ') hn
  rcases w.max φ' with hmax | hmax
  · exact h w ⟨h1, hmax⟩
  · exact h2 hmax

/-- Theorems preserve disjointness of theory extensions. -/
theorem disjoint_of_imp_neg {φ φ' : Formula} (hd : Deriv (.imp φ (.neg φ'))) :
    ∀ w : World, ¬ (w.set φ ∧ w.set φ') := by
  intro w ⟨h1, h2⟩
  have hneg : w.set (Formula.neg φ') := w.mp_mem (w.mem_thm hd) h1
  exact w.neg_mp h2 hneg

/-- Inclusion of theory extensions reflects into theorems. -/
theorem imp_of_ext_sub {φ a : Formula} (h : ∀ w : World, w.set φ → w.set a) :
    Deriv (.imp φ a) := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨w, h1, h2⟩ := world_countermodel hn
  exact h2 (h w h1)

/-- Theorems preserve inclusions of theory extensions. -/
theorem ext_sub_of_imp {φ a : Formula} (hd : Deriv (.imp φ a)) :
    ∀ w : World, w.set φ → w.set a :=
  fun w h => w.mp_mem (w.mem_thm hd) h

/-- Equal theory extensions reflect into a pair of theorems. -/
theorem imp_pair_of_ext_eq {θ θ' : Formula}
    (h : ∀ w : World, w.set θ ↔ w.set θ') :
    Deriv (.imp θ θ') ∧ Deriv (.imp θ' θ) :=
  ⟨imp_of_ext_sub (fun w hw => (h w).1 hw),
   imp_of_ext_sub (fun w hw => (h w).2 hw)⟩

/-- A formula true at every world is a theorem. -/
theorem deriv_of_universal {φ : Formula} (h : ∀ w : World, w.set φ) : Deriv φ := by
  refine Classical.byContradiction fun hn => ?_
  have hcons := (consistent_neg_iff φ).2 hn
  obtain ⟨w, hw⟩ := world_of_consistent hcons
  exact w.neg_mp (h w) (hw _ rfl)

/-! ## The canonical neighbourhoods (full world set)

`N_O(w)(X, Z)` iff some `O(φ,θ) ∈ w` has `‖φ‖ ⊆ X` and `‖θ‖ = Z`; dually
`N_F` with `X ⊆ ‖φ‖`; `N_E` with `‖φ‖ ⊆ X`. -/

/-- Canonical `N_O`. -/
def canonNo (w : World) (X Z : World → Prop) : Prop :=
  ∃ φ θ, w.set (.ob φ θ) ∧ (∀ v, v.set φ → X v) ∧ (∀ v, v.set θ ↔ Z v)

/-- Canonical `N_F`. -/
def canonNf (w : World) (X Z : World → Prop) : Prop :=
  ∃ φ θ, w.set (.forb φ θ) ∧ (∀ v, X v → v.set φ) ∧ (∀ v, v.set θ ↔ Z v)

/-- Canonical `N_E`. -/
def canonNe (w : World) (X Z : World → Prop) : Prop :=
  ∃ φ θ, w.set (.en φ θ) ∧ (∀ v, v.set φ → X v) ∧ (∀ v, v.set θ ↔ Z v)

/-- AP1 step: `N_O` is upward closed in its first argument. -/
theorem canonNo_up (w : World) {X Z Y : World → Prop}
    (h : canonNo w X Z) (hsub : ∀ v, X v → Y v) : canonNo w Y Z := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  exact ⟨φ, θ, hm, fun v hv => hsub v (hX v hv), hZ⟩

/-- AP2 step: `N_F` is downward closed in its first argument. -/
theorem canonNf_down (w : World) {X Z Y : World → Prop}
    (h : canonNf w X Z) (hsub : ∀ v, Y v → X v) : canonNf w Y Z := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  exact ⟨φ, θ, hm, fun v hv => hX v (hsub v hv), hZ⟩

/-- AP3O step: `N_O` is complete — no `X` and its complement relate to the
same `Z`. -/
theorem canonNo_compl (w : World) {X Z : World → Prop} (h : canonNo w X Z) :
    ¬ canonNo w (fun v => ¬ X v) Z := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  intro h2
  obtain ⟨φ', θ', hm', hX', hZ'⟩ := h2
  -- The two first arguments are disjoint: `‖φ'‖ ⊆ ¬X` and `‖φ‖ ⊆ X`.
  have hdisj : ∀ v : World, ¬ (v.set φ' ∧ v.set φ) := by
    intro v ⟨h1, h2v⟩
    exact hX' v h1 (hX v h2v)
  have hthm1 : Deriv (.imp φ' (.neg φ)) := imp_neg_of_disjoint hdisj
  -- The second arguments coincide: `‖θ‖ = Z = ‖θ'‖`.
  have heq : ∀ v : World, v.set θ ↔ v.set θ' :=
    fun v => (hZ v).trans (hZ' v).symm
  obtain ⟨himp1, himp2⟩ := imp_pair_of_ext_eq heq
  -- AP5 replaces the second argument `θ'` by `θ`.
  have hU2 : w.set (.univ (.and (.imp θ' θ) (.imp θ θ'))) :=
    w.mem_thm (Deriv.nec (deriv_and himp2 himp1))
  have hAP5 : w.set (.ob φ' θ) :=
    w.mp_mem (w.mem_thm (Deriv.ap5O φ' θ' θ)) (w.and_mem hU2 hm')
  -- AP1 lifts `U(φ' → ¬φ)` into `N_O`.
  have hU1 : w.set (.univ (.imp φ' (.neg φ))) := w.mem_thm (Deriv.nec hthm1)
  have hAP1 : w.set (.ob (.neg φ) θ) :=
    w.mp_mem (w.mem_thm (Deriv.ap1 φ' (.neg φ) θ)) (w.and_mem hU1 hAP5)
  -- AP3O refutes the world: it contains both `O(φ,θ)` and `O(¬φ,θ)`.
  have hboth : w.set (.and (.ob φ θ) (.ob (.neg φ) θ)) := w.and_mem hm hAP1
  have hthm3 : w.set (Formula.neg (.and (.ob φ θ) (.ob (.neg φ) θ))) :=
    w.mem_thm (Deriv.ap3O φ θ)
  exact w.neg_mp hboth hthm3

/-- AP4 step: `N_O` and `N_F` are disjoint. -/
theorem canon_disj (w : World) {X Z : World → Prop}
    (ho : canonNo w X Z) (hf : canonNf w X Z) : False := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := ho
  obtain ⟨φ', θ', hm', hX', hZ'⟩ := hf
  -- `‖φ‖ ⊆ X ⊆ ‖φ'‖`, so `φ → φ'` is a theorem.
  have hsub : ∀ v : World, v.set φ → v.set φ' :=
    fun v hv => hX' v (hX v hv)
  have hthm : Deriv (.imp φ φ') := imp_of_ext_sub hsub
  have hU : w.set (.univ (.imp φ φ')) := w.mem_thm (Deriv.nec hthm)
  -- AP2 moves the first argument of `N_F` down: `F(φ', θ') ↝ F(φ, θ')`.
  have hAP2 : w.set (.forb φ θ') :=
    w.mp_mem (w.mem_thm (Deriv.ap2 φ φ' θ')) (w.and_mem hU hm')
  -- AP5 replaces the second argument `θ'` by `θ`.
  have heq : ∀ v : World, v.set θ ↔ v.set θ' :=
    fun v => (hZ v).trans (hZ' v).symm
  obtain ⟨himp1, himp2⟩ := imp_pair_of_ext_eq heq
  have hU2 : w.set (.univ (.and (.imp θ' θ) (.imp θ θ'))) :=
    w.mem_thm (Deriv.nec (deriv_and himp2 himp1))
  have hAP5 : w.set (.forb φ θ) :=
    w.mp_mem (w.mem_thm (Deriv.ap5F φ θ' θ)) (w.and_mem hU2 hAP2)
  -- AP4 refutes the world, which contains both `O(φ,θ)` and `F(φ,θ)`.
  have hboth : w.set (.and (.ob φ θ) (.forb φ θ)) := w.and_mem hm hAP5
  have hthm4 : w.set (Formula.neg (.and (.ob φ θ) (.forb φ θ))) :=
    w.mem_thm (Deriv.ap4 φ θ)
  exact w.neg_mp hboth hthm4

/-- AK7 step: `N_E` is upward closed in its first argument. -/
theorem canonNe_up (w : World) {X Z Y : World → Prop}
    (h : canonNe w X Z) (hsub : ∀ v, X v → Y v) : canonNe w Y Z := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  exact ⟨φ, θ, hm, fun v hv => hsub v (hX v hv), hZ⟩

/-- AK8 step: the first argument of a canonical `N_E` neighbourhood is
nonempty. -/
theorem canonNe_nonempty (w : World) {X Z : World → Prop} (h : canonNe w X Z) :
    ∃ v, X v := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  -- AK8: `w ⊢ en(φ,θ) → dia φ`, and `dia φ = ¬univ(¬φ)`.
  have hdia : w.set (Formula.neg (.univ (Formula.neg φ))) :=
    w.mp_mem (w.mem_thm (Deriv.ak8 φ θ)) hm
  refine Classical.byContradiction fun hnone => ?_
  have hallneg : ∀ v : World, v.set (Formula.neg φ) :=
    fun v => (v.max φ).resolve_left (fun hv => hnone ⟨v, hX v hv⟩)
  have hthm : Deriv (Formula.neg φ) := deriv_of_universal hallneg
  have hU : w.set (.univ (.neg φ)) := w.mem_thm (Deriv.nec hthm)
  exact w.neg_mp hU hdia

/-- AP6 step at a world: if `w` obligates `φ` and `ψ` (towards `⊤`) and
contains `dia (φ ∧ ψ)`, then it obligates `φ ∧ ψ`.  This is the kernel of
the `inter` condition; the full condition additionally needs the `dia`
witness, which only the generated-submodel class provides (see the module
header). -/
theorem ap6_step (w : World) {φ ψ : Formula} (hOb1 : w.set (.ob φ .top))
    (hOb2 : w.set (.ob ψ .top)) (hdia : w.set (.dia (.and φ ψ))) :
    w.set (.ob (.and φ ψ) .top) := by
  have h1 : w.set (.and (.dia (.and φ ψ)) (.and (.ob φ .top) (.ob ψ .top))) :=
    w.and_mem hdia (w.and_mem hOb1 hOb2)
  exact w.mp_mem (w.mem_thm (Deriv.ap6 φ ψ)) h1

end Scripture.Vedic.LKuCanonical
