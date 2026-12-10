import Scripture.Vedic.LKuInter

set_option autoImplicit false

/-!
# Layer 3 — completeness of LKu⁺ (Issue #12, step 4 of 4)

This module closes the canonical-model argument for Thm. 3 of van Berkel,
Ciabattoni, Freschi, Gulisano & Olszewski, *Deontic Paradoxes in Mīmāṃsā
Logics: There and Back Again*, JLLI 32 (2023).  `Scripture.Vedic.LKuCanonical`
verified the world theory and the bridge lemmas, and proved seven of the eight
frame conditions on the *full* canonical world set plus the AP6 kernel;
`Scripture.Vedic.LKuCanonicalModel` built the generated submodel
`classFrame w0` (the `URel`-class of `w0`), showed that `URel` is universal on
the class, and that class-universal membership reflects into `univ`-membership
(`class_reflects`); `Scripture.Vedic.LKuInter` closed the `inter` condition
there (`classFrame_inter`).

The remaining pieces, all delivered below:

1. **Class transfer** of the seven full-world conditions to `classFrame w0`,
   one lemma each: `classFrame_upO`, `classFrame_downF`,
   `classFrame_complO`, `classFrame_disj`, `classFrame_upE`,
   `classFrame_nonE`, plus the complement-exhaustion argument
   `classFrame_complF` (the dual of `complO`; it was not available on the full
   world set either).  The structural conditions (`upO`, `downF`, `upE`)
   repack the witnesses unchanged.  The ones that reason through
   derivability (`complO`, `complF`, `disj`, `nonE`) replace the full-world
   step `deriv_of_universal + nec` by `class_imp_mem + class_reflects`:
   pointwise implications on the class become `univ`-memberships at `w`, and
   the world-level axiom steps (AP1–AP5, AP6, AK7, AK8) then run verbatim.
2. **`classFrame_LKuFrame`**: `classFrame w0` satisfies all eight frame
   conditions, assembled from (1) and `LKuInter.classFrame_inter`.
3. **The truth lemma** `truth_lemma`: `Sat (classFrame w0) (canonVal w0) φ w`
   iff `φ ∈ w`, for every class world `w`, by induction on `φ`.  The `ob`,
   `forb`, `en` cases use `class_imp_mem + class_reflects` to turn the
   neighbourhood witnesses' subset/equality conditions (which hold only on
   the class) into the `univ`-premises of AP1/AP2/AK7 and AP5.
4. **Completeness** `completeness : Valid φ → Deriv φ`, contrapositive:
   `¬Deriv φ` makes `{¬φ}` consistent (`consistent_neg_iff`), Lindenbaum
   extends it to a root world `w0`, the truth lemma turns validity at
   `classFrame w0` into `φ ∈ w0`, contradicting `¬φ ∈ w0`.  The intermediate
   statement `satisfiable_of_consistent` records the semantic half: every
   consistent set is satisfied at the canonical model.

Layer: **L3**.  No declaration carries a `sorry`.
-/

namespace Scripture.Vedic.LKuCompleteness

open Scripture.Vedic.LKu
open Scripture.Vedic.Lindenbaum
open Scripture.Vedic.LKuCanonical
open Scripture.Vedic.LKuCanonicalModel
open Scripture.Vedic.LKuInter

/-! ## Class transfer of the frame conditions

Each lemma is stated in the exact shape of an `LKuFrame` field specialized to
`classFrame w0`, so that they assemble directly in `classFrame_LKuFrame`.
-/

/-- (i) upward closure of `N_O` transfers verbatim: the witness formulas and
their subset condition are unchanged. -/
theorem classFrame_upO (w0 : World) (w : ClassWorld w0) (X Z Y : ClassWorld w0 → Prop)
    (h : (classFrame w0).no w X Z) (hsub : ∀ v, X v → Y v) :
    (classFrame w0).no w Y Z := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  exact ⟨φ, θ, hm, fun v hv => hsub v (hX v hv), hZ⟩

/-- (ii) downward closure of `N_F` transfers verbatim. -/
theorem classFrame_downF (w0 : World) (w : ClassWorld w0) (X Z Y : ClassWorld w0 → Prop)
    (h : (classFrame w0).nf w X Z) (hsub : ∀ v, Y v → X v) :
    (classFrame w0).nf w Y Z := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  exact ⟨φ, θ, hm, fun v hv => hX v (hsub v hv), hZ⟩

/-- (vi) upward closure of `N_E` transfers verbatim. -/
theorem classFrame_upE (w0 : World) (w : ClassWorld w0) (X Z Y : ClassWorld w0 → Prop)
    (h : (classFrame w0).ne w X Z) (hsub : ∀ v, X v → Y v) :
    (classFrame w0).ne w Y Z := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  exact ⟨φ, θ, hm, fun v hv => hsub v (hX v hv), hZ⟩

/-- (iii) completeness of `N_O`, transferred to the class.  Two canonical
`N_O`-neighbourhoods give witnesses `φ`, `φ'` whose extensions are disjoint
on the class; the class-universal `¬(φ' ∧ φ)` reflects to `univ`-membership,
(K) turns it into `univ (φ' → ¬φ)`, AP5 aligns the second arguments, AP1
moves the obligation to `¬φ`, and AP3O refutes the world. -/
theorem classFrame_complO (w0 : World) (w : ClassWorld w0) (X Y : ClassWorld w0 → Prop)
    (h1 : (classFrame w0).no w X Y) :
    ¬ (classFrame w0).no w (fun v => ¬ X v) Y := by
  intro h2
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h1
  obtain ⟨φ', θ', hm', hX', hZ'⟩ := h2
  -- The two first arguments are disjoint on the class.
  have hdisj : ∀ v : ClassWorld w0, v.val.set (Formula.neg (.and φ' φ)) := by
    intro v
    refine (v.val.max (.and φ' φ)).resolve_left ?_
    intro hboth
    exact hX' v (v.val.and_left hboth) (hX v (v.val.and_right hboth))
  have hUdisj : w.val.set (.univ (Formula.neg (.and φ' φ))) := class_reflects w0 w hdisj
  -- `¬(φ' ∧ φ) → (φ' → ¬φ)` through (K) and double-negation elimination.
  have hK : w.val.set (.imp (.univ (Formula.neg (.and φ' φ)))
      (.univ (.imp φ' (.neg φ)))) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.kU (.neg (.and φ' φ)) (.imp φ' (.neg φ))))
      (w.val.mem_thm (Deriv.nec (Deriv.taut (taut_dne (φ := .imp φ' (.neg φ))))))
  have hUimp : w.val.set (.univ (.imp φ' (.neg φ))) := w.val.mp_mem hK hUdisj
  -- The second arguments coincide on the class, hence are `univ`-equivalent.
  have hiff : ∀ v : ClassWorld w0, v.val.set θ ↔ v.val.set θ' :=
    fun v => (hZ v).trans (hZ' v).symm
  have himpθθ' : ∀ v : ClassWorld w0, v.val.set (.imp θ θ') :=
    class_imp_mem w0 (fun v hv => (hiff v).1 hv)
  have himpθ'θ : ∀ v : ClassWorld w0, v.val.set (.imp θ' θ) :=
    class_imp_mem w0 (fun v hv => (hiff v).2 hv)
  have hUand : w.val.set (.univ (.and (.imp θ' θ) (.imp θ θ'))) :=
    univ_and_mem (class_reflects w0 w himpθ'θ) (class_reflects w0 w himpθθ')
  -- AP5 aligns `θ'` with `θ`, AP1 lifts `φ' → ¬φ` into `N_O`, AP3O refutes.
  have hAP5 : w.val.set (.ob φ' θ) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap5O φ' θ' θ)) (w.val.and_mem hUand hm')
  have hAP1 : w.val.set (.ob (.neg φ) θ) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap1 φ' (.neg φ) θ)) (w.val.and_mem hUimp hAP5)
  exact w.val.neg_mp (w.val.and_mem hm hAP1) (w.val.mem_thm (Deriv.ap3O φ θ))

/-- (iv) completeness of `N_F`, transferred to the class: the complement
exhaustion argument.  From `X ⊆ ‖φ‖` and `¬X ⊆ ‖φ'‖` every class world
satisfying `¬φ` satisfies `φ'`; reflecting `univ (¬φ → φ')`, AP2 moves the
forbidding `φ'` down to `¬φ`, AP5 aligns the second arguments, and AP3F
refutes the world. -/
theorem classFrame_complF (w0 : World) (w : ClassWorld w0) (X Y : ClassWorld w0 → Prop)
    (h1 : (classFrame w0).nf w X Y) :
    ¬ (classFrame w0).nf w (fun v => ¬ X v) Y := by
  intro h2
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h1
  obtain ⟨φ', θ', hm', hX', hZ'⟩ := h2
  -- `X ⊆ ‖φ‖` and `¬X ⊆ ‖φ'‖` make `¬φ` imply `φ'` on the class.
  have hsub : ∀ v : ClassWorld w0, v.val.set (Formula.neg φ) → v.val.set φ' := by
    intro v hv
    refine Classical.byContradiction fun hn' => ?_
    have hnφ : ¬ v.val.set φ := fun hφ => v.val.neg_mp hφ hv
    exact hn' (hX' v (fun hXv => hnφ (hX v hXv)))
  have himp : ∀ v : ClassWorld w0, v.val.set (.imp (.neg φ) φ') :=
    class_imp_mem w0 hsub
  have hU : w.val.set (.univ (.imp (.neg φ) φ')) := class_reflects w0 w himp
  have hAP2 : w.val.set (.forb (.neg φ) θ') :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap2 (.neg φ) φ' θ')) (w.val.and_mem hU hm')
  have hiff : ∀ v : ClassWorld w0, v.val.set θ ↔ v.val.set θ' :=
    fun v => (hZ v).trans (hZ' v).symm
  have himpθθ' : ∀ v : ClassWorld w0, v.val.set (.imp θ θ') :=
    class_imp_mem w0 (fun v hv => (hiff v).1 hv)
  have himpθ'θ : ∀ v : ClassWorld w0, v.val.set (.imp θ' θ) :=
    class_imp_mem w0 (fun v hv => (hiff v).2 hv)
  have hUand : w.val.set (.univ (.and (.imp θ' θ) (.imp θ θ'))) :=
    univ_and_mem (class_reflects w0 w himpθ'θ) (class_reflects w0 w himpθθ')
  have hAP5 : w.val.set (.forb (.neg φ) θ) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap5F (.neg φ) θ' θ)) (w.val.and_mem hUand hAP2)
  exact w.val.neg_mp (w.val.and_mem hm hAP5) (w.val.mem_thm (Deriv.ap3F φ θ))

/-- (v') disjointness of `N_O` and `N_F`, transferred to the class: the
witness extensions satisfy `‖φ‖ ⊆ X ⊆ ‖φ'‖`, so `φ → φ'` is class-universal;
reflection and (K)-free necessitation give AP2, AP5 aligns the second
arguments, and AP4 refutes the world. -/
theorem classFrame_disj (w0 : World) (w : ClassWorld w0) (X Z : ClassWorld w0 → Prop)
    (ho : (classFrame w0).no w X Z) (hf : (classFrame w0).nf w X Z) : False := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := ho
  obtain ⟨φ', θ', hm', hX', hZ'⟩ := hf
  have hsub : ∀ v : ClassWorld w0, v.val.set φ → v.val.set φ' :=
    fun v hv => hX' v (hX v hv)
  have himp : ∀ v : ClassWorld w0, v.val.set (.imp φ φ') := class_imp_mem w0 hsub
  have hU : w.val.set (.univ (.imp φ φ')) := class_reflects w0 w himp
  have hAP2 : w.val.set (.forb φ θ') :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap2 φ φ' θ')) (w.val.and_mem hU hm')
  have hiff : ∀ v : ClassWorld w0, v.val.set θ ↔ v.val.set θ' :=
    fun v => (hZ v).trans (hZ' v).symm
  have himpθθ' : ∀ v : ClassWorld w0, v.val.set (.imp θ θ') :=
    class_imp_mem w0 (fun v hv => (hiff v).1 hv)
  have himpθ'θ : ∀ v : ClassWorld w0, v.val.set (.imp θ' θ) :=
    class_imp_mem w0 (fun v hv => (hiff v).2 hv)
  have hUand : w.val.set (.univ (.and (.imp θ' θ) (.imp θ θ'))) :=
    univ_and_mem (class_reflects w0 w himpθ'θ) (class_reflects w0 w himpθθ')
  have hAP5 : w.val.set (.forb φ θ) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap5F φ θ' θ)) (w.val.and_mem hUand hAP2)
  exact w.val.neg_mp (w.val.and_mem hm hAP5) (w.val.mem_thm (Deriv.ap4 φ θ))

/-- (vii) nonemptiness of the first argument of `N_E`, transferred to the
class: AK8 gives `◊φ ∈ w`; if no class world satisfied `X`, maximality would
put `¬φ` at every class world, reflection would give `univ (¬φ) ∈ w`, and
`◊φ = ¬univ (¬φ)` would be contradicted. -/
theorem classFrame_nonE (w0 : World) (w : ClassWorld w0) (X Y : ClassWorld w0 → Prop)
    (h : (classFrame w0).ne w X Y) : ∃ v, X v := by
  obtain ⟨φ, θ, hm, hX, hZ⟩ := h
  have hdia : w.val.set (Formula.neg (.univ (Formula.neg φ))) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ak8 φ θ)) hm
  refine Classical.byContradiction fun hnone => ?_
  have hall : ∀ v : ClassWorld w0, v.val.set (Formula.neg φ) := by
    intro v
    refine (v.val.max φ).resolve_left ?_
    intro hv
    exact hnone ⟨v, hX v hv⟩
  have hU : w.val.set (.univ (Formula.neg φ)) := class_reflects w0 w hall
  exact w.val.neg_mp hU hdia

/-! ## The canonical frame is an LKu⁺-frame -/

/-- All eight frame conditions hold on the generated submodel: (i)–(iv),
(v′), (vii) by class transfer, (v) (`inter`) by
`Scripture.Vedic.LKuInter.classFrame_inter`. -/
theorem classFrame_LKuFrame (w0 : World) : LKuFrame (classFrame w0) where
  upO := classFrame_upO w0
  downF := classFrame_downF w0
  complO := classFrame_complO w0
  complF := classFrame_complF w0
  disj := classFrame_disj w0
  inter := classFrame_inter w0
  upE := classFrame_upE w0
  nonE := classFrame_nonE w0

/-! ## The truth lemma -/

/-- **The truth lemma on the canonical model.**  For every world `w` in the
`URel`-class of `w0`, satisfaction of `φ` under the canonical valuation
coincides with membership of `φ` in `w`.  The modal case uses class
universality of `URel` (`URel_class_universal`), the neighbourhood cases use
`class_imp_mem + class_reflects` to build the `univ`-premises of the axioms. -/
theorem truth_lemma (w0 : World) (φ : Formula) :
    ∀ w : ClassWorld w0, Sat (classFrame w0) (canonVal w0) φ w ↔ w.val.set φ := by
  induction φ with
  | atom p => intro w; rfl
  | bot =>
    intro w
    constructor
    · intro h; exact h.elim
    · intro h; exact w.val.cons (.hyp h)
  | imp a b iha ihb =>
    intro w
    constructor
    · intro h
      refine (w.val.max (.imp a b)).resolve_right ?_
      intro hneg
      have ha : w.val.set a :=
        w.val.mp_mem (w.val.mem_thm (Deriv.taut taut_negimp_left)) hneg
      have hnb : w.val.set (Formula.neg b) :=
        w.val.mp_mem (w.val.mem_thm (Deriv.taut taut_negimp_rightneg)) hneg
      have hb : Sat (classFrame w0) (canonVal w0) b w := h ((iha w).mpr ha)
      exact w.val.neg_mp ((ihb w).mp hb) hnb
    · intro h ha
      exact (ihb w).mpr (w.val.mp_mem h ((iha w).mp ha))
  | univ a iha =>
    intro w
    constructor
    · intro h
      exact class_reflects w0 w (fun v => (iha v).mp (h v))
    · intro h v
      exact (iha v).mpr (URel_class_universal w0 w.property v.property a h)
  | ob a b iha ihb =>
    intro w
    constructor
    · intro h
      obtain ⟨φ, θ, hm, hX, hZ⟩ := h
      have himpφa : ∀ v : ClassWorld w0, v.val.set (.imp φ a) :=
        class_imp_mem w0 (fun v hv => (iha v).mp (hX v hv))
      have himpθb : ∀ v : ClassWorld w0, v.val.set (.imp θ b) :=
        class_imp_mem w0 (fun v hv => (ihb v).mp ((hZ v).1 hv))
      have himpbθ : ∀ v : ClassWorld w0, v.val.set (.imp b θ) :=
        class_imp_mem w0 (fun v hv => (hZ v).2 ((ihb v).mpr hv))
      have hUφa : w.val.set (.univ (.imp φ a)) := class_reflects w0 w himpφa
      have hUθb : w.val.set (.univ (.imp θ b)) := class_reflects w0 w himpθb
      have hUbθ : w.val.set (.univ (.imp b θ)) := class_reflects w0 w himpbθ
      have hUand : w.val.set (.univ (.and (.imp θ b) (.imp b θ))) :=
        univ_and_mem hUθb hUbθ
      have hAP5 : w.val.set (.ob φ b) :=
        w.val.mp_mem (w.val.mem_thm (Deriv.ap5O φ θ b)) (w.val.and_mem hUand hm)
      exact w.val.mp_mem (w.val.mem_thm (Deriv.ap1 φ a b)) (w.val.and_mem hUφa hAP5)
    · intro h
      exact ⟨a, b, h, fun v hv => (iha v).mpr hv, fun v => (ihb v).symm⟩
  | forb a b iha ihb =>
    intro w
    constructor
    · intro h
      obtain ⟨φ, θ, hm, hX, hZ⟩ := h
      have himpaφ : ∀ v : ClassWorld w0, v.val.set (.imp a φ) :=
        class_imp_mem w0 (fun v hv => hX v ((iha v).mpr hv))
      have himpθb : ∀ v : ClassWorld w0, v.val.set (.imp θ b) :=
        class_imp_mem w0 (fun v hv => (ihb v).mp ((hZ v).1 hv))
      have himpbθ : ∀ v : ClassWorld w0, v.val.set (.imp b θ) :=
        class_imp_mem w0 (fun v hv => (hZ v).2 ((ihb v).mpr hv))
      have hUaφ : w.val.set (.univ (.imp a φ)) := class_reflects w0 w himpaφ
      have hAP2 : w.val.set (.forb a θ) :=
        w.val.mp_mem (w.val.mem_thm (Deriv.ap2 a φ θ)) (w.val.and_mem hUaφ hm)
      have hUand : w.val.set (.univ (.and (.imp θ b) (.imp b θ))) :=
        univ_and_mem (class_reflects w0 w himpθb) (class_reflects w0 w himpbθ)
      exact w.val.mp_mem (w.val.mem_thm (Deriv.ap5F a θ b)) (w.val.and_mem hUand hAP2)
    · intro h
      exact ⟨a, b, h, fun v hv => (iha v).mp hv, fun v => (ihb v).symm⟩
  | en a b iha ihb =>
    intro w
    constructor
    · intro h
      obtain ⟨φ, θ, hm, hX, hZ⟩ := h
      have himpφa : ∀ v : ClassWorld w0, v.val.set (.imp φ a) :=
        class_imp_mem w0 (fun v hv => (iha v).mp (hX v hv))
      have himpθb : ∀ v : ClassWorld w0, v.val.set (.imp θ b) :=
        class_imp_mem w0 (fun v hv => (ihb v).mp ((hZ v).1 hv))
      have himpbθ : ∀ v : ClassWorld w0, v.val.set (.imp b θ) :=
        class_imp_mem w0 (fun v hv => (hZ v).2 ((ihb v).mpr hv))
      have hUφa : w.val.set (.univ (.imp φ a)) := class_reflects w0 w himpφa
      have hAP7 : w.val.set (.en a θ) :=
        w.val.mp_mem (w.val.mem_thm (Deriv.ak7 φ a θ)) (w.val.and_mem hUφa hm)
      have hUand : w.val.set (.univ (.and (.imp θ b) (.imp b θ))) :=
        univ_and_mem (class_reflects w0 w himpθb) (class_reflects w0 w himpbθ)
      exact w.val.mp_mem (w.val.mem_thm (Deriv.ap5E a θ b)) (w.val.and_mem hUand hAP7)
    · intro h
      exact ⟨a, b, h, fun v hv => (iha v).mpr hv, fun v => (ihb v).symm⟩

/-! ## Completeness -/

/-- Every consistent set of formulas is satisfiable at the canonical model of
some root world: the semantic half of the completeness argument. -/
theorem satisfiable_of_consistent {Γ : Formula → Prop} (hΓ : Consistent Γ) :
    ∃ (w0 : World) (v : ClassWorld w0),
      ∀ ψ, Γ ψ → Sat (classFrame w0) (canonVal w0) ψ v := by
  obtain ⟨w0, hw0⟩ := world_of_consistent hΓ
  refine ⟨w0, ⟨w0, URel_refl w0⟩, ?_⟩
  intro ψ hψ
  exact (truth_lemma w0 ψ ⟨w0, URel_refl w0⟩).mpr (hw0 ψ hψ)

/-- **Completeness of LKu⁺** (Thm. 3, converse half): every formula valid on
all LKu⁺-frames is a theorem. -/
theorem completeness {φ : Formula} (h : Valid φ) : Deriv φ := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨w0, v, hv⟩ :=
    satisfiable_of_consistent ((consistent_neg_iff φ).2 hn)
  have hneg : Sat (classFrame w0) (canonVal w0) (Formula.neg φ) v := hv _ rfl
  have hsat : Sat (classFrame w0) (canonVal w0) φ v :=
    h (classFrame w0) (classFrame_LKuFrame w0) (canonVal w0) v
  exact hneg hsat

end Scripture.Vedic.LKuCompleteness

