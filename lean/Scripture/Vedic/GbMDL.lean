import Scripture.Vedic.BMDL

/-!
# Layer 3 — GbMDL: the sequent calculus of bMDL, cut-free complete and decidable

Ciabattoni, Freschi, Genco & Lellmann (TABLEAUX 2015; arXiv 1705.03211, Fig. 1)
give a sequent calculus **GbMDL** for bMDL.  Over the G3 propositional rules
(principal formulas kept in the premisses, atomic initial sequents, `⊥L`) it adds,
with `Γ^□` the boxed formulas of `Γ`:

* `4`:   from `Γ^□ ⇒ φ` infer `Γ ⇒ □φ, Δ`;
* `T`:   from `Γ, □φ, φ ⇒ Δ` infer `Γ, □φ ⇒ Δ`;
* `Mon`: from `Γ^□, φ ⇒ θ`, `Γ^□, ψ ⇒ χ`, `Γ^□, χ ⇒ ψ` infer `Γ, O(φ/ψ) ⇒ O(θ/χ), Δ`;
* `D₁`:  from `Γ^□, φ ⇒` infer `Γ, O(φ/ψ) ⇒ Δ`;
* `D₂`:  from `Γ^□, φ, θ ⇒`, `Γ^□, ψ ⇒ χ`, `Γ^□, χ ⇒ ψ` infer `Γ, O(φ/ψ), O(θ/χ) ⇒ Δ`.

`Der c` is this calculus (`c = false`) or the calculus with `Cut` (`c = true`).
Sequents are lists read as sets: every rule asks only that its principal formulas
*occur* in the conclusion, so weakening, contraction and exchange are admissible
(`Der.mono`).  Over the semantics of `Scripture.Vedic.BMDL` (finite m-models):

* `Der.sound` — every rule, `Cut` included, preserves validity;
* `completeness` — every sequent valid in all finite m-models is derivable
  **without cut**.  The countermodel is built from the saturated, cut-free
  underivable sequents over the subformula closure (`cFrame`, `truth`); the
  neighbourhood function records, for each `O(φ/ψ)` on the left, the sets that
  agree with `φ` and `ψ` wherever those are decided, and conditions 3–5 of an
  m-frame follow from the non-applicability of `Mon`, `D₁` and `D₂`;
* `cut_admissible` — hence `Cut` is admissible (semantically, not by a syntactic
  elimination procedure), `hilbert_embedding` — every bMDL theorem has a cut-free
  derivation, and `fmp` — a non-theorem fails in an m-model with at most
  `4^|sub|` worlds;
* `dec` — a decision procedure: least-fixpoint saturation over the finitely many
  sequents of subformulas, proved sound and complete for the cut-free calculus
  (`dec_iff`), whence `Decidable (GDeriv Γ Δ)` and `Decidable (Valid φ)`.

Not mechanized here: a *syntactic* cut-elimination procedure — `GbMDLCut.four_not_invertible`
shows the naive permutative route fails, so the semantic cut-admissibility argument stands —
and the converse translation of sequent proofs into the Hilbert system (the other half of the
paper's Thm 2).  The EXPTIME bound and an explicit finite-model property are proved in
`Scripture.Vedic.GbMDLCut`.  The decision procedure is exponential and recomputes naively, so
only derivable sequents are evaluated by `decide` below.

Layer: **L3**.
-/

namespace Scripture.Vedic.GbMDL

open Scripture.Vedic.BMDL

/-! ## Sequents and the calculus -/

/-- `isBoxB φ` iff `φ = □ψ` for some `ψ`. -/
def isBoxB : Formula → Bool
  | .box _ => true
  | _ => false

/-- `Γ^□`: the boxed formulas of `Γ`. -/
def boxes (Γ : List Formula) : List Formula := Γ.filter isBoxB

theorem mem_boxes {x : Formula} {Γ : List Formula} : x ∈ boxes Γ ↔ x ∈ Γ ∧ isBoxB x = true :=
  List.mem_filter

/-- GbMDL (`c = false`) and GbMDL + Cut (`c = true`). -/
inductive Der (c : Bool) : List Formula → List Formula → Prop where
  | ax {Γ Δ : List Formula} {p : Nat} : Formula.atom p ∈ Γ → Formula.atom p ∈ Δ → Der c Γ Δ
  | botL {Γ Δ : List Formula} : Formula.bot ∈ Γ → Der c Γ Δ
  | impL {Γ Δ : List Formula} {a b : Formula} : Formula.imp a b ∈ Γ →
      Der c Γ (a :: Δ) → Der c (b :: Γ) Δ → Der c Γ Δ
  | impR {Γ Δ : List Formula} {a b : Formula} : Formula.imp a b ∈ Δ →
      Der c (a :: Γ) (b :: Δ) → Der c Γ Δ
  | four {Γ Δ : List Formula} {a : Formula} : Formula.box a ∈ Δ →
      Der c (boxes Γ) [a] → Der c Γ Δ
  | t {Γ Δ : List Formula} {a : Formula} : Formula.box a ∈ Γ → Der c (a :: Γ) Δ → Der c Γ Δ
  | mon {Γ Δ : List Formula} {φ ψ θ χ : Formula} : Formula.ob φ ψ ∈ Γ → Formula.ob θ χ ∈ Δ →
      Der c (φ :: boxes Γ) [θ] → Der c (ψ :: boxes Γ) [χ] → Der c (χ :: boxes Γ) [ψ] → Der c Γ Δ
  | d1 {Γ Δ : List Formula} {φ ψ : Formula} : Formula.ob φ ψ ∈ Γ →
      Der c (φ :: boxes Γ) [] → Der c Γ Δ
  | d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula} : Formula.ob φ ψ ∈ Γ → Formula.ob θ χ ∈ Γ →
      Der c (φ :: θ :: boxes Γ) [] → Der c (ψ :: boxes Γ) [χ] → Der c (χ :: boxes Γ) [ψ] →
      Der c Γ Δ
  | cut {Γ Δ : List Formula} {a : Formula} : c = true →
      Der c Γ (a :: Δ) → Der c (a :: Γ) Δ → Der c Γ Δ

/-- Cut-free derivability in GbMDL. -/
abbrev GDeriv : List Formula → List Formula → Prop := Der false
/-- Derivability in GbMDL + Cut. -/
abbrev GDerivC : List Formula → List Formula → Prop := Der true

theorem sub_cons {a : Formula} {Δ Δ' : List Formula} (h : ∀ x ∈ Δ, x ∈ Δ') :
    ∀ x ∈ a :: Δ, x ∈ a :: Δ' := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (h x hx)

theorem boxes_sub {Γ Γ' : List Formula} (h : ∀ x ∈ Γ, x ∈ Γ') :
    ∀ x ∈ boxes Γ, x ∈ boxes Γ' := by
  intro x hx
  rw [mem_boxes] at hx ⊢
  exact ⟨h x hx.1, hx.2⟩

/-- Sequents are sets: derivability is monotone in both sides (weakening,
contraction and exchange are admissible). -/
theorem Der.mono {c : Bool} {Γ Δ : List Formula} (h : Der c Γ Δ) :
    ∀ {Γ' Δ' : List Formula}, (∀ x ∈ Γ, x ∈ Γ') → (∀ x ∈ Δ, x ∈ Δ') → Der c Γ' Δ' := by
  induction h with
  | ax hp hq => exact fun hΓ hΔ => .ax (hΓ _ hp) (hΔ _ hq)
  | botL hb => exact fun hΓ _ => .botL (hΓ _ hb)
  | impL hm _ _ ih1 ih2 =>
    exact fun hΓ hΔ => .impL (hΓ _ hm) (ih1 hΓ (sub_cons hΔ)) (ih2 (sub_cons hΓ) hΔ)
  | impR hm _ ih => exact fun hΓ hΔ => .impR (hΔ _ hm) (ih (sub_cons hΓ) (sub_cons hΔ))
  | four hm _ ih => exact fun hΓ hΔ => .four (hΔ _ hm) (ih (boxes_sub hΓ) fun _ hx => hx)
  | t hm _ ih => exact fun hΓ hΔ => .t (hΓ _ hm) (ih (sub_cons hΓ) hΔ)
  | mon h1 h2 _ _ _ ih1 ih2 ih3 =>
    exact fun hΓ hΔ => .mon (hΓ _ h1) (hΔ _ h2)
      (ih1 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
      (ih2 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
      (ih3 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
  | d1 h1 _ ih => exact fun hΓ _ => .d1 (hΓ _ h1) (ih (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
  | d2 h1 h2 _ _ _ ih1 ih2 ih3 =>
    exact fun hΓ _ => .d2 (hΓ _ h1) (hΓ _ h2)
      (ih1 (sub_cons (sub_cons (boxes_sub hΓ))) fun _ hx => hx)
      (ih2 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
      (ih3 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
  | cut hc _ _ ih1 ih2 =>
    exact fun hΓ hΔ => .cut hc (ih1 hΓ (sub_cons hΔ)) (ih2 (sub_cons hΓ) hΔ)

/-! ## Soundness -/

/-- `Γ ⇒ Δ` holds at every world of a model. -/
def Holds {n : Nat} (F : Frame n) (val : Nat → Fin n → Bool) (Γ Δ : List Formula) : Prop :=
  ∀ w, (∀ γ ∈ Γ, F.eval val γ w = true) → ∃ δ ∈ Δ, F.eval val δ w = true

/-- `Γ ⇒ Δ` holds in every finite m-model. -/
def SValid (Γ Δ : List Formula) : Prop :=
  ∀ (n : Nat) (F : Frame n), MFrame F → ∀ val, Holds F val Γ Δ

theorem valid_iff_svalid (φ : Formula) : Valid φ ↔ SValid [] [φ] := by
  constructor
  · intro h n F hF val w _
    exact ⟨φ, List.mem_singleton.mpr rfl, h n F hF val w⟩
  · intro h n F hF val w
    obtain ⟨δ, hδ, hδt⟩ := h n F hF val w (by simp)
    rw [List.mem_singleton] at hδ
    subst hδ
    exact hδt

section SoundHelpers

variable {n : Nat} {F : Frame n} {val : Nat → Fin n → Bool}

theorem cons_true {x : Formula} {Γ : List Formula} {w : Fin n} (hx : F.eval val x w = true)
    (hΓ : ∀ γ ∈ Γ, F.eval val γ w = true) : ∀ γ ∈ x :: Γ, F.eval val γ w = true := by
  intro γ hγ
  rcases List.mem_cons.mp hγ with rfl | hγ
  · exact hx
  · exact hΓ γ hγ

/-- What holds of `Γ` at `w` holds of `Γ^□` at every successor of `w`. -/
theorem boxes_true (hF : MFrame F) {Γ : List Formula} {w v : Fin n}
    (hΓ : ∀ γ ∈ Γ, F.eval val γ w = true) (hwv : F.R w v = true) :
    ∀ γ ∈ boxes Γ, F.eval val γ v = true := by
  intro γ hγ
  rw [mem_boxes] at hγ
  obtain ⟨hmem, hb⟩ := hγ
  cases γ with
  | box a =>
    have h := box_iff.mp (hΓ _ hmem)
    exact box_iff.mpr fun u hu => h u (hF.trans w v u hwv hu)
  | atom => simp [isBoxB] at hb
  | bot => simp [isBoxB] at hb
  | imp => simp [isBoxB] at hb
  | ob => simp [isBoxB] at hb

theorem premise_imp (hF : MFrame F) {Γ : List Formula} {w : Fin n} {ψ χ : Formula}
    (hw : ∀ γ ∈ Γ, F.eval val γ w = true) (ih : Holds F val (ψ :: boxes Γ) [χ]) :
    ∀ v, F.R w v = true → F.eval val ψ v = true → F.eval val χ v = true := by
  intro v hv hψ
  obtain ⟨δ, hδ, hδt⟩ := ih v (cons_true hψ (boxes_true hF hw hv))
  rw [List.mem_singleton] at hδ
  subst hδ
  exact hδt

theorem premise_none (hF : MFrame F) {Γ : List Formula} {w : Fin n} {φ : Formula}
    (hw : ∀ γ ∈ Γ, F.eval val γ w = true) (ih : Holds F val (φ :: boxes Γ) []) :
    ∀ v, F.R w v = true → F.eval val φ v = true → False := by
  intro v hv hφ
  obtain ⟨δ, hδ, _⟩ := ih v (cons_true hφ (boxes_true hF hw hv))
  simp at hδ

theorem premise_none2 (hF : MFrame F) {Γ : List Formula} {w : Fin n} {φ θ : Formula}
    (hw : ∀ γ ∈ Γ, F.eval val γ w = true) (ih : Holds F val (φ :: θ :: boxes Γ) []) :
    ∀ v, F.R w v = true → F.eval val φ v = true → F.eval val θ v = true → False := by
  intro v hv hφ hθ
  obtain ⟨δ, hδ, _⟩ := ih v (cons_true hφ (cons_true hθ (boxes_true hF hw hv)))
  simp at hδ

/-- Formulas equivalent on `R[w]` have the same truth set inside `R[w]`. -/
theorem rset_eq {w : Fin n} {ψ χ : Formula}
    (h1 : ∀ v, F.R w v = true → F.eval val ψ v = true → F.eval val χ v = true)
    (h2 : ∀ v, F.R w v = true → F.eval val χ v = true → F.eval val ψ v = true) :
    (fun v => F.eval val ψ v && F.R w v) = (fun v => F.eval val χ v && F.R w v) := by
  funext v
  cases hR : F.R w v
  · simp
  · cases hψ : F.eval val ψ v
    · cases hχ : F.eval val χ v
      · rfl
      · rw [h2 v hR hχ] at hψ
        cases hψ
    · rw [h1 v hR hψ]

end SoundHelpers

/-- **Soundness.** Every rule of GbMDL, and `Cut`, preserves validity in finite
m-models. -/
theorem Der.sound {c : Bool} {Γ Δ : List Formula} (h : Der c Γ Δ) : SValid Γ Δ := by
  intro n F hF val
  induction h with
  | ax hp hq => exact fun w hw => ⟨_, hq, hw _ hp⟩
  | botL hb =>
    intro w hw
    have := hw _ hb
    simp [Frame.eval] at this
  | @impL Γ Δ a b hm _ _ ih1 ih2 =>
    intro w hw
    cases ha : F.eval val a w
    · obtain ⟨δ, hδ, hδt⟩ := ih1 w hw
      rcases List.mem_cons.mp hδ with rfl | hδ
      · rw [ha] at hδt
        cases hδt
      · exact ⟨δ, hδ, hδt⟩
    · exact ih2 w (cons_true (imp_elim (hw _ hm) ha) hw)
  | @impR Γ Δ a b hm _ ih =>
    intro w hw
    cases ha : F.eval val a w
    · exact ⟨_, hm, imp_intro fun h => by rw [ha] at h; cases h⟩
    · obtain ⟨δ, hδ, hδt⟩ := ih w (cons_true ha hw)
      rcases List.mem_cons.mp hδ with rfl | hδ
      · exact ⟨_, hm, imp_intro fun _ => hδt⟩
      · exact ⟨δ, hδ, hδt⟩
  | @four Γ Δ a hm _ ih =>
    intro w hw
    refine ⟨_, hm, box_iff.mpr fun v hv => ?_⟩
    obtain ⟨δ, hδ, hδt⟩ := ih v (boxes_true hF hw hv)
    rw [List.mem_singleton] at hδ
    subst hδ
    exact hδt
  | @t Γ Δ a hm _ ih =>
    intro w hw
    exact ih w (cons_true (box_iff.mp (hw _ hm) w (hF.refl w)) hw)
  | @mon Γ Δ φ ψ θ χ h1 h2 _ _ _ ih1 ih2 ih3 =>
    intro w hw
    refine ⟨_, h2, ?_⟩
    have hob := hw _ h1
    rw [ob_eq] at hob ⊢
    have hup := hF.up w _ (fun v => F.eval val θ v && F.R w v) _ hob
      (fun v hv => by
        simp only [Bool.and_eq_true] at hv ⊢
        exact ⟨premise_imp hF hw ih1 v hv.2 hv.1, hv.2⟩)
      (fun v hv => by simp only [Bool.and_eq_true] at hv; exact hv.2)
    rw [rset_eq (premise_imp hF hw ih2) (premise_imp hF hw ih3)] at hup
    exact hup
  | @d1 Γ Δ φ ψ h1 _ ih =>
    intro w hw
    exfalso
    have hob := hw _ h1
    rw [ob_eq] at hob
    have he : (fun v => F.eval val φ v && F.R w v) = (fun _ => false) := by
      funext v
      cases hR : F.R w v
      · simp
      · cases hφ : F.eval val φ v
        · rfl
        · exact (premise_none hF hw ih v hR hφ).elim
    rw [he, hF.noEmpty] at hob
    cases hob
  | @d2 Γ Δ φ ψ θ χ h1 h2 _ _ _ ih1 ih2 ih3 =>
    intro w hw
    exfalso
    have o1 := hw _ h1
    have o2 := hw _ h2
    rw [ob_eq] at o1 o2
    rw [← rset_eq (premise_imp hF hw ih2) (premise_imp hF hw ih3)] at o2
    have hup := hF.up w _ (fun v => !(F.eval val φ v && F.R w v) && F.R w v) _ o2
      (fun v hv => by
        simp only [Bool.and_eq_true] at hv
        cases hφ : F.eval val φ v
        · simp [hv.2]
        · exact (premise_none2 hF hw ih1 v hv.2 hφ hv.1).elim)
      (fun v hv => by simp only [Bool.and_eq_true] at hv; exact hv.2)
    rw [hF.noCompl w _ _ o1] at hup
    cases hup
  | cut _ _ _ ih1 ih2 =>
    intro w hw
    obtain ⟨δ, hδ, hδt⟩ := ih1 w hw
    rcases List.mem_cons.mp hδ with rfl | hδ
    · exact ih2 w (cons_true hδt hw)
    · exact ⟨δ, hδ, hδt⟩

/-! ## The subformula universe -/

/-- Immediate subformulas. -/
def kids : Formula → List Formula
  | .imp a b => [a, b]
  | .box a => [a]
  | .ob a b => [a, b]
  | _ => []

/-- All subformulas (with repetitions). -/
def sub : Formula → List Formula
  | .atom p => [.atom p]
  | .bot => [.bot]
  | .imp a b => .imp a b :: (sub a ++ sub b)
  | .box a => .box a :: sub a
  | .ob a b => .ob a b :: (sub a ++ sub b)

theorem self_mem_sub (φ : Formula) : φ ∈ sub φ := by
  cases φ <;> simp [sub]

theorem sub_closed : ∀ (φ x : Formula), x ∈ sub φ → ∀ y ∈ kids x, y ∈ sub φ := by
  intro φ
  induction φ with
  | atom p =>
    intro x hx y hy
    simp only [sub, List.mem_singleton] at hx
    subst hx
    simp [kids] at hy
  | bot =>
    intro x hx y hy
    simp only [sub, List.mem_singleton] at hx
    subst hx
    simp [kids] at hy
  | imp a b iha ihb =>
    intro x hx y hy
    simp only [sub, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [sub, self_mem_sub]
    · simp [sub, iha x hx y hy]
    · simp [sub, ihb x hx y hy]
  | box a ih =>
    intro x hx y hy
    simp only [sub, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [kids, List.mem_singleton] at hy
      subst hy
      simp [sub, self_mem_sub]
    · simp [sub, ih x hx y hy]
  | ob a b iha ihb =>
    intro x hx y hy
    simp only [sub, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | hx | hx
    · simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl <;> simp [sub, self_mem_sub]
    · simp [sub, iha x hx y hy]
    · simp [sub, ihb x hx y hy]

/-- `U` is closed under immediate subformulas. -/
def Closed (U : List Formula) : Prop := ∀ x ∈ U, ∀ y ∈ kids x, y ∈ U

/-- Every formula of `Γ` lies in `U`. -/
def Over (U Γ : List Formula) : Prop := ∀ x ∈ Γ, x ∈ U

/-- The subformula universe of a sequent. -/
def univ (Γ Δ : List Formula) : List Formula := (Γ ++ Δ).flatMap sub

theorem closed_univ {Γ Δ : List Formula} : Closed (univ Γ Δ) := by
  intro x hx y hy
  simp only [univ, List.mem_flatMap] at hx ⊢
  obtain ⟨z, hz, hxz⟩ := hx
  exact ⟨z, hz, sub_closed z x hxz y hy⟩

theorem over_univ_l {Γ Δ : List Formula} : Over (univ Γ Δ) Γ := fun x hx =>
  List.mem_flatMap.mpr ⟨x, List.mem_append_left _ hx, self_mem_sub x⟩

theorem over_univ_r {Γ Δ : List Formula} : Over (univ Γ Δ) Δ := fun x hx =>
  List.mem_flatMap.mpr ⟨x, List.mem_append_right _ hx, self_mem_sub x⟩

section Universe

variable {U : List Formula}

theorem closed_imp (hU : Closed U) {a b : Formula} (h : Formula.imp a b ∈ U) : a ∈ U ∧ b ∈ U :=
  ⟨hU _ h a (by simp [kids]), hU _ h b (by simp [kids])⟩

theorem closed_box (hU : Closed U) {a : Formula} (h : Formula.box a ∈ U) : a ∈ U :=
  hU _ h a (by simp [kids])

theorem closed_ob (hU : Closed U) {a b : Formula} (h : Formula.ob a b ∈ U) : a ∈ U ∧ b ∈ U :=
  ⟨hU _ h a (by simp [kids]), hU _ h b (by simp [kids])⟩

theorem over_cons {a : Formula} {Γ : List Formula} (ha : a ∈ U) (h : Over U Γ) :
    Over U (a :: Γ) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

theorem over_boxes {Γ : List Formula} (h : Over U Γ) : Over U (boxes Γ) :=
  fun x hx => h x (mem_boxes.mp hx).1

theorem over_nil : Over U [] := fun _ hx => by simp at hx

theorem over_single {a : Formula} (ha : a ∈ U) : Over U [a] := over_cons ha over_nil

end Universe

/-! ## Canonical sequents over a universe -/

/-- All sublists of `U` obtained by filtering (as a list of candidates). -/
def subsetsOf : List Formula → List (List Formula)
  | [] => [[]]
  | a :: l => (subsetsOf l).flatMap fun s => [s, a :: s]

theorem filter_mem_subsetsOf (p : Formula → Bool) : ∀ U : List Formula, U.filter p ∈ subsetsOf U
  | [] => by simp [subsetsOf]
  | a :: l => by
    simp only [subsetsOf, List.mem_flatMap]
    refine ⟨l.filter p, filter_mem_subsetsOf p l, ?_⟩
    by_cases h : p a = true <;> simp [h]

theorem over_of_mem_subsetsOf : ∀ {U s : List Formula}, s ∈ subsetsOf U → Over U s
  | [], s, h => by
    simp only [subsetsOf, List.mem_singleton] at h
    subst h
    exact over_nil
  | a :: l, s, h => by
    simp only [subsetsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at h
    obtain ⟨t, ht, hst⟩ := h
    have ih := over_of_mem_subsetsOf ht
    rcases hst with rfl | rfl
    · exact fun x hx => List.mem_cons_of_mem _ (ih x hx)
    · exact over_cons List.mem_cons_self fun x hx => List.mem_cons_of_mem _ (ih x hx)

/-- The canonical representative of `X` inside `U`. -/
def canon (U X : List Formula) : List Formula := U.filter fun x => decide (x ∈ X)

theorem mem_canon {U X : List Formula} {x : Formula} : x ∈ canon U X ↔ x ∈ U ∧ x ∈ X := by
  simp [canon]

theorem canon_sub {U X : List Formula} : ∀ x ∈ canon U X, x ∈ X :=
  fun _ hx => (mem_canon.mp hx).2

theorem canon_congr {U X Y : List Formula} (h : ∀ x ∈ U, (x ∈ X ↔ x ∈ Y)) :
    canon U X = canon U Y :=
  List.filter_congr fun x hx => by simp [h x hx]

theorem canon_mem (U X : List Formula) : canon U X ∈ subsetsOf U := filter_mem_subsetsOf _ U

section CanonEqs

variable {U : List Formula}

theorem canon_canon {X : List Formula} : canon U (canon U X) = canon U X :=
  canon_congr fun x hx => by simp [mem_canon, hx]

theorem canon_cons_canon {a : Formula} {X : List Formula} :
    canon U (a :: canon U X) = canon U (a :: X) :=
  canon_congr fun x hx => by simp [mem_canon, hx]

theorem canon_boxes_canon {X : List Formula} : canon U (boxes (canon U X)) = canon U (boxes X) :=
  canon_congr fun x hx => by simp [mem_canon, mem_boxes, hx]

theorem canon_cons_boxes_canon {a : Formula} {X : List Formula} :
    canon U (a :: boxes (canon U X)) = canon U (a :: boxes X) :=
  canon_congr fun x hx => by simp [mem_canon, mem_boxes, hx]

theorem canon_cons2_boxes_canon {a b : Formula} {X : List Formula} :
    canon U (a :: b :: boxes (canon U X)) = canon U (a :: b :: boxes X) :=
  canon_congr fun x hx => by simp [mem_canon, mem_boxes, hx]

end CanonEqs

/-- All canonical sequents over `U`. -/
def allSeq (U : List Formula) : List (List Formula × List Formula) :=
  (subsetsOf U).flatMap fun G => (subsetsOf U).map fun E => (G, E)

theorem mem_allSeq {U : List Formula} {s : List Formula × List Formula} :
    s ∈ allSeq U ↔ s.1 ∈ subsetsOf U ∧ s.2 ∈ subsetsOf U := by
  obtain ⟨G, E⟩ := s
  simp [allSeq]

theorem canon_pair_mem (U G E : List Formula) : (canon U G, canon U E) ∈ allSeq U :=
  mem_allSeq.mpr ⟨canon_mem U G, canon_mem U E⟩

/-! ## The decision procedure: least-fixpoint saturation -/

def axC (Δ : List Formula) : Formula → Bool
  | .atom p => decide (Formula.atom p ∈ Δ)
  | _ => false

def impLC (D : List Formula → List Formula → Bool) (Γ Δ : List Formula) : Formula → Bool
  | .imp a b => D Γ (a :: Δ) && D (b :: Γ) Δ
  | _ => false

def impRC (D : List Formula → List Formula → Bool) (Γ Δ : List Formula) : Formula → Bool
  | .imp a b => D (a :: Γ) (b :: Δ)
  | _ => false

def fourC (D : List Formula → List Formula → Bool) (Γ : List Formula) : Formula → Bool
  | .box a => D (boxes Γ) [a]
  | _ => false

def tC (D : List Formula → List Formula → Bool) (Γ Δ : List Formula) : Formula → Bool
  | .box a => D (a :: Γ) Δ
  | _ => false

def monC (D : List Formula → List Formula → Bool) (Γ : List Formula) : Formula → Formula → Bool
  | .ob φ ψ, .ob θ χ => D (φ :: boxes Γ) [θ] && D (ψ :: boxes Γ) [χ] && D (χ :: boxes Γ) [ψ]
  | _, _ => false

def d1C (D : List Formula → List Formula → Bool) (Γ : List Formula) : Formula → Bool
  | .ob φ _ => D (φ :: boxes Γ) []
  | _ => false

def d2C (D : List Formula → List Formula → Bool) (Γ : List Formula) : Formula → Formula → Bool
  | .ob φ ψ, .ob θ χ => D (φ :: θ :: boxes Γ) [] && D (ψ :: boxes Γ) [χ] && D (χ :: boxes Γ) [ψ]
  | _, _ => false

/-- Some rule has `Γ ⇒ Δ` as conclusion and all its premisses accepted by `D`. -/
def rulesOK (D : List Formula → List Formula → Bool) (Γ Δ : List Formula) : Bool :=
  Γ.any (axC Δ) || decide (Formula.bot ∈ Γ) || Γ.any (impLC D Γ Δ) || Δ.any (impRC D Γ Δ) ||
  Δ.any (fourC D Γ) || Γ.any (tC D Γ Δ) || Γ.any (fun x => Δ.any (monC D Γ x)) ||
  Γ.any (d1C D Γ) || Γ.any (fun x => Γ.any (d2C D Γ x))

section Specs

variable {D : List Formula → List Formula → Bool} {Γ Δ : List Formula} {x y : Formula}

theorem axC_spec (h : axC Δ x = true) : ∃ p, x = .atom p ∧ Formula.atom p ∈ Δ := by
  cases x <;> simp only [axC, Bool.false_eq_true] at h
  exact ⟨_, rfl, of_decide_eq_true h⟩

theorem impLC_spec (h : impLC D Γ Δ x = true) :
    ∃ a b, x = .imp a b ∧ D Γ (a :: Δ) = true ∧ D (b :: Γ) Δ = true := by
  cases x <;> simp only [impLC, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, rfl, h.1, h.2⟩

theorem impRC_spec (h : impRC D Γ Δ x = true) :
    ∃ a b, x = .imp a b ∧ D (a :: Γ) (b :: Δ) = true := by
  cases x <;> simp only [impRC, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

theorem fourC_spec (h : fourC D Γ x = true) : ∃ a, x = .box a ∧ D (boxes Γ) [a] = true := by
  cases x <;> simp only [fourC, Bool.false_eq_true] at h
  exact ⟨_, rfl, h⟩

theorem tC_spec (h : tC D Γ Δ x = true) : ∃ a, x = .box a ∧ D (a :: Γ) Δ = true := by
  cases x <;> simp only [tC, Bool.false_eq_true] at h
  exact ⟨_, rfl, h⟩

theorem monC_spec (h : monC D Γ x y = true) :
    ∃ φ ψ θ χ, x = .ob φ ψ ∧ y = .ob θ χ ∧ D (φ :: boxes Γ) [θ] = true ∧
      D (ψ :: boxes Γ) [χ] = true ∧ D (χ :: boxes Γ) [ψ] = true := by
  cases x <;> cases y <;> simp only [monC, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, _, _, rfl, rfl, h.1.1, h.1.2, h.2⟩

theorem d1C_spec (h : d1C D Γ x = true) : ∃ φ ψ, x = .ob φ ψ ∧ D (φ :: boxes Γ) [] = true := by
  cases x <;> simp only [d1C, Bool.false_eq_true] at h
  exact ⟨_, _, rfl, h⟩

theorem d2C_spec (h : d2C D Γ x y = true) :
    ∃ φ ψ θ χ, x = .ob φ ψ ∧ y = .ob θ χ ∧ D (φ :: θ :: boxes Γ) [] = true ∧
      D (ψ :: boxes Γ) [χ] = true ∧ D (χ :: boxes Γ) [ψ] = true := by
  cases x <;> cases y <;> simp only [d2C, Bool.false_eq_true, Bool.and_eq_true] at h
  exact ⟨_, _, _, _, rfl, rfl, h.1.1, h.1.2, h.2⟩

end Specs

/-- Whatever `rulesOK` accepts on top of derivable premisses is derivable. -/
theorem rulesOK_sound {D : List Formula → List Formula → Bool}
    (hD : ∀ G E, D G E = true → GDeriv G E) {Γ Δ : List Formula} (h : rulesOK D Γ Δ = true) :
    GDeriv Γ Δ := by
  simp only [rulesOK, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((((((((⟨x, hx, h⟩ | h) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) |
      ⟨x, hx, y, hy, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, y, hy, h⟩)
  · obtain ⟨p, rfl, hp⟩ := axC_spec h
    exact .ax hx hp
  · exact .botL h
  · obtain ⟨a, b, rfl, h1, h2⟩ := impLC_spec h
    exact .impL hx (hD _ _ h1) (hD _ _ h2)
  · obtain ⟨a, b, rfl, h1⟩ := impRC_spec h
    exact .impR hx (hD _ _ h1)
  · obtain ⟨a, rfl, h1⟩ := fourC_spec h
    exact .four hx (hD _ _ h1)
  · obtain ⟨a, rfl, h1⟩ := tC_spec h
    exact .t hx (hD _ _ h1)
  · obtain ⟨φ, ψ, θ, χ, rfl, rfl, h1, h2, h3⟩ := monC_spec h
    exact .mon hx hy (hD _ _ h1) (hD _ _ h2) (hD _ _ h3)
  · obtain ⟨φ, ψ, rfl, h1⟩ := d1C_spec h
    exact .d1 hx (hD _ _ h1)
  · obtain ⟨φ, ψ, θ, χ, rfl, rfl, h1, h2, h3⟩ := d2C_spec h
    exact .d2 hx hy (hD _ _ h1) (hD _ _ h2) (hD _ _ h3)

/-- One saturation round: keep what `D` accepts and add every conclusion whose
premisses `D` accepts (premisses are looked up in canonical form). -/
def step (U : List Formula) (D : List Formula → List Formula → Bool) (Γ Δ : List Formula) : Bool :=
  D Γ Δ || rulesOK (fun G E => D (canon U G) (canon U E)) Γ Δ

/-- `iter U k`: the sequents derivable with height at most `k` (up to canonical form). -/
def iter (U : List Formula) : Nat → List Formula → List Formula → Bool
  | 0 => fun _ _ => false
  | k + 1 => step U (iter U k)

theorem iter_sound (U : List Formula) : ∀ k Γ Δ, iter U k Γ Δ = true → GDeriv Γ Δ
  | 0, _, _, h => by simp [iter] at h
  | k + 1, Γ, Δ, h => by
    simp only [iter, step, Bool.or_eq_true] at h
    rcases h with h | h
    · exact iter_sound U k Γ Δ h
    · exact rulesOK_sound (fun G E hGE => (iter_sound U k _ _ hGE).mono canon_sub canon_sub) h

theorem iter_mono (U : List Formula) (k : Nat) {Γ Δ : List Formula} (h : iter U k Γ Δ = true) :
    iter U (k + 1) Γ Δ = true := by
  simp [iter, step, h]

/-- Two predicates agree on every canonical sequent. -/
def Agree (U : List Formula) (D D' : List Formula → List Formula → Bool) : Prop :=
  ∀ s ∈ allSeq U, D s.1 s.2 = D' s.1 s.2

theorem step_congr {U : List Formula} {D D' : List Formula → List Formula → Bool}
    (h : Agree U D D') : Agree U (step U D) (step U D') := by
  intro s hs
  have hf : (fun G E => D (canon U G) (canon U E)) = (fun G E => D' (canon U G) (canon U E)) := by
    funext G E
    exact h _ (canon_pair_mem U G E)
  unfold step
  rw [hf, h s hs]

theorem ite_one {c : Prop} [Decidable c] (h : c) : (if c then (1 : Nat) else 0) = 1 := by
  simp [h]

theorem ite_zero {c : Prop} [Decidable c] (h : ¬ c) : (if c then (1 : Nat) else 0) = 0 := by
  simp [h]

theorem countP_le_of {α : Type} {p q : α → Bool} :
    ∀ {l : List α},
      (∀ x ∈ l, p x = true → q x = true) → l.countP p ≤ l.countP q
  | [], _ => by simp
  | a :: l, h => by
    have ih := countP_le_of (l := l) fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [List.countP_cons, List.countP_cons]
    by_cases hp : p a = true
    · rw [ite_one hp, ite_one (h a List.mem_cons_self hp)]
      omega
    · rw [ite_zero hp]
      split <;> omega

theorem countP_lt_of {α : Type} {p q : α → Bool} {y : α}
    (hp : p y = false) (hq : q y = true) :
    ∀ {l : List α},
      (∀ x ∈ l, p x = true → q x = true) → y ∈ l → l.countP p < l.countP q
  | [], _, hy => by cases hy
  | a :: l, h, hy => by
    have hle := countP_le_of (l := l) fun x hx => h x (List.mem_cons_of_mem a hx)
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [ite_zero (by simp [hp]), ite_one hq]
      omega
    · have ih := countP_lt_of hp hq (fun x hx => h x (List.mem_cons_of_mem a hx)) hy
      by_cases hpa : p a = true
      · rw [ite_one hpa, ite_one (h a List.mem_cons_self hpa)]
        omega
      · rw [ite_zero hpa]
        split <;> omega

/-- Number of canonical sequents accepted after `k` rounds. -/
def cnt (U : List Formula) (k : Nat) : Nat := (allSeq U).countP fun s => iter U k s.1 s.2

theorem stable_or_grow (U : List Formula) :
    ∀ k, (∃ j ≤ k, Agree U (iter U (j + 1)) (iter U j)) ∨ k ≤ cnt U k
  | 0 => Or.inr (Nat.zero_le _)
  | k + 1 => by
    rcases stable_or_grow U k with ⟨j, hj, h⟩ | hk
    · exact Or.inl ⟨j, by omega, h⟩
    · by_cases ha : Agree U (iter U (k + 1)) (iter U k)
      · exact Or.inl ⟨k, by omega, ha⟩
      · right
        have : ∃ s ∈ allSeq U, iter U k s.1 s.2 = false ∧ iter U (k + 1) s.1 s.2 = true := by
          apply Classical.byContradiction
          intro hno
          apply ha
          intro s hs
          cases h1 : iter U (k + 1) s.1 s.2
          · cases h0 : iter U k s.1 s.2
            · rfl
            · rw [iter_mono U k h0] at h1
              cases h1
          · cases h0 : iter U k s.1 s.2
            · exact (hno ⟨s, hs, h0, h1⟩).elim
            · rfl
        obtain ⟨s, hs, h0, h1⟩ := this
        have := countP_lt_of (p := fun s => iter U k s.1 s.2) (q := fun s => iter U (k + 1) s.1 s.2)
          h0 h1 (fun x _ hx => iter_mono U k hx) hs
        unfold cnt at hk ⊢
        omega

theorem agree_propagate (U : List Formula) {j : Nat}
    (h : Agree U (iter U (j + 1)) (iter U j)) :
    ∀ m, j ≤ m → Agree U (iter U (m + 1)) (iter U m) := by
  intro m hm
  induction m with
  | zero =>
    have : j = 0 := by omega
    subst this
    exact h
  | succ m ih =>
    by_cases hjm : j = m + 1
    · subst hjm
      exact h
    · exact step_congr (ih (by omega))

/-- The number of saturation rounds that suffices. -/
def bound (U : List Formula) : Nat := (allSeq U).length + 1

theorem fix_agree (U : List Formula) : Agree U (iter U (bound U + 1)) (iter U (bound U)) := by
  rcases stable_or_grow U (bound U) with ⟨j, hj, h⟩ | hk
  · exact agree_propagate U h _ hj
  · have : cnt U (bound U) ≤ (allSeq U).length := List.countP_le_length
    unfold bound at hk this
    omega

theorem fixpoint (U G E : List Formula)
    (h : rulesOK (fun G' E' => iter U (bound U) (canon U G') (canon U E'))
      (canon U G) (canon U E) = true) :
    iter U (bound U) (canon U G) (canon U E) = true := by
  have := fix_agree U _ (canon_pair_mem U G E)
  rw [← this]
  show step U (iter U (bound U)) _ _ = true
  simp [step, h]

section RulesIntro

variable {D : List Formula → List Formula → Bool} {Γ Δ : List Formula}

theorem rulesOK_ax (h : Γ.any (axC Δ) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_bot (h : decide (Formula.bot ∈ Γ) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_impL (h : Γ.any (impLC D Γ Δ) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_impR (h : Δ.any (impRC D Γ Δ) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_four (h : Δ.any (fourC D Γ) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_t (h : Γ.any (tC D Γ Δ) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_mon (h : Γ.any (fun x => Δ.any (monC D Γ x)) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_d1 (h : Γ.any (d1C D Γ) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp
theorem rulesOK_d2 (h : Γ.any (fun x => Γ.any (d2C D Γ x)) = true) : rulesOK D Γ Δ = true := by
  unfold rulesOK; rw [h]; simp

end RulesIntro

/-- **Completeness of saturation.** Every cut-free derivable sequent over a closed
universe is accepted after `bound U` rounds. -/
theorem iter_complete (U : List Formula) (hU : Closed U) {Γ Δ : List Formula} (h : GDeriv Γ Δ) :
    Over U Γ → Over U Δ → iter U (bound U) (canon U Γ) (canon U Δ) = true := by
  induction h with
  | @ax Γ Δ p hp hq =>
    intro hΓ hΔ
    apply fixpoint
    apply rulesOK_ax
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΓ _ hp, hp⟩, ?_⟩
    simp only [axC, decide_eq_true_eq]
    exact mem_canon.mpr ⟨hΔ _ hq, hq⟩
  | @botL Γ Δ hb =>
    intro hΓ _
    apply fixpoint
    apply rulesOK_bot
    simp only [decide_eq_true_eq]
    exact mem_canon.mpr ⟨hΓ _ hb, hb⟩
  | @impL Γ Δ a b hm _ _ ih1 ih2 =>
    intro hΓ hΔ
    have hab := closed_imp hU (hΓ _ hm)
    apply fixpoint
    apply rulesOK_impL
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΓ _ hm, hm⟩, ?_⟩
    simp only [impLC, Bool.and_eq_true]
    rw [canon_canon, canon_cons_canon, canon_cons_canon, canon_canon]
    exact ⟨ih1 hΓ (over_cons hab.1 hΔ), ih2 (over_cons hab.2 hΓ) hΔ⟩
  | @impR Γ Δ a b hm _ ih =>
    intro hΓ hΔ
    have hab := closed_imp hU (hΔ _ hm)
    apply fixpoint
    apply rulesOK_impR
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΔ _ hm, hm⟩, ?_⟩
    simp only [impRC]
    rw [canon_cons_canon, canon_cons_canon]
    exact ih (over_cons hab.1 hΓ) (over_cons hab.2 hΔ)
  | @four Γ Δ a hm _ ih =>
    intro hΓ hΔ
    have ha := closed_box hU (hΔ _ hm)
    apply fixpoint
    apply rulesOK_four
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΔ _ hm, hm⟩, ?_⟩
    simp only [fourC]
    rw [canon_boxes_canon]
    exact ih (over_boxes hΓ) (over_single ha)
  | @t Γ Δ a hm _ ih =>
    intro hΓ hΔ
    have ha := closed_box hU (hΓ _ hm)
    apply fixpoint
    apply rulesOK_t
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΓ _ hm, hm⟩, ?_⟩
    simp only [tC]
    rw [canon_cons_canon, canon_canon]
    exact ih (over_cons ha hΓ) hΔ
  | @mon Γ Δ φ ψ θ χ h1 h2 _ _ _ ih1 ih2 ih3 =>
    intro hΓ hΔ
    have o1 := closed_ob hU (hΓ _ h1)
    have o2 := closed_ob hU (hΔ _ h2)
    have hB := over_boxes hΓ
    apply fixpoint
    apply rulesOK_mon
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΓ _ h1, h1⟩,
      List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΔ _ h2, h2⟩, ?_⟩⟩
    simp only [monC, Bool.and_eq_true]
    rw [canon_cons_boxes_canon, canon_cons_boxes_canon, canon_cons_boxes_canon]
    exact ⟨⟨ih1 (over_cons o1.1 hB) (over_single o2.1), ih2 (over_cons o1.2 hB) (over_single o2.2)⟩,
      ih3 (over_cons o2.2 hB) (over_single o1.2)⟩
  | @d1 Γ Δ φ ψ h1 _ ih =>
    intro hΓ _
    have o1 := closed_ob hU (hΓ _ h1)
    apply fixpoint
    apply rulesOK_d1
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΓ _ h1, h1⟩, ?_⟩
    simp only [d1C]
    rw [canon_cons_boxes_canon]
    exact ih (over_cons o1.1 (over_boxes hΓ)) over_nil
  | @d2 Γ Δ φ ψ θ χ h1 h2 _ _ _ ih1 ih2 ih3 =>
    intro hΓ _
    have o1 := closed_ob hU (hΓ _ h1)
    have o2 := closed_ob hU (hΓ _ h2)
    have hB := over_boxes hΓ
    apply fixpoint
    apply rulesOK_d2
    refine List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΓ _ h1, h1⟩,
      List.any_eq_true.mpr ⟨_, mem_canon.mpr ⟨hΓ _ h2, h2⟩, ?_⟩⟩
    simp only [d2C, Bool.and_eq_true]
    rw [canon_cons2_boxes_canon, canon_cons_boxes_canon, canon_cons_boxes_canon]
    exact ⟨⟨ih1 (over_cons o1.1 (over_cons o2.1 hB)) over_nil,
      ih2 (over_cons o1.2 hB) (over_single o2.2)⟩, ih3 (over_cons o2.2 hB) (over_single o1.2)⟩
  | cut hc => cases hc

/-- The decision procedure relative to a universe. -/
def decU (U Γ Δ : List Formula) : Bool := iter U (bound U) (canon U Γ) (canon U Δ)

/-- **Decision procedure** for cut-free GbMDL derivability. -/
def dec (Γ Δ : List Formula) : Bool := decU (univ Γ Δ) Γ Δ

theorem dec_iff (Γ Δ : List Formula) : dec Γ Δ = true ↔ GDeriv Γ Δ :=
  ⟨fun h => (iter_sound _ _ _ _ h).mono canon_sub canon_sub,
    fun h => iter_complete _ closed_univ h over_univ_l over_univ_r⟩

instance (Γ Δ : List Formula) : Decidable (GDeriv Γ Δ) := decidable_of_iff _ (dec_iff Γ Δ)

/-! ## Saturation -/

/-- A sequent closed under the invertible rules: it decides the immediate
subformulas its implications and boxes need. -/
def SatP (Γ Δ : List Formula) : Prop :=
  (∀ a b, Formula.imp a b ∈ Γ → a ∈ Δ ∨ b ∈ Γ) ∧
  (∀ a b, Formula.imp a b ∈ Δ → a ∈ Γ ∧ b ∈ Δ) ∧
  (∀ a, Formula.box a ∈ Γ → a ∈ Γ)

/-- The worlds of the canonical countermodel over `U`: canonical saturated
sequents that GbMDL does not derive. -/
noncomputable def worlds (U : List Formula) : List (List Formula × List Formula) :=
  (allSeq U).filter fun s =>
    @decide (SatP s.1 s.2 ∧ ¬ GDeriv s.1 s.2) (Classical.propDecidable _)

theorem mem_worlds {U : List Formula} {s : List Formula × List Formula} :
    s ∈ worlds U ↔ s ∈ allSeq U ∧ SatP s.1 s.2 ∧ ¬ GDeriv s.1 s.2 := by
  simp [worlds]

/-- How many formulas of `U` are still undecided on either side. -/
def msr (U Γ Δ : List Formula) : Nat :=
  U.countP (fun x => !decide (x ∈ Γ)) + U.countP (fun x => !decide (x ∈ Δ))

theorem countPF_le {U X Y : List Formula} (h : ∀ x ∈ X, x ∈ Y) :
    U.countP (fun x => !decide (x ∈ Y)) ≤ U.countP (fun x => !decide (x ∈ X)) :=
  countP_le_of fun x _ hx => by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
    exact fun hX => hx (h x hX)

theorem countPF_lt {U X Y : List Formula} (h : ∀ x ∈ X, x ∈ Y) {y : Formula} (hyU : y ∈ U)
    (hyX : y ∉ X) (hyY : y ∈ Y) :
    U.countP (fun x => !decide (x ∈ Y)) < U.countP (fun x => !decide (x ∈ X)) :=
  countP_lt_of (by simp [hyY]) (by simp [hyX])
    (fun x _ hx => by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
      exact fun hX => hx (h x hX)) hyU

theorem msr_lt_l {U Γ Δ Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ')
    {y : Formula} (hyU : y ∈ U) (hy : y ∉ Γ) (hy' : y ∈ Γ') : msr U Γ' Δ' < msr U Γ Δ := by
  have := countPF_lt hΓ hyU hy hy'
  have := countPF_le (U := U) hΔ
  unfold msr
  omega

theorem msr_lt_r {U Γ Δ Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ')
    {y : Formula} (hyU : y ∈ U) (hy : y ∉ Δ) (hy' : y ∈ Δ') : msr U Γ' Δ' < msr U Γ Δ := by
  have := countPF_lt hΔ hyU hy hy'
  have := countPF_le (U := U) hΓ
  unfold msr
  omega

theorem sub_refl {X : List Formula} : ∀ x ∈ X, x ∈ X := fun _ hx => hx

theorem sub_cons_self {a : Formula} {X : List Formula} : ∀ x ∈ X, x ∈ a :: X :=
  fun _ hx => List.mem_cons_of_mem _ hx

/-- **Saturation.** Every underivable sequent over a closed universe extends to a
world of the canonical model. -/
theorem saturate {U : List Formula} (hU : Closed U) : ∀ (k : Nat) (Γ Δ : List Formula),
    msr U Γ Δ < k → Over U Γ → Over U Δ → ¬ GDeriv Γ Δ →
    ∃ s ∈ worlds U, (∀ x ∈ Γ, x ∈ s.1) ∧ (∀ x ∈ Δ, x ∈ s.2)
  | 0, _, _, hk, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, Γ, Δ, hk, hΓ, hΔ, hn => by
    by_cases h1 : ∃ a b, Formula.imp a b ∈ Γ ∧ a ∉ Δ ∧ b ∉ Γ
    · obtain ⟨a, b, hm, ha, hb⟩ := h1
      have hab := closed_imp hU (hΓ _ hm)
      by_cases hd : GDeriv Γ (a :: Δ)
      · have hd2 : ¬ GDeriv (b :: Γ) Δ := fun h2 => hn (.impL hm hd h2)
        have hlt := msr_lt_l (U := U) (Δ := Δ) (Δ' := Δ) sub_cons_self sub_refl hab.2 hb
          List.mem_cons_self
        obtain ⟨s, hs, s1, s2⟩ := saturate hU k (b :: Γ) Δ (by omega) (over_cons hab.2 hΓ) hΔ hd2
        exact ⟨s, hs, fun x hx => s1 x (List.mem_cons_of_mem _ hx), s2⟩
      · have hlt := msr_lt_r (U := U) (Γ := Γ) (Γ' := Γ) sub_refl sub_cons_self hab.1 ha
          List.mem_cons_self
        obtain ⟨s, hs, s1, s2⟩ := saturate hU k Γ (a :: Δ) (by omega) hΓ (over_cons hab.1 hΔ) hd
        exact ⟨s, hs, s1, fun x hx => s2 x (List.mem_cons_of_mem _ hx)⟩
    by_cases h2 : ∃ a b, Formula.imp a b ∈ Δ ∧ (a ∉ Γ ∨ b ∉ Δ)
    · obtain ⟨a, b, hm, hab'⟩ := h2
      have hab := closed_imp hU (hΔ _ hm)
      have hn' : ¬ GDeriv (a :: Γ) (b :: Δ) := fun h => hn (.impR hm h)
      have hlt : msr U (a :: Γ) (b :: Δ) < msr U Γ Δ := by
        rcases hab' with ha | hb
        · exact msr_lt_l sub_cons_self sub_cons_self hab.1 ha List.mem_cons_self
        · exact msr_lt_r sub_cons_self sub_cons_self hab.2 hb List.mem_cons_self
      obtain ⟨s, hs, s1, s2⟩ :=
        saturate hU k (a :: Γ) (b :: Δ) (by omega) (over_cons hab.1 hΓ) (over_cons hab.2 hΔ) hn'
      exact ⟨s, hs, fun x hx => s1 x (List.mem_cons_of_mem _ hx),
        fun x hx => s2 x (List.mem_cons_of_mem _ hx)⟩
    by_cases h3 : ∃ a, Formula.box a ∈ Γ ∧ a ∉ Γ
    · obtain ⟨a, hm, ha⟩ := h3
      have haU := closed_box hU (hΓ _ hm)
      have hn' : ¬ GDeriv (a :: Γ) Δ := fun h => hn (.t hm h)
      have hlt := msr_lt_l (U := U) (Δ := Δ) (Δ' := Δ) sub_cons_self sub_refl haU ha
        List.mem_cons_self
      obtain ⟨s, hs, s1, s2⟩ := saturate hU k (a :: Γ) Δ (by omega) (over_cons haU hΓ) hΔ hn'
      exact ⟨s, hs, fun x hx => s1 x (List.mem_cons_of_mem _ hx), s2⟩
    -- saturated: take the canonical representative
    have hsat : SatP Γ Δ :=
      ⟨fun a b hm => Classical.byContradiction fun hc =>
          h1 ⟨a, b, hm, fun ha => hc (Or.inl ha), fun hb => hc (Or.inr hb)⟩,
        fun a b hm => ⟨Classical.byContradiction fun ha => h2 ⟨a, b, hm, Or.inl ha⟩,
          Classical.byContradiction fun hb => h2 ⟨a, b, hm, Or.inr hb⟩⟩,
        fun a hm => Classical.byContradiction fun ha => h3 ⟨a, hm, ha⟩⟩
    have eΓ : ∀ x, x ∈ canon U Γ ↔ x ∈ Γ := fun x => by
      rw [mem_canon]; exact ⟨And.right, fun h => ⟨hΓ x h, h⟩⟩
    have eΔ : ∀ x, x ∈ canon U Δ ↔ x ∈ Δ := fun x => by
      rw [mem_canon]; exact ⟨And.right, fun h => ⟨hΔ x h, h⟩⟩
    refine ⟨(canon U Γ, canon U Δ), mem_worlds.mpr ⟨canon_pair_mem U Γ Δ, ?_, ?_⟩,
      fun x hx => (eΓ x).mpr hx, fun x hx => (eΔ x).mpr hx⟩
    · refine ⟨fun a b hm => ?_, fun a b hm => ?_, fun a hm => ?_⟩
      · rcases hsat.1 a b ((eΓ _).mp hm) with h | h
        · exact Or.inl ((eΔ _).mpr h)
        · exact Or.inr ((eΓ _).mpr h)
      · obtain ⟨h1, h2⟩ := hsat.2.1 a b ((eΔ _).mp hm)
        exact ⟨(eΓ _).mpr h1, (eΔ _).mpr h2⟩
      · exact (eΓ _).mpr (hsat.2.2 a ((eΓ _).mp hm))
    · exact fun h => hn (h.mono canon_sub canon_sub)

/-! ## The canonical countermodel -/

section Model

variable (U : List Formula)

/-- The `i`-th world. -/
noncomputable def wd (i : Fin (worlds U).length) : List Formula × List Formula := (worlds U)[i.val]

theorem wd_facts (i : Fin (worlds U).length) :
    wd U i ∈ allSeq U ∧ SatP (wd U i).1 (wd U i).2 ∧ ¬ GDeriv (wd U i).1 (wd U i).2 :=
  mem_worlds.mp (List.getElem_mem i.isLt)

theorem wd_over1 (i : Fin (worlds U).length) : Over U (wd U i).1 :=
  over_of_mem_subsetsOf (mem_allSeq.mp (wd_facts U i).1).1

theorem wd_over2 (i : Fin (worlds U).length) : Over U (wd U i).2 :=
  over_of_mem_subsetsOf (mem_allSeq.mp (wd_facts U i).1).2

/-- `R i j` iff every boxed formula on the left of `i` is on the left of `j`. -/
noncomputable def cR (i j : Fin (worlds U).length) : Bool :=
  (boxes (wd U i).1).all fun x => decide (x ∈ (wd U j).1)

theorem cR_iff {i j : Fin (worlds U).length} :
    cR U i j = true ↔ ∀ x ∈ boxes (wd U i).1, x ∈ (wd U j).1 := by
  simp [cR]

/-- `X`, `Y` witness `O(φ/ψ)` at `i`: `X` contains the successors where `φ` is
on the left, and `Y` agrees with `ψ` wherever `ψ` is decided. -/
def Wit (i : Fin (worlds U).length) (X Y : Fin (worlds U).length → Bool) (φ ψ : Formula) : Prop :=
  (∀ j, cR U i j = true → φ ∈ (wd U j).1 → X j = true) ∧
  (∀ j, cR U i j = true → ψ ∈ (wd U j).1 → Y j = true) ∧
  (∀ j, cR U i j = true → ψ ∈ (wd U j).2 → Y j = false)

noncomputable def obC (i : Fin (worlds U).length) (X Y : Fin (worlds U).length → Bool) :
    Formula → Bool
  | .ob φ ψ => (List.finRange (worlds U).length).all fun j =>
      (!cR U i j || !decide (φ ∈ (wd U j).1) || X j) &&
      (!cR U i j || !decide (ψ ∈ (wd U j).1) || Y j) &&
      (!cR U i j || !decide (ψ ∈ (wd U j).2) || !Y j)
  | _ => false

theorem bool_imp3 (r d c : Bool) : ((!r || !d || c) = true) ↔ (r = true → d = true → c = true) := by
  cases r <;> cases d <;> cases c <;> decide

theorem obC_ob {i : Fin (worlds U).length} {X Y : Fin (worlds U).length → Bool} {φ ψ : Formula} :
    obC U i X Y (.ob φ ψ) = true ↔ Wit U i X Y φ ψ := by
  simp only [obC, List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, bool_imp3,
    decide_eq_true_eq, Bool.not_eq_true', Wit]
  constructor
  · intro h
    exact ⟨fun j => (h j).1.1, fun j => (h j).1.2, fun j => (h j).2⟩
  · intro h j
    exact ⟨⟨h.1 j, h.2.1 j⟩, h.2.2 j⟩

theorem obC_iff {i : Fin (worlds U).length} {X Y : Fin (worlds U).length → Bool} {x : Formula} :
    obC U i X Y x = true ↔ ∃ φ ψ, x = .ob φ ψ ∧ Wit U i X Y φ ψ := by
  cases x with
  | ob φ ψ =>
    rw [obC_ob]
    constructor
    · intro h
      exact ⟨φ, ψ, rfl, h⟩
    · rintro ⟨φ', ψ', heq, h⟩
      cases heq
      exact h
  | atom p => simp [obC]
  | bot => simp [obC]
  | imp a b => simp [obC]
  | box a => simp [obC]

/-- The canonical frame. -/
noncomputable def cFrame : Frame (worlds U).length where
  R := cR U
  eta := fun i X Y => subsetB X (cR U i) && subsetB Y (cR U i) && (wd U i).1.any (obC U i X Y)

/-- Atoms are true where they are on the left. -/
noncomputable def cVal (p : Nat) (i : Fin (worlds U).length) : Bool :=
  decide (Formula.atom p ∈ (wd U i).1)

theorem eta_iff {i : Fin (worlds U).length} {X Y : Fin (worlds U).length → Bool} :
    (cFrame U).eta i X Y = true ↔
      (∀ j, X j = true → cR U i j = true) ∧ (∀ j, Y j = true → cR U i j = true) ∧
      ∃ φ ψ, Formula.ob φ ψ ∈ (wd U i).1 ∧ Wit U i X Y φ ψ := by
  simp only [cFrame, Bool.and_eq_true, subsetB_iff, List.any_eq_true]
  constructor
  · rintro ⟨⟨h1, h2⟩, x, hx, hw⟩
    obtain ⟨φ, ψ, rfl, hw'⟩ := (obC_iff U).mp hw
    exact ⟨h1, h2, φ, ψ, hx, hw'⟩
  · rintro ⟨h1, h2, φ, ψ, hx, hw⟩
    exact ⟨⟨h1, h2⟩, _, hx, (obC_ob U).mpr hw⟩

variable {U}

/-- Underivable sequents over `U` extend to some world. -/
theorem findWorld (hU : Closed U) {G E : List Formula} (hG : Over U G) (hE : Over U E)
    (hn : ¬ GDeriv G E) :
    ∃ j : Fin (worlds U).length, (∀ x ∈ G, x ∈ (wd U j).1) ∧ (∀ x ∈ E, x ∈ (wd U j).2) := by
  obtain ⟨s, hs, h1, h2⟩ := saturate hU _ G E (Nat.lt_succ_self _) hG hE hn
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
  exact ⟨⟨i, hi⟩, h1, h2⟩

theorem reach {i j : Fin (worlds U).length} {a : Formula}
    (h : ∀ x ∈ a :: boxes (wd U i).1, x ∈ (wd U j).1) : cR U i j = true :=
  (cR_iff U).mpr fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem reach2 {i j : Fin (worlds U).length} {a b : Formula}
    (h : ∀ x ∈ a :: b :: boxes (wd U i).1, x ∈ (wd U j).1) : cR U i j = true :=
  (cR_iff U).mpr fun x hx => h x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))

theorem head_mem {a : Formula} {X Y : List Formula} (h : ∀ x ∈ a :: X, x ∈ Y) : a ∈ Y :=
  h a List.mem_cons_self

theorem second_mem {a b : Formula} {X Y : List Formula} (h : ∀ x ∈ a :: b :: X, x ∈ Y) : b ∈ Y :=
  h b (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The canonical frame is an m-frame. -/
theorem cFrame_mframe (hU : Closed U) : MFrame (cFrame U) where
  refl := fun i => (cR_iff U).mpr fun x hx => (mem_boxes.mp hx).1
  trans := fun i j k hij hjk => (cR_iff U).mpr fun x hx =>
    (cR_iff U).mp hjk x (mem_boxes.mpr ⟨(cR_iff U).mp hij x hx, (mem_boxes.mp hx).2⟩)
  sub := fun i X Y h => by
    have := (eta_iff U).mp h
    exact ⟨this.1, this.2.1⟩
  up := fun i X Y Z h hXY hY => by
    obtain ⟨_, hZ, φ, ψ, hm, w1, w2, w3⟩ := (eta_iff U).mp h
    exact (eta_iff U).mpr ⟨hY, hZ, φ, ψ, hm, fun j hj hφ => hXY j (w1 j hj hφ), w2, w3⟩
  noEmpty := fun i X => by
    cases h : (cFrame U).eta i (fun _ => false) X
    · rfl
    · exfalso
      obtain ⟨_, _, φ, ψ, hm, w1, _, _⟩ := (eta_iff U).mp h
      have hn : ¬ GDeriv (φ :: boxes (wd U i).1) [] := fun hd => (wd_facts U i).2.2 (.d1 hm hd)
      obtain ⟨j, hj, _⟩ := findWorld hU
        (over_cons (closed_ob hU (wd_over1 U i _ hm)).1 (over_boxes (wd_over1 U i))) over_nil hn
      have := w1 j (reach hj) (head_mem hj)
      cases this
  noCompl := fun i X Y h => by
    cases h' : (cFrame U).eta i (fun v => !X v && (cFrame U).R i v) Y
    · rfl
    · exfalso
      obtain ⟨_, _, φ, ψ, hm1, a1, b1, c1⟩ := (eta_iff U).mp h
      obtain ⟨_, _, θ, χ, hm2, a2, b2, c2⟩ := (eta_iff U).mp h'
      have o1 := closed_ob hU (wd_over1 U i _ hm1)
      have o2 := closed_ob hU (wd_over1 U i _ hm2)
      have hB := over_boxes (wd_over1 U i)
      have hnd := (wd_facts U i).2.2
      by_cases e1 : GDeriv (φ :: θ :: boxes (wd U i).1) []
      · by_cases e2 : GDeriv (ψ :: boxes (wd U i).1) [χ]
        · by_cases e3 : GDeriv (χ :: boxes (wd U i).1) [ψ]
          · exact hnd (.d2 hm1 hm2 e1 e2 e3)
          · obtain ⟨j, hj1, hj2⟩ := findWorld hU (over_cons o2.2 hB) (over_single o1.2) e3
            have hR := reach hj1
            have y1 := b2 j hR (head_mem hj1)
            have y2 := c1 j hR (hj2 ψ List.mem_cons_self)
            rw [y1] at y2
            cases y2
        · obtain ⟨j, hj1, hj2⟩ := findWorld hU (over_cons o1.2 hB) (over_single o2.2) e2
          have hR := reach hj1
          have y1 := b1 j hR (head_mem hj1)
          have y2 := c2 j hR (hj2 χ List.mem_cons_self)
          rw [y1] at y2
          cases y2
      · obtain ⟨j, hj1, _⟩ := findWorld hU (over_cons o1.1 (over_cons o2.1 hB)) over_nil e1
        have hR := reach2 hj1
        have x1 := a1 j hR (head_mem hj1)
        have x2 := a2 j hR (second_mem hj1)
        simp only [x1, Bool.not_true, Bool.false_and] at x2
        cases x2

/-- **Truth lemma.** Formulas on the left of a world are true there; formulas on
the right are false. -/
theorem truth (hU : Closed U) : ∀ (φ : Formula) (i : Fin (worlds U).length),
    (φ ∈ (wd U i).1 → (cFrame U).eval (cVal U) φ i = true) ∧
    (φ ∈ (wd U i).2 → (cFrame U).eval (cVal U) φ i = false) := by
  intro φ
  induction φ with
  | atom p =>
    intro i
    refine ⟨fun h => by simp [Frame.eval, cVal, h], fun h => ?_⟩
    simp only [Frame.eval, cVal]
    cases hd : decide (Formula.atom p ∈ (wd U i).1)
    · rfl
    · exact absurd (Der.ax (of_decide_eq_true hd) h) (wd_facts U i).2.2
  | bot =>
    intro i
    exact ⟨fun h => absurd (Der.botL h) (wd_facts U i).2.2, fun _ => rfl⟩
  | imp a b iha ihb =>
    intro i
    have hs := (wd_facts U i).2.1
    constructor
    · intro hm
      rcases hs.1 a b hm with ha | hb
      · exact imp_intro fun h => by rw [(iha i).2 ha] at h; cases h
      · exact imp_intro fun _ => (ihb i).1 hb
    · intro hm
      obtain ⟨ha, hb⟩ := hs.2.1 a b hm
      simp only [Frame.eval, (iha i).1 ha, (ihb i).2 hb]
      rfl
  | box a ih =>
    intro i
    constructor
    · intro hm
      refine box_iff.mpr fun j hj => (ih j).1 ?_
      have : Formula.box a ∈ (wd U j).1 := (cR_iff U).mp hj _ (mem_boxes.mpr ⟨hm, rfl⟩)
      exact (wd_facts U j).2.1.2.2 a this
    · intro hm
      have hn : ¬ GDeriv (boxes (wd U i).1) [a] := fun hd => (wd_facts U i).2.2 (.four hm hd)
      obtain ⟨j, hj1, hj2⟩ := findWorld hU (over_boxes (wd_over1 U i))
        (over_single (closed_box hU (wd_over2 U i _ hm))) hn
      have hR : cR U i j = true := (cR_iff U).mpr hj1
      have hf := (ih j).2 (hj2 a List.mem_cons_self)
      cases hb : (cFrame U).eval (cVal U) (.box a) i
      · rfl
      · rw [(box_iff.mp hb) j hR] at hf
        cases hf
  | ob φ ψ ihφ ihψ =>
    intro i
    constructor
    · intro hm
      rw [ob_eq]
      refine (eta_iff U).mpr ⟨fun j hj => ?_, fun j hj => ?_, φ, ψ, hm,
        fun j hj h => ?_, fun j hj h => ?_, fun j hj h => ?_⟩
      · simp only [Bool.and_eq_true] at hj
        exact hj.2
      · simp only [Bool.and_eq_true] at hj
        exact hj.2
      · simp only [Bool.and_eq_true]
        exact ⟨(ihφ j).1 h, hj⟩
      · simp only [Bool.and_eq_true]
        exact ⟨(ihψ j).1 h, hj⟩
      · simp [(ihψ j).2 h]
    · intro hm
      rw [ob_eq]
      cases he : (cFrame U).eta i (fun v => (cFrame U).eval (cVal U) φ v && (cFrame U).R i v)
          (fun v => (cFrame U).eval (cVal U) ψ v && (cFrame U).R i v)
      · rfl
      · exfalso
        obtain ⟨_, _, φ', ψ', hm', a1, b1, c1⟩ := (eta_iff U).mp he
        have o1 := closed_ob hU (wd_over1 U i _ hm')
        have o2 := closed_ob hU (wd_over2 U i _ hm)
        have hB := over_boxes (wd_over1 U i)
        have hnd := (wd_facts U i).2.2
        by_cases e1 : GDeriv (φ' :: boxes (wd U i).1) [φ]
        · by_cases e2 : GDeriv (ψ' :: boxes (wd U i).1) [ψ]
          · by_cases e3 : GDeriv (ψ :: boxes (wd U i).1) [ψ']
            · exact hnd (.mon hm' hm e1 e2 e3)
            · obtain ⟨j, hj1, hj2⟩ := findWorld hU (over_cons o2.2 hB) (over_single o1.2) e3
              have hR := reach hj1
              have y := c1 j hR (hj2 ψ' List.mem_cons_self)
              have ht := (ihψ j).1 (head_mem hj1)
              simp only [ht, Bool.true_and] at y
              rw [show (cFrame U).R i j = cR U i j from rfl, hR] at y
              cases y
          · obtain ⟨j, hj1, hj2⟩ := findWorld hU (over_cons o1.2 hB) (over_single o2.2) e2
            have hR := reach hj1
            have y := b1 j hR (head_mem hj1)
            have hf := (ihψ j).2 (hj2 ψ List.mem_cons_self)
            simp only [hf, Bool.false_and] at y
            cases y
        · obtain ⟨j, hj1, hj2⟩ := findWorld hU (over_cons o1.1 hB) (over_single o2.1) e1
          have hR := reach hj1
          have y := a1 j hR (head_mem hj1)
          have hf := (ihφ j).2 (hj2 φ List.mem_cons_self)
          simp only [hf, Bool.false_and] at y
          cases y

end Model

/-! ## Completeness, cut admissibility, decidability -/

/-- A cut-free underivable sequent is refuted at a world of the canonical model
over its subformulas. -/
theorem countermodel {Γ Δ : List Formula} (hn : ¬ GDeriv Γ Δ) :
    ∃ i : Fin (worlds (univ Γ Δ)).length,
      (∀ γ ∈ Γ, (cFrame (univ Γ Δ)).eval (cVal (univ Γ Δ)) γ i = true) ∧
      (∀ δ ∈ Δ, (cFrame (univ Γ Δ)).eval (cVal (univ Γ Δ)) δ i = false) := by
  obtain ⟨i, h1, h2⟩ := findWorld closed_univ over_univ_l over_univ_r hn
  exact ⟨i, fun γ hγ => (truth closed_univ γ i).1 (h1 γ hγ),
    fun δ hδ => (truth closed_univ δ i).2 (h2 δ hδ)⟩

/-- **Completeness.** Every sequent valid in all finite m-models has a cut-free
GbMDL derivation. -/
theorem completeness {Γ Δ : List Formula} (h : SValid Γ Δ) : GDeriv Γ Δ := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨i, h1, h2⟩ := countermodel hn
  obtain ⟨δ, hδ, hδt⟩ := h _ _ (cFrame_mframe closed_univ) (cVal _) i h1
  rw [h2 δ hδ] at hδt
  cases hδt

/-- Cut-free GbMDL is sound and complete for finite m-models. -/
theorem gderiv_iff_svalid {Γ Δ : List Formula} : GDeriv Γ Δ ↔ SValid Γ Δ :=
  ⟨Der.sound, completeness⟩

/-- **Cut admissibility** (semantic): whatever GbMDL + Cut derives, GbMDL derives. -/
theorem cut_admissible {Γ Δ : List Formula} (h : GDerivC Γ Δ) : GDeriv Γ Δ :=
  completeness h.sound

/-- Every theorem of the Hilbert system bMDL has a cut-free sequent derivation. -/
theorem hilbert_embedding {φ : Formula} (h : Deriv φ) : GDeriv [] [φ] :=
  completeness ((valid_iff_svalid φ).mp (soundness h))

/-- Validity in finite m-models is cut-free derivability. -/
theorem valid_iff_gderiv (φ : Formula) : Valid φ ↔ GDeriv [] [φ] :=
  (valid_iff_svalid φ).trans gderiv_iff_svalid.symm

instance (φ : Formula) : Decidable (Valid φ) := decidable_of_iff _ (valid_iff_gderiv φ).symm

/-- **Finite model property with a bound.** A non-valid formula fails in an
m-model whose worlds are among the `4^|sub φ|` sequents of its subformulas. -/
theorem fmp {φ : Formula} (h : ¬ Valid φ) :
    ∃ n, n ≤ (allSeq (univ [] [φ])).length ∧
      ∃ F : Frame n, MFrame F ∧ ∃ val w, F.eval val φ w = false := by
  have hn : ¬ GDeriv [] [φ] := fun hd => h ((valid_iff_gderiv φ).mpr hd)
  obtain ⟨i, _, h2⟩ := countermodel hn
  exact ⟨_, List.length_filter_le _ _, cFrame _, cFrame_mframe closed_univ, cVal _, i,
    h2 φ List.mem_cons_self⟩

/-! ## Examples -/

/-- `⊢ ¬O(⊥/θ)`: one application of D₁ (cf. Example 1 of the paper). -/
theorem seq_D (θ : Formula) : GDeriv [] [Formula.neg (.ob .bot θ)] :=
  .impR (List.mem_singleton.mpr rfl) (.d1 List.mem_cons_self (.botL List.mem_cons_self))

/-- The core of the half-hen principle, by D₂: `O(p/q), O(¬p/q) ⇒` — incompatible
acts are not both enjoined under one condition. -/
theorem seq_half_hen (p q : Nat) :
    GDeriv [.ob (.atom p) (.atom q), .ob (Formula.neg (.atom p)) (.atom q)] [] :=
  .d2 List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (.impL (List.mem_cons_of_mem _ List.mem_cons_self)
      (.ax List.mem_cons_self List.mem_cons_self) (.botL List.mem_cons_self))
    (.ax List.mem_cons_self List.mem_cons_self) (.ax List.mem_cons_self List.mem_cons_self)

/-- Axiom (2) itself, cut-free, via completeness. -/
theorem seq_ax2 (φ ψ θ : Formula) :
    GDeriv [] [.imp (.box (.imp ψ (Formula.neg φ))) (Formula.neg (Formula.and (.ob φ θ) (.ob ψ θ)))] :=
  hilbert_embedding (Deriv.ax2 φ ψ θ)

/-- The general prohibition does not strengthen to the desire condition: the
sequent is not derivable even with cut (the two-world śyena model refutes it). -/
theorem seq_no_strengthening :
    ¬ GDerivC [] [.imp prohibition (.ob (Formula.neg harm) desire)] := by
  intro h
  obtain ⟨δ, hδ, hδt⟩ := h.sound 2 syenaFrame syenaFrame_mframe syenaVal 0 (by simp)
  rw [List.mem_singleton] at hδ
  subst hδ
  revert hδt
  decide

/-! ### The decision procedure, run by the kernel

Only derivable sequents are evaluated: acceptance short-circuits once the
derivation height is reached, while refutation would enumerate all `4^|sub|`
sequents. -/

set_option maxRecDepth 100000 in
/-- Axiom T, `□p → p`, decided by the kernel. -/
theorem dec_T : dec [] [.imp (.box (.atom 0)) (.atom 0)] = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Axiom 4, `□p → □□p`, decided by the kernel. -/
theorem dec_four : dec [] [.imp (.box (.atom 0)) (.box (.box (.atom 0)))] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The D-form `¬O(⊥/p)`, decided by the kernel. -/
theorem dec_D : dec [] [Formula.neg (.ob .bot (.atom 0))] = true := by decide +kernel

theorem gderiv_T : GDeriv [] [.imp (.box (.atom 0)) (.atom 0)] := (dec_iff _ _).mp dec_T

end Scripture.Vedic.GbMDL
