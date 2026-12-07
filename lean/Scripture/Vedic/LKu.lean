import Scripture.Vedic.LPr
/-!
# Layer 3 — LKu⁺: Kumārila's Mīmāṃsā deontic logic (deep embedding)

van Berkel, Ciabattoni, Freschi, Gulisano & Olszewski, *Deontic Paradoxes in
Mīmāṃsā Logics: There and Back Again*, J. Logic, Language and Information 32
(2023) 19–62 (doi:10.1007/s10849-022-09375-w), §3.2, Defs. 4–6 and Thm. 3 define
**LKu⁺**, Kumārila's deontic logic.  It extends LPr⁺ (see `Scripture.Vedic.LPr`)
with a third dyadic operator `E(φ/ψ)` ("φ is an elective duty given ψ") and the
schemata (Def. 4):

* (AK7) `(U(φ → ψ) ∧ E(φ/θ)) → E(ψ/θ)`
* (AK8) `E(φ/ψ) → ◊φ`
* (AP5) extended to `E`: `(U((ψ → θ) ∧ (θ → ψ)) ∧ E(φ/ψ)) → E(φ/θ)`.

Their semantics (Def. 5–6) extends the LPr⁺ neighbourhood frame
`ℱ = (W, N_O, N_F)` with `N_E : W → P(P(W) × P(W))` satisfying

1. (vi) `(X, Z) ∈ N_E(w)` and `X ⊆ Y` imply `(Y, Z) ∈ N_E(w)`;
2. (vii) `(X, Y) ∈ N_E(w)` implies `X ≠ ∅`,

with `w ⊨ E(φ/ψ)` iff `(⟦φ‖, ⟦ψ‖) ∈ N_E(w)`.  Condition (vi) corresponds to
(AK7) and (vii) to (AK8); (AP5) for `E` needs no frame condition.


* `soundness` — every theorem of the LKu⁺ Hilbert system is valid in every
  LKu⁺-model (Thm. 3, soundness half);
* the **completeness half** of Thm. 3 is the same canonical-model argument as for
  LPr⁺ and is left open (no `sorry`), as documented in `Scripture.Vedic.LPr`.

Layer: **L3**.
-/


namespace Scripture.Vedic.LKu


/-! ## Syntax -/

/-- The language `L_K`: as `L_P` plus the elective-duty operator `E(·/·)`. -/
inductive Formula where
  | atom : Nat → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | univ : Formula → Formula
  | ob : Formula → Formula → Formula
  | forb : Formula → Formula → Formula
  /-- `en φ θ` is `E(φ/θ)`: φ is an elective duty given θ. -/
  | en : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

def neg (φ : Formula) : Formula := imp φ bot
def top : Formula := neg bot
def and (φ ψ : Formula) : Formula := neg (imp φ (neg ψ))
def iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)
def dia (φ : Formula) : Formula := neg (univ (neg φ))

end Formula

open Formula

/-! ## Propositional tautologies over deontic atoms -/

def propEval (f : Formula → Bool) : Formula → Bool
  | .bot => false
  | .imp a b => !propEval f a || propEval f b
  | φ => f φ

def Taut (φ : Formula) : Prop := ∀ f, propEval f φ = true

def patoms : Formula → List Formula
  | .bot => []
  | .imp a b => patoms a ++ patoms b
  | φ => [φ]

theorem propEval_congr {f g : Formula → Bool} :
    ∀ φ, (∀ χ ∈ patoms φ, f χ = g χ) → propEval f φ = propEval g φ
  | .atom p, h => h _ (by simp [patoms])
  | .bot, _ => rfl
  | .imp a b, h => by
    simp only [propEval]
    rw [propEval_congr a (fun χ hχ => h χ (by simp [patoms, hχ])),
      propEval_congr b (fun χ hχ => h χ (by simp [patoms, hχ]))]
  | .univ a, h => h _ (by simp [patoms])
  | .ob a b, h => h _ (by simp [patoms])
  | .forb a b, h => h _ (by simp [patoms])
  | .en a b, h => h _ (by simp [patoms])

def assign : List Formula → List (Formula → Bool)
  | [] => [fun _ => false]
  | a :: as =>
    if a ∈ as then assign as
    else (assign as).flatMap fun f =>
      [fun χ => if χ = a then false else f χ, fun χ => if χ = a then true else f χ]

theorem assign_complete : ∀ (as : List Formula) (g : Formula → Bool),
    ∃ f ∈ assign as, ∀ χ ∈ as, f χ = g χ
  | [], _ => ⟨_, List.mem_singleton_self _, fun _ h => by cases h⟩
  | a :: as, g => by
    obtain ⟨f, hf, hfg⟩ := assign_complete as g
    by_cases ha : a ∈ as
    · refine ⟨f, by simp [assign, ha, hf], fun χ hχ => ?_⟩
      rcases List.mem_cons.mp hχ with rfl | hχ
      · exact hfg _ ha
      · exact hfg _ hχ
    · refine ⟨fun χ => if χ = a then g a else f χ, ?_, fun χ hχ => ?_⟩
      · simp only [assign, ha, ite_false, List.mem_flatMap]
        refine ⟨f, hf, ?_⟩
        cases g a <;> simp
      · by_cases hχa : χ = a
        · subst hχa; simp
        · simp only [hχa, ite_false]
          exact hfg _ ((List.mem_cons.mp hχ).resolve_left hχa)

def tautB (φ : Formula) : Bool := (assign (patoms φ)).all fun f => propEval f φ

theorem tautB_sound {φ : Formula} (h : tautB φ = true) : Taut φ := by
  intro g
  obtain ⟨f, hf, hfg⟩ := assign_complete (patoms φ) g
  simp only [tautB, List.all_eq_true] at h
  rw [← propEval_congr φ hfg]
  exact h f hf

/-! ## Neighbourhood frames and models -/

/-- An LKu⁺-frame: worlds and neighbourhood functions `N_O`, `N_F`, `N_E`
(Def. 5). -/
structure Frame where
  W : Type
  no : W → (W → Prop) → (W → Prop) → Prop
  nf : W → (W → Prop) → (W → Prop) → Prop
  ne : W → (W → Prop) → (W → Prop) → Prop

variable {F : Frame}

/-- The frame conditions (i)–(vii) of Defs. 2 and 5. -/
structure LKuFrame (F : Frame) : Prop where
  upO : ∀ w X Z Y, F.no w X Z → (∀ v, X v → Y v) → F.no w Y Z
  downF : ∀ w X Z Y, F.nf w X Z → (∀ v, Y v → X v) → F.nf w Y Z
  complO : ∀ w X Y, F.no w X Y → ¬ F.no w (fun v => ¬ X v) Y
  complF : ∀ w X Y, F.nf w X Y → ¬ F.nf w (fun v => ¬ X v) Y
  disj : ∀ w X Z, F.no w X Z → ¬ F.nf w X Z
  inter : ∀ w X Y, (∃ v, X v ∧ Y v) →
    F.no w X (fun _ => True) → F.no w Y (fun _ => True) →
    F.no w (fun v => X v ∧ Y v) (fun _ => True)
  /-- (vi) upward closure of `N_E` in the first argument. -/
  upE : ∀ w X Z Y, F.ne w X Z → (∀ v, X v → Y v) → F.ne w Y Z
  /-- (vii) the first argument of `N_E` is nonempty. -/
  nonE : ∀ w X Y, F.ne w X Y → ∃ v, X v

abbrev Val (F : Frame) := Nat → (F.W → Prop)

/-- Satisfaction (Def. 6). -/
def Sat (F : Frame) (V : Val F) : Formula → F.W → Prop
  | .atom p, w => V p w
  | .bot, _ => False
  | .imp a b, w => Sat F V a w → Sat F V b w
  | .univ a, _ => ∀ v, Sat F V a v
  | .ob a b, w => F.no w (fun v => Sat F V a v) (fun v => Sat F V b v)
  | .forb a b, w => F.nf w (fun v => Sat F V a v) (fun v => Sat F V b v)
  | .en a b, w => F.ne w (fun v => Sat F V a v) (fun v => Sat F V b v)

def Valid (φ : Formula) : Prop :=
  ∀ (F : Frame) (hF : LKuFrame F) (V : Val F) (w : F.W), Sat F V φ w

/-! ## Bridging `Sat` and propositional tautologies -/

section Bridge

noncomputable def evalBool (F : Frame) (V : Val F) (w : F.W) : Formula → Bool :=
  fun χ => @ite Bool (Sat F V χ w) (Classical.propDecidable (Sat F V χ w)) true false

theorem evalBool_true (F : Frame) (V : Val F) (w : F.W) {φ : Formula} (h : Sat F V φ w) :
    evalBool F V w φ = true := by
  simp only [evalBool]; split <;> simp_all

theorem evalBool_false (F : Frame) (V : Val F) (w : F.W) {φ : Formula} (h : ¬ Sat F V φ w) :
    evalBool F V w φ = false := by
  simp only [evalBool]; split <;> simp_all

theorem propEval_iff (F : Frame) (V : Val F) (w : F.W) :
    ∀ {φ : Formula}, propEval (evalBool F V w) φ = true ↔ Sat F V φ w := by
  intro φ
  induction φ with
  | atom p =>
    simp only [propEval]
    constructor
    · intro h
      by_cases hs : Sat F V (.atom p) w
      · exact hs
      · rw [evalBool_false F V w hs] at h; cases h
    · intro h; rw [evalBool_true F V w h]
  | bot =>
    constructor
    · intro h; cases h
    · intro h; exact h.elim
  | imp a b ih_a ih_b =>
    simp only [propEval]
    constructor
    · intro h ha
      have pa : propEval (evalBool F V w) a = true := ih_a.mpr ha
      have pb : propEval (evalBool F V w) b = true := by
        rw [pa] at h; simpa using h
      exact ih_b.mp pb
    · intro h
      by_cases ha : Sat F V a w
      · have pa := ih_a.mpr ha
        have pb := ih_b.mpr (h ha)
        simp [pa, pb]
      · have pa : propEval (evalBool F V w) a = false := by
          cases hpa : propEval (evalBool F V w) a <;> simp_all
        simp [pa]
  | univ a =>
    simp only [propEval]
    constructor
    · intro h
      by_cases hs : Sat F V (.univ a) w
      · exact hs
      · rw [evalBool_false F V w hs] at h; cases h
    · intro h; rw [evalBool_true F V w h]
  | ob a b =>
    simp only [propEval]
    constructor
    · intro h
      by_cases hs : Sat F V (.ob a b) w
      · exact hs
      · rw [evalBool_false F V w hs] at h; cases h
    · intro h; rw [evalBool_true F V w h]
  | forb a b =>
    simp only [propEval]
    constructor
    · intro h
      by_cases hs : Sat F V (.forb a b) w
      · exact hs
      · rw [evalBool_false F V w hs] at h; cases h
    · intro h; rw [evalBool_true F V w h]
  | en a b =>
    simp only [propEval]
    constructor
    · intro h
      by_cases hs : Sat F V (.en a b) w
      · exact hs
      · rw [evalBool_false F V w hs] at h; cases h
    · intro h; rw [evalBool_true F V w h]

theorem taut_sat (F : Frame) (V : Val F) (w : F.W) {φ : Formula} (h : Taut φ) :
    Sat F V φ w :=
  (propEval_iff F V w).mp (h (evalBool F V w))

end Bridge

/-! ## The Hilbert system -/

/-- Theorems of LKu⁺: LPr⁺ plus (AK7), (AK8) and (AP5) for `E`. -/
inductive Deriv : Formula → Prop
  | taut {φ} : Taut φ → Deriv φ
  | kU (φ ψ) : Deriv (.imp (.univ (.imp φ ψ)) (.imp (.univ φ) (.univ ψ)))
  | tU (φ) : Deriv (.imp (.univ φ) φ)
  | fU (φ) : Deriv (.imp (.univ φ) (.univ (.univ φ)))
  | fvU (φ) : Deriv (.imp (.neg (.univ φ)) (.univ (.neg (.univ φ))))
  | ap1 (φ ψ θ) : Deriv (.imp (.and (.univ (.imp φ ψ)) (.ob φ θ)) (.ob ψ θ))
  | ap2 (φ ψ θ) : Deriv (.imp (.and (.univ (.imp φ ψ)) (.forb ψ θ)) (.forb φ θ))
  | ap3O (φ θ) : Deriv (.neg (.and (.ob φ θ) (.ob (.neg φ) θ)))
  | ap3F (φ θ) : Deriv (.neg (.and (.forb φ θ) (.forb (.neg φ) θ)))
  | ap4 (φ θ) : Deriv (.neg (.and (.ob φ θ) (.forb φ θ)))
  | ap5O (φ ψ θ) :
      Deriv (.imp (.and (.univ (.and (.imp ψ θ) (.imp θ ψ))) (.ob φ ψ)) (.ob φ θ))
  | ap5F (φ ψ θ) :
      Deriv (.imp (.and (.univ (.and (.imp ψ θ) (.imp θ ψ))) (.forb φ ψ)) (.forb φ θ))
  | ap5E (φ ψ θ) :
      Deriv (.imp (.and (.univ (.and (.imp ψ θ) (.imp θ ψ))) (.en φ ψ)) (.en φ θ))
  | ap6 (φ θ) :
      Deriv (.imp (.and (.dia (.and φ θ)) (.and (.ob φ top) (.ob θ top)))
        (.ob (.and φ θ) top))
  | ak7 (φ ψ θ) : Deriv (.imp (.and (.univ (.imp φ ψ)) (.en φ θ)) (.en ψ θ))
  | ak8 (φ ψ) : Deriv (.imp (.en φ ψ) (.dia φ))
  | mp {φ ψ} : Deriv (.imp φ ψ) → Deriv φ → Deriv ψ
  | nec {φ} : Deriv φ → Deriv (.univ φ)

/-! ## Soundness (Thm. 3, soundness half) -/

section Sound

variable {F : Frame} {V : Val F} {w : F.W}

theorem neg_sat {φ : Formula} : Sat F V (.neg φ) w ↔ ¬ Sat F V φ w := Iff.rfl

theorem top_sat : Sat F V top w ↔ True := ⟨fun _ => trivial, fun _ h => h⟩

theorem and_sat {φ ψ : Formula} :
    Sat F V (.and φ ψ) w ↔ Sat F V φ w ∧ Sat F V ψ w := by
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction fun hna => h (fun hf => (hna hf).elim)
    · exact Classical.byContradiction fun hnψ => h (fun _ => hnψ)
  · rintro ⟨ha, hb⟩ h
    exact (h ha) hb

theorem ap1_valid (hF : LKuFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.imp φ ψ)) (.ob φ θ)) (.ob ψ θ)) w := by
  intro h
  obtain ⟨hu, ho⟩ := and_sat.mp h
  exact hF.upO w _ _ _ ho (fun v hv => hu v hv)

theorem ap2_valid (hF : LKuFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.imp φ ψ)) (.forb ψ θ)) (.forb φ θ)) w := by
  intro h
  obtain ⟨hu, hf⟩ := and_sat.mp h
  exact hF.downF w _ _ _ hf (fun v hv => hu v hv)

theorem ap3O_valid (hF : LKuFrame F) (φ θ : Formula) :
    Sat F V (.neg (.and (.ob φ θ) (.ob (.neg φ) θ))) w := by
  intro h
  obtain ⟨h1, h2⟩ := and_sat.mp h
  exact hF.complO w _ _ h1 h2

theorem ap3F_valid (hF : LKuFrame F) (φ θ : Formula) :
    Sat F V (.neg (.and (.forb φ θ) (.forb (.neg φ) θ))) w := by
  intro h
  obtain ⟨h1, h2⟩ := and_sat.mp h
  exact hF.complF w _ _ h1 h2

theorem ap4_valid (hF : LKuFrame F) (φ θ : Formula) :
    Sat F V (.neg (.and (.ob φ θ) (.forb φ θ))) w := by
  intro h
  obtain ⟨h1, h2⟩ := and_sat.mp h
  exact hF.disj w _ _ h1 h2

theorem ap5O_valid (hF : LKuFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.and (.imp ψ θ) (.imp θ ψ))) (.ob φ ψ)) (.ob φ θ)) w := by
  intro h
  obtain ⟨hu, ho⟩ := and_sat.mp h
  have hset : (fun v => Sat F V θ v) = (fun v => Sat F V ψ v) := by
    funext v
    obtain ⟨h1, h2⟩ := and_sat.mp (hu v)
    exact propext ⟨h2, h1⟩
  show F.no w (fun v => Sat F V φ v) (fun v => Sat F V θ v)
  rw [hset]
  exact ho

theorem ap5F_valid (hF : LKuFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.and (.imp ψ θ) (.imp θ ψ))) (.forb φ ψ)) (.forb φ θ)) w := by
  intro h
  obtain ⟨hu, hf⟩ := and_sat.mp h
  have hset : (fun v => Sat F V θ v) = (fun v => Sat F V ψ v) := by
    funext v
    obtain ⟨h1, h2⟩ := and_sat.mp (hu v)
    exact propext ⟨h2, h1⟩
  show F.nf w (fun v => Sat F V φ v) (fun v => Sat F V θ v)
  rw [hset]
  exact hf

theorem ap5E_valid (hF : LKuFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.and (.imp ψ θ) (.imp θ ψ))) (.en φ ψ)) (.en φ θ)) w := by
  intro h
  obtain ⟨hu, he⟩ := and_sat.mp h
  have hset : (fun v => Sat F V θ v) = (fun v => Sat F V ψ v) := by
    funext v
    obtain ⟨h1, h2⟩ := and_sat.mp (hu v)
    exact propext ⟨h2, h1⟩
  show F.ne w (fun v => Sat F V φ v) (fun v => Sat F V θ v)
  rw [hset]
  exact he

theorem ap6_valid (hF : LKuFrame F) (φ θ : Formula) :
    Sat F V (.imp (.and (.dia (.and φ θ)) (.and (.ob φ top) (.ob θ top)))
      (.ob (.and φ θ) top)) w := by
  intro h
  obtain ⟨hdia, hrest⟩ := and_sat.mp h
  obtain ⟨h1, h2⟩ := and_sat.mp hrest
  have h1' : F.no w (fun v => Sat F V φ v) (fun v => Sat F V top v) := h1
  have h2' : F.no w (fun v => Sat F V θ v) (fun v => Sat F V top v) := h2
  show F.no w (fun v => Sat F V (.and φ θ) v) (fun v => Sat F V top v)
  have hd : ∃ v, Sat F V (.and φ θ) v :=
    Classical.byContradiction fun hnex => hdia (fun v hv => hnex ⟨v, hv⟩)
  obtain ⟨v0, hv0⟩ := hd
  rw [and_sat] at hv0
  have htop : (fun v => Sat F V top v) = (fun _ => True) := by
    funext v; exact propext (top_sat (w := v))
  have hφθ : (fun v => Sat F V (.and φ θ) v) = (fun v => Sat F V φ v ∧ Sat F V θ v) := by
    funext v; exact propext (and_sat (φ := φ) (ψ := θ) (w := v))
  rw [htop] at h1' h2' ⊢
  rw [hφθ]
  exact hF.inter w _ _ ⟨v0, hv0.1, hv0.2⟩ h1' h2'

theorem ak7_valid (hF : LKuFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.imp φ ψ)) (.en φ θ)) (.en ψ θ)) w := by
  intro h
  obtain ⟨hu, he⟩ := and_sat.mp h
  exact hF.upE w _ _ _ he (fun v hv => hu v hv)

theorem ak8_valid (hF : LKuFrame F) (φ ψ : Formula) :
    Sat F V (.imp (.en φ ψ) (.dia φ)) w := by
  intro h
  obtain ⟨v, hv⟩ := hF.nonE w _ _ h
  intro hu
  exact hu v hv

/-- **Soundness.** Every theorem of LKu⁺ is valid in every LKu⁺-model. -/
theorem soundness {φ : Formula} (h : Deriv φ) : Valid φ := by
  intro F hF
  induction h with
  | taut ht => intro V w; exact taut_sat F V w ht
  | kU φ ψ => intro V w; exact fun h1 h2 v => h1 v (h2 v)
  | tU φ => intro V w; exact fun h => h w
  | fU φ => intro V w; exact fun h v u => h u
  | fvU φ => intro V w; exact fun h v => h
  | ap1 φ ψ θ => intro V w; exact ap1_valid hF φ ψ θ
  | ap2 φ ψ θ => intro V w; exact ap2_valid hF φ ψ θ
  | ap3O φ θ => intro V w; exact ap3O_valid hF φ θ
  | ap3F φ θ => intro V w; exact ap3F_valid hF φ θ
  | ap4 φ θ => intro V w; exact ap4_valid hF φ θ
  | ap5O φ ψ θ => intro V w; exact ap5O_valid hF φ ψ θ
  | ap5F φ ψ θ => intro V w; exact ap5F_valid hF φ ψ θ
  | ap5E φ ψ θ => intro V w; exact ap5E_valid hF φ ψ θ
  | ap6 φ θ => intro V w; exact ap6_valid hF φ θ
  | ak7 φ ψ θ => intro V w; exact ak7_valid hF φ ψ θ
  | ak8 φ ψ => intro V w; exact ak8_valid hF φ ψ
  | mp _ _ ih1 ih2 => intro V w; exact ih1 V w (ih2 V w)
  | nec _ ih => intro V w; exact fun v => ih V v

end Sound

/-! ## Completeness (open) -/

/-
Thm. 3 (converse half) follows the same canonical-model argument as LPr⁺ (the
paper presents it once, for LKu⁺, in Appendix A); it is left open here for the
same reasons documented in `Scripture.Vedic.LPr` (Lindenbaum + enumeration +
verification that the generated submodel satisfies (i)–(vii) and the truth
lemma).  No `sorry` is introduced.
-/

end Scripture.Vedic.LKu