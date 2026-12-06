/-!
# Layer 3 — LPr⁺: Prābhākara's Mīmāṃsā deontic logic (deep embedding)

van Berkel, Ciabattoni, Freschi, Gulisano & Olszewski, *Deontic Paradoxes in
Mīmāṃsā Logics: There and Back Again*, J. Logic, Language and Information 32
(2023) 19–62 (doi:10.1007/s10849-022-09375-w), §3.1, Defs. 1–3, Lemma 1 and
Thm. 2 define **LPr⁺**, Prābhākara's deontic logic.  It extends S5 for the
global necessity modality `U` with two dyadic operators `O(φ/θ)` ("φ is
obligatory given θ") and `F(φ/θ)` ("φ is forbidden given θ") and the schemata
(Def. 1):

* (AP1) `(U(φ → ψ) ∧ O(φ/θ)) → O(ψ/θ)`
* (AP2) `(U(φ → ψ) ∧ F(ψ/θ)) → F(φ/θ)`
* (AP3) `¬(X(φ/θ) ∧ X(¬φ/θ))` for `X ∈ {O, F}`
* (AP4) `¬(O(φ/θ) ∧ F(φ/θ))`
* (AP5) `(U((ψ → θ) ∧ (θ → ψ)) ∧ X(φ/ψ)) → X(φ/θ)` for `X ∈ {O, F}`
* (AP6) `(◊(φ ∧ θ) ∧ O(φ/⊤) ∧ O(θ/⊤)) → O(φ ∧ θ/⊤)`

Their semantics (Def. 2–3) is a neighbourhood frame `℘ = (W, N_O, N_F)` with
`N_X : W → P(P(W) × P(W))` satisfying

1. (i)  `(X, Z) ∈ N_O(w)` and `X ⊆ Y` imply `(Y, Z) ∈ N_O(w)`;
2. (ii) `(X, Z) ∈ N_F(w)` and `Y ⊆ X` imply `(Y, Z) ∈ N_F(w)`;
3. (iii) `(X, Y) ∈ N_X(w)` implies `(X̄, Y) ∉ N_X(w)`;
4. (iv) `(X, Z) ∈ N_O(w)` implies `(X, Z) ∉ N_F(w)`;
5. (v)  `X ∩ Y ≠ ∅` and `(X, W), (Y, W) ∈ N_O(w)` imply `(X ∩ Y, W) ∈ N_O(w)`,

with `w ⊨ X(φ/ψ)` iff `(⟦φ‖, ⟦ψ‖) ∈ N_X(w)` and `w ⊨ Uφ` iff `φ` holds at
every world.  Conditions (i),(ii) correspond to (AP1),(AP2), (iii),(iv) to
(AP3),(AP4), and (v) to (AP6); (AP5) needs no frame condition.

This module is a **deep embedding** over arbitrary (not necessarily finite)
neighbourhood frames, mirroring the architecture of `Scripture.Vedic.BMDL`:

* `soundness` — every theorem of the Hilbert system (`Deriv`) is valid in every
  LPr⁺-model (Thm. 2, soundness half); each axiom schema is proved valid from
  the matching frame condition (`ap1_valid` … `ap6_valid`);
* `lemma1_1`, `lemma1_2`, `lemma1_3` — the three derivable formulas of Lemma 1,
  proved from (AP1)–(AP4) with the propositional glue `tautB`;
* `LPrFrame` — the frame conditions (i)–(v) as a `Prop`-valued structure.

The **completeness half** of Thm. 2 (validity ⇒ theorem) is the canonical-model
argument of the paper's Appendix A.  It is *not* mechanized here: it requires
Lindenbaum's lemma, a countable enumeration of `Formula`, and verification that
the generated submodel of the canonical model satisfies (i)–(v) together with
the truth lemma.  That construction is described in the comment at the end of
the file (`canonicalModelSketch`) but is left open; no `sorry` is introduced.

Layer: **L3**.
-/

namespace Scripture.Vedic.LPr

/-! ## Syntax -/

/-- The language `L_P`: atoms, `⊥`, `→`, the global modality `U`, and the two
dyadic deontic operators `O(·/·)`, `F(·/·)`.  `¬`, `∨`, `⊤`, `∧`, `◊` are
defined below, as in the paper's BNF. -/
inductive Formula where
  | atom : Nat → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | univ : Formula → Formula
  /-- `ob φ θ` is `O(φ/θ)`: φ is obligatory given θ. -/
  | ob : Formula → Formula → Formula
  /-- `forb φ θ` is `F(φ/θ)`: φ is forbidden given θ. -/
  | forb : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

def neg (φ : Formula) : Formula := imp φ bot
def top : Formula := neg bot
def and (φ ψ : Formula) : Formula := neg (imp φ (neg ψ))
def or (φ ψ : Formula) : Formula := neg (imp (neg φ) (neg ψ))
def iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)
/-- `◊φ`, the dual of `U`. -/
def dia (φ : Formula) : Formula := neg (univ (neg φ))

end Formula

open Formula

/-! ## Propositional tautologies over deontic atoms -/

/-- Classical evaluation treating atoms, `U`- and deontic subformulas as opaque,
as in `Scripture.Vedic.BMDL`. -/
def propEval (f : Formula → Bool) : Formula → Bool
  | .bot => false
  | .imp a b => !propEval f a || propEval f b
  | φ => f φ

def Taut (φ : Formula) : Prop := ∀ f, propEval f φ = true

/-- Propositional atoms (maximal non-`→`, non-`⊥` subformulas). -/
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

/-- All Boolean assignments to a list of formulas (duplicates skipped). -/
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

/-- Decision procedure for `Taut`. -/
def tautB (φ : Formula) : Bool := (assign (patoms φ)).all fun f => propEval f φ

theorem tautB_sound {φ : Formula} (h : tautB φ = true) : Taut φ := by
  intro g
  obtain ⟨f, hf, hfg⟩ := assign_complete (patoms φ) g
  simp only [tautB, List.all_eq_true] at h
  rw [← propEval_congr φ hfg]
  exact h f hf

/-! ## Neighbourhood frames and models -/

/-- An LPr⁺-frame: a type of worlds and two neighbourhood functions
`N_O`, `N_F : W → (W → Prop) → (W → Prop) → Prop` (Def. 2). -/
structure Frame where
  W : Type
  no : W → (W → Prop) → (W → Prop) → Prop
  nf : W → (W → Prop) → (W → Prop) → Prop

variable {F : Frame}

/-- The frame conditions (i)–(v) of Def. 2. -/
structure LPrFrame (F : Frame) : Prop where
  /-- (i) upward closure of `N_O` in the first argument. -/
  upO : ∀ w X Z Y, F.no w X Z → (∀ v, X v → Y v) → F.no w Y Z
  /-- (ii) downward closure of `N_F` in the first argument. -/
  downF : ∀ w X Z Y, F.nf w X Z → (∀ v, Y v → X v) → F.nf w Y Z
  /-- (iii) `N_O` excludes the complement of its first argument. -/
  complO : ∀ w X Y, F.no w X Y → ¬ F.no w (fun v => ¬ X v) Y
  /-- (iii) `N_F` excludes the complement of its first argument. -/
  complF : ∀ w X Y, F.nf w X Y → ¬ F.nf w (fun v => ¬ X v) Y
  /-- (iv) `N_O` and `N_F` are disjoint. -/
  disj : ∀ w X Z, F.no w X Z → ¬ F.nf w X Z
  /-- (v) `N_O` is closed under nonempty intersection over the whole set. -/
  inter : ∀ w X Y, (∃ v, X v ∧ Y v) →
    F.no w X (fun _ => True) → F.no w Y (fun _ => True) →
    F.no w (fun v => X v ∧ Y v) (fun _ => True)

/-- A valuation: atoms to sets of worlds. -/
abbrev Val (F : Frame) := Nat → (F.W → Prop)

/-- Satisfaction `M_P, w ⊨ φ` (Def. 3). -/
def Sat (F : Frame) (V : Val F) : Formula → F.W → Prop
  | .atom p, w => V p w
  | .bot, _ => False
  | .imp a b, w => Sat F V a w → Sat F V b w
  | .univ a, _ => ∀ v, Sat F V a v
  | .ob a b, w => F.no w (fun v => Sat F V a v) (fun v => Sat F V b v)
  | .forb a b, w => F.nf w (fun v => Sat F V a v) (fun v => Sat F V b v)

/-- Validity on all LPr⁺-models: `φ` is true at every world of every model. -/
def Valid (φ : Formula) : Prop :=
  ∀ (F : Frame) (hF : LPrFrame F) (V : Val F) (w : F.W), Sat F V φ w

/-! ## Bridging `Sat` and propositional tautologies -/

section Bridge

/-- The classical Boolean reading of `Sat` at `w`. -/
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
          cases hpa : propEval (evalBool F V w) a <;> simp_all [ih_a]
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

/-- **Tautologies are valid.** -/
theorem taut_sat (F : Frame) (V : Val F) (w : F.W) {φ : Formula} (h : Taut φ) :
    Sat F V φ w :=
  (propEval_iff F V w).mp (h (evalBool F V w))

end Bridge

/-! ## The Hilbert system -/

/-- Theorems of LPr⁺: classical tautologies, S5 for `U`, (AP1)–(AP6), modus
ponens and necessitation. -/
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
  | ap6 (φ θ) :
      Deriv (.imp (.and (.dia (.and φ θ)) (.and (.ob φ top) (.ob θ top)))
        (.ob (.and φ θ) top))
  | mp {φ ψ} : Deriv (.imp φ ψ) → Deriv φ → Deriv ψ
  | nec {φ} : Deriv φ → Deriv (.univ φ)

/-! ## Soundness (Thm. 2, soundness half) -/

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

theorem ap1_valid (hF : LPrFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.imp φ ψ)) (.ob φ θ)) (.ob ψ θ)) w := by
  intro h
  obtain ⟨hu, ho⟩ := and_sat.mp h
  exact hF.upO w (fun v => Sat F V φ v) (fun v => Sat F V θ v) (fun v => Sat F V ψ v)
    ho (fun v hv => hu v hv)

theorem ap2_valid (hF : LPrFrame F) (φ ψ θ : Formula) :
    Sat F V (.imp (.and (.univ (.imp φ ψ)) (.forb ψ θ)) (.forb φ θ)) w := by
  intro h
  obtain ⟨hu, hf⟩ := and_sat.mp h
  exact hF.downF w (fun v => Sat F V ψ v) (fun v => Sat F V θ v) (fun v => Sat F V φ v)
    hf (fun v hv => hu v hv)

theorem ap3O_valid (hF : LPrFrame F) (φ θ : Formula) :
    Sat F V (.neg (.and (.ob φ θ) (.ob (.neg φ) θ))) w := by
  intro h
  obtain ⟨h1, h2⟩ := and_sat.mp h
  exact hF.complO w (fun v => Sat F V φ v) (fun v => Sat F V θ v) h1 h2

theorem ap3F_valid (hF : LPrFrame F) (φ θ : Formula) :
    Sat F V (.neg (.and (.forb φ θ) (.forb (.neg φ) θ))) w := by
  intro h
  obtain ⟨h1, h2⟩ := and_sat.mp h
  exact hF.complF w (fun v => Sat F V φ v) (fun v => Sat F V θ v) h1 h2

theorem ap4_valid (hF : LPrFrame F) (φ θ : Formula) :
    Sat F V (.neg (.and (.ob φ θ) (.forb φ θ))) w := by
  intro h
  obtain ⟨h1, h2⟩ := and_sat.mp h
  exact hF.disj w (fun v => Sat F V φ v) (fun v => Sat F V θ v) h1 h2
theorem ap5O_valid (hF : LPrFrame F) (φ ψ θ : Formula) :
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

theorem ap5F_valid (hF : LPrFrame F) (φ ψ θ : Formula) :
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

theorem ap6_valid (hF : LPrFrame F) (φ θ : Formula) :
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
  exact hF.inter w (fun v => Sat F V φ v) (fun v => Sat F V θ v) ⟨v0, hv0.1, hv0.2⟩ h1' h2'

/-- **Soundness.** Every theorem of LPr⁺ is valid in every LPr⁺-model. -/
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
  | ap6 φ θ => intro V w; exact ap6_valid hF φ θ
  | mp _ _ ih1 ih2 => intro V w; exact ih1 V w (ih2 V w)
  | nec _ ih => intro V w; exact fun v => ih V v

end Sound

/-! ## Lemma 1: three derivable formulas -/

/-- The propositional shape `((A∧B)→D) → (¬(C∧D) → (A→¬(B∧C)))`, valid for any
four formulas read as opaque atoms. -/
theorem glueO (A B C D : Formula) :
    Taut (.imp (.imp (.and A B) D) (.imp (.neg (.and C D)) (.imp A (.neg (.and B C))))) := by
  intro f
  by_cases ha : propEval f A = true <;> by_cases hb : propEval f B = true <;>
    by_cases hc : propEval f C = true <;> by_cases hd : propEval f D = true <;>
    simp [ha, hb, hc, hd, Formula.and, Formula.neg, propEval]

/-- The shape `((A∧B)→D) → (¬(C∧D) → (A→¬(C∧B)))`. -/
theorem glueF (A B C D : Formula) :
    Taut (.imp (.imp (.and A B) D) (.imp (.neg (.and C D)) (.imp A (.neg (.and C B))))) := by
  intro f
  by_cases ha : propEval f A = true <;> by_cases hb : propEval f B = true <;>
    by_cases hc : propEval f C = true <;> by_cases hd : propEval f D = true <;>
    simp [ha, hb, hc, hd, Formula.and, Formula.neg, propEval]

/-- The shape `((A∧B)→D) → (¬(D∧C) → (A→¬(B∧C)))`. -/
theorem glueM (A B C D : Formula) :
    Taut (.imp (.imp (.and A B) D) (.imp (.neg (.and D C)) (.imp A (.neg (.and B C))))) := by
  intro f
  by_cases ha : propEval f A = true <;> by_cases hb : propEval f B = true <;>
    by_cases hc : propEval f C = true <;> by_cases hd : propEval f D = true <;>
    simp [ha, hb, hc, hd, Formula.and, Formula.neg, propEval]

/-- Lemma 1 (1): `U(φ → ¬ψ) → ¬(O(φ/θ) ∧ O(ψ/θ))`. -/
theorem lemma1_1 (φ ψ θ : Formula) :
    Deriv (.imp (.univ (.imp φ (.neg ψ))) (.neg (.and (.ob φ θ) (.ob ψ θ)))) := by
  let A : Formula := .univ (.imp φ (.neg ψ))
  let B : Formula := .ob φ θ
  let C : Formula := .ob ψ θ
  let D : Formula := .ob (.neg ψ) θ
  have hA : Deriv (.imp (.and A B) D) := .ap1 φ (.neg ψ) θ
  have hB : Deriv (.neg (.and C D)) := .ap3O ψ θ
  exact .mp (.mp (.taut (glueO A B C D)) hA) hB

/-- Lemma 1 (2): `U(¬φ → ψ) → ¬(F(φ/θ) ∧ F(ψ/θ))`. -/
theorem lemma1_2 (φ ψ θ : Formula) :
    Deriv (.imp (.univ (.imp (.neg φ) ψ)) (.neg (.and (.forb φ θ) (.forb ψ θ)))) := by
  let A : Formula := .univ (.imp (.neg φ) ψ)
  let B : Formula := .forb ψ θ
  let C : Formula := .forb φ θ
  let D : Formula := .forb (.neg φ) θ
  have hA : Deriv (.imp (.and A B) D) := .ap2 (.neg φ) ψ θ
  have hB : Deriv (.neg (.and C D)) := .ap3F φ θ
  exact .mp (.mp (.taut (glueF A B C D)) hA) hB

/-- Lemma 1 (3): `U(φ → ψ) → ¬(O(φ/θ) ∧ F(ψ/θ))`. -/
theorem lemma1_3 (φ ψ θ : Formula) :
    Deriv (.imp (.univ (.imp φ ψ)) (.neg (.and (.ob φ θ) (.forb ψ θ)))) := by
  let A : Formula := .univ (.imp φ ψ)
  let B : Formula := .ob φ θ
  let C : Formula := .forb ψ θ
  let D : Formula := .ob ψ θ
  have hA : Deriv (.imp (.and A B) D) := .ap1 φ ψ θ
  have hB : Deriv (.neg (.and D C)) := .ap4 ψ θ
  exact .mp (.mp (.taut (glueM A B C D)) hA) hB

/-! ## The canonical-model completeness (open) -/

/-
`canonicalModelSketch` — completeness of LPr⁺ (Thm. 2, converse half) follows
the paper's Appendix A and is left open.  The construction, in outline:

1.  **Lindenbaum.** Enumerate `Formula` (the language is countable: atoms are
    `Nat` and the connectives are finitary) and extend any consistent set to a
    maximally consistent set `w`.
2.  **Canonical model.** Worlds are the maximally consistent sets; the
    valuation is `V p = {w | p ∈ w}`; the neighbourhood functions are
    `(Y, Z) ∈ N_O(w)` iff `∃ O(φ/ψ) ∈ w` with `‖φ‖ ⊆ Y` and `‖ψ‖ = Z` (and
    dually, with `Y ⊆ ‖φ‖`, for `N_F`).  `U` is canonical for the universal
    (equivalence) relation.
3.  **Generated submodel.** Restrict to a single `U`-equivalence class so that
    `U` becomes genuinely global; the frame conditions (i)–(v) are inherited.
4.  **Truth lemma.** `M, w ⊨ φ iff φ ∈ w`, by induction on `φ`; the deontic
    cases use (AP1)/(AP2) for the upward/downward monotonicity built into
    `N_O`/`N_F` and (AP5) for congruence of equivalent conditions.

If `φ` is valid but not a theorem, `{¬φ}` is consistent, extends to a `w`, and
the truth lemma gives `M, w ⊭ φ`, a countermodel.  Mechanizing steps 1–4 in
core Lean (no Mathlib `Set`/Zorn) is the remaining work; it is deliberately not
started here so that no declaration carries a `sorry`.
-/

end Scripture.Vedic.LPr