import Scripture.Vedic.LKuCompleteness

set_option autoImplicit false

/-!
# Layer 3 — completeness of LPr⁺ (Thm. 2, converse half)

`Scripture.Vedic.LPr` formalizes Prābhākara's deontic logic **LPr⁺**: syntax
`L_P`, the neighbourhood frames `℘ = (W, N_O, N_F)` with conditions (i)–(v),
the Hilbert system (AP1)–(AP6), and the soundness half of Thm. 2 of van
Berkel, Ciabattoni, Freschi, Gulisano & Olszewski, *Deontic Paradoxes in
Mīmāṃsā Logics: There and Back Again*, JLLI 32 (2023).  The completeness half
(validity ⇒ theorem) is left open there.

`Scripture.Vedic.LKuCompleteness` proves completeness of **LKu⁺**, the
extension of LPr⁺ by the elective operator `E(·/·)` and axioms (AK7)–(AK8).
This module closes LPr⁺ completeness by transporting through that theorem,
rather than repeating Lindenbaum's lemma and the canonical-model construction.
The transport has four steps.

1. **Embedding the P-fragment.**  `embed : LPr⁺.Formula → LKu⁺.Formula` is the
   evident inclusion: no `en` constructor is ever produced.  The frame-level
   companion is `forget`, dropping the elective neighbourhood `N_E`, with
   `forget_frame` showing that every LKu⁺-frame forgets to an LPr⁺-frame.
   `sat_embed` proves that satisfaction of `embed φ` in an LKu⁺-frame is
   literally LPr⁺-satisfaction of `φ` in the forgotten frame, so
   `valid_embed : Valid φ → LKu.Valid (embed φ)`.  The directions matter:
   validity transports *from* LPr⁺ *to* LKu⁺ (a larger frame class), while
   derivations transport *from* LKu⁺ *back to* LPr⁺; the naive reverse
   implication on validity is neither needed nor available.
2. **LKu⁺ completeness.**  `LKuCompleteness.completeness` yields
   `LKu.Deriv (embed φ)`.
3. **Erasing the elective operator.**  `erase : LKu⁺.Formula → LPr⁺.Formula`
   sends `E(ψ/θ)` to `◊ψ`; `erase_embed` shows `erase ∘ embed = id`.
   `deriv_erase : LKu.Deriv ψ → LPr.Deriv (erase ψ)` is the proof-translation.
   Its `taut` case uses the substitution lemma `propEval_erase`
   (`taut_erase`): replacing each `en`-headed atom by `◊` preserves
   tautologousness.  Every axiom of LKu⁺ that exists in LPr⁺ maps to the same
   axiom.  Of the three `E`-involving schemata, (AP5E) becomes an instance of
   `(A ∧ B) → B` and (AK8) becomes `◊φ → ◊φ`, while (AK7)
   `(U(φ → ψ) ∧ E(φ/θ)) → E(ψ/θ)` becomes
   `(U(φ → ψ) ∧ ◊φ) → ◊ψ`, derived in `deriv_k_dia` from (K), necessitation
   and propositional tautologies.
4. **Completeness.**  `completeness : Valid φ → Deriv φ` composes
   `valid_embed`, LKu⁺ completeness and `deriv_erase`, rewriting along
   `erase_embed`.

No statement is assumed and no declaration carries a `sorry`; the only
classical ingredients are those already used by the imported modules.

Layer: **L3**.
-/

namespace Scripture.Vedic.LPrCompleteness

open Scripture.Vedic.LPr

/-! ## The embedding of the P-fragment -/

/-- The evident embedding of LPr⁺ formulas into LKu⁺ formulas; the elective
constructor `en` never occurs in the image. -/
def embed : Formula → LKu.Formula
  | .atom n => .atom n
  | .bot => .bot
  | .imp a b => .imp (embed a) (embed b)
  | .univ a => .univ (embed a)
  | .ob a b => .ob (embed a) (embed b)
  | .forb a b => .forb (embed a) (embed b)

/-- Forget the elective neighbourhood, turning an LKu⁺-frame into an
LPr⁺-frame. -/
def forget (F : LKu.Frame) : Frame where
  W := F.W
  no := F.no
  nf := F.nf

/-- Every LKu⁺-frame satisfies the LPr⁺ frame conditions once `N_E` is
forgotten. -/
theorem forget_frame {F : LKu.Frame} (hF : LKu.LKuFrame F) : LPrFrame (forget F) where
  upO := hF.upO
  downF := hF.downF
  complO := hF.complO
  complF := hF.complF
  disj := hF.disj
  inter := hF.inter

/-- Satisfaction of an embedded P-formula in an LKu⁺-model is exactly
LPr⁺-satisfaction in the frame with `N_E` forgotten. -/
theorem sat_embed (φ : Formula) :
    ∀ (F : LKu.Frame) (V : LKu.Val F) (w : F.W),
      LKu.Sat F V (embed φ) w ↔ Sat (forget F) V φ w := by
  induction φ with
  | atom n =>
    intro F V w
    exact Iff.rfl
  | bot =>
    intro F V w
    exact Iff.rfl
  | imp a b iha ihb =>
    intro F V w
    constructor
    · intro h ha
      exact (ihb F V w).mp (h ((iha F V w).mpr ha))
    · intro h ha
      exact (ihb F V w).mpr (h ((iha F V w).mp ha))
  | univ a iha =>
    intro F V w
    constructor
    · intro h v
      exact (iha F V v).mp (h v)
    · intro h v
      exact (iha F V v).mpr (h v)
  | ob a b iha ihb =>
    intro F V w
    have ha' : (fun v => LKu.Sat F V (embed a) v) = (fun v => Sat (forget F) V a v) :=
      funext fun v => propext (iha F V v)
    have hb' : (fun v => LKu.Sat F V (embed b) v) = (fun v => Sat (forget F) V b v) :=
      funext fun v => propext (ihb F V v)
    show F.no w (fun v => LKu.Sat F V (embed a) v) (fun v => LKu.Sat F V (embed b) v)
      ↔ F.no w (fun v => Sat (forget F) V a v) (fun v => Sat (forget F) V b v)
    rw [ha', hb']
    exact Iff.rfl
  | forb a b iha ihb =>
    intro F V w
    have ha' : (fun v => LKu.Sat F V (embed a) v) = (fun v => Sat (forget F) V a v) :=
      funext fun v => propext (iha F V v)
    have hb' : (fun v => LKu.Sat F V (embed b) v) = (fun v => Sat (forget F) V b v) :=
      funext fun v => propext (ihb F V v)
    show F.nf w (fun v => LKu.Sat F V (embed a) v) (fun v => LKu.Sat F V (embed b) v)
      ↔ F.nf w (fun v => Sat (forget F) V a v) (fun v => Sat (forget F) V b v)
    rw [ha', hb']
    exact Iff.rfl

/-- Validity over all LPr⁺-frames implies validity of the embedded formula
over all LKu⁺-frames. -/
theorem valid_embed {φ : Formula} (h : Valid φ) : LKu.Valid (embed φ) := by
  intro F hF V w
  exact (sat_embed φ F V w).mpr (h (forget F) (forget_frame hF) V w)

/-! ## Erasing the elective operator -/

/-- Erasure of `E`: `E(ψ/θ)` is read as `◊ψ`. -/
def erase : LKu.Formula → Formula
  | .atom n => .atom n
  | .bot => .bot
  | .imp a b => .imp (erase a) (erase b)
  | .univ a => .univ (erase a)
  | .ob a b => .ob (erase a) (erase b)
  | .forb a b => .forb (erase a) (erase b)
  | .en a _ => .dia (erase a)

/-- Erasure is a retraction of the embedding. -/
theorem erase_embed (φ : Formula) : erase (embed φ) = φ := by
  induction φ with
  | atom n => rfl
  | bot => rfl
  | imp a b iha ihb =>
    simp only [embed, erase, iha, ihb]
  | univ a iha =>
    simp only [embed, erase, iha]
  | ob a b iha ihb =>
    simp only [embed, erase, iha, ihb]
  | forb a b iha ihb =>
    simp only [embed, erase, iha, ihb]

/-! ## Tautologies survive erasure -/

/-- Erasure commutes with the propositional evaluation up to the substitution
`en ↦ ◊`. -/
theorem propEval_erase (g : Formula → Bool) :
    ∀ ψ : LKu.Formula,
      LKu.propEval (fun χ => propEval g (erase χ)) ψ = propEval g (erase ψ) := by
  intro ψ
  induction ψ with
  | atom n => rfl
  | bot => rfl
  | imp a b iha ihb =>
    simp only [LKu.propEval, iha, ihb, erase, propEval]
  | univ a iha => rfl
  | ob a b iha ihb => rfl
  | forb a b iha ihb => rfl
  | en a b iha ihb => rfl

/-- The image of an LKu⁺-tautology under erasure is an LPr⁺-tautology. -/
theorem taut_erase {ψ : LKu.Formula} (h : LKu.Taut ψ) : Taut (erase ψ) := by
  intro g
  rw [← propEval_erase g ψ]
  exact h _

/-! ## Propositional glue used by the proof translation -/

/-- `(A → B) → ((B → C) → (A → C))`. -/
theorem taut_chain (A B C : Formula) :
    Taut (.imp (.imp A B) (.imp (.imp B C) (.imp A C))) := by
  intro f
  by_cases hA : propEval f A = true <;> by_cases hB : propEval f B = true <;>
    by_cases hC : propEval f C = true <;>
    simp [propEval, hA, hB, hC]

/-- `(A ∧ B) → B`. -/
theorem taut_and_right (A B : Formula) :
    Taut (.imp (.and A B) B) := by
  intro f
  by_cases hA : propEval f A = true <;> by_cases hB : propEval f B = true <;>
    simp [propEval, Formula.and, Formula.neg, hA, hB]

/-- `A → A`. -/
theorem taut_imp_self (A : Formula) : Taut (.imp A A) := by
  intro f
  by_cases hA : propEval f A = true <;> simp [propEval, hA]

/-- `(A → (B → C)) → ((A ∧ ¬C) → ¬B)`. -/
theorem taut_ak7_glue (A B C : Formula) :
    Taut (.imp (.imp A (.imp B C)) (.imp (.and A (.neg C)) (.neg B))) := by
  intro f
  by_cases hA : propEval f A = true <;> by_cases hB : propEval f B = true <;>
    by_cases hC : propEval f C = true <;>
    simp [propEval, Formula.and, Formula.neg, hA, hB, hC]

/-! ## The erasure of (AK7) is derivable in LPr⁺ -/

/-- `(U(φ → ψ) ∧ ◊φ) → ◊ψ`, the erasure of (AK7).  From necessitated
contraposition `U(φ → ψ) → U(¬ψ → ¬φ)`, (K) moves `U¬ψ` to `U¬φ`, and the
propositional shape `(A → (B → C)) → ((A ∧ ¬C) → ¬B)` finishes. -/
theorem deriv_k_dia (φ ψ : Formula) :
    Deriv (.imp (.and (.univ (.imp φ ψ)) (.dia φ)) (.dia ψ)) := by
  let A : Formula := .univ (.imp φ ψ)
  let D : Formula := .univ (.imp (.neg ψ) (.neg φ))
  let B : Formula := .univ (.neg ψ)
  let C : Formula := .univ (.neg φ)
  have hT : Taut (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ))) := by
    intro f
    by_cases h1 : propEval f φ = true <;> by_cases h2 : propEval f ψ = true <;>
      simp [propEval, Formula.neg, h1, h2]
  have h1 : Deriv (.univ (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ)))) :=
    .nec (.taut hT)
  have h2 : Deriv (.imp (.univ (.imp (.imp φ ψ) (.imp (.neg ψ) (.neg φ)))) (.imp A D)) :=
    .kU (.imp φ ψ) (.imp (.neg ψ) (.neg φ))
  have h3 : Deriv (.imp A D) := .mp h2 h1
  have h4 : Deriv (.imp D (.imp B C)) := .kU (.neg ψ) (.neg φ)
  have h5 : Deriv (.imp (.imp A D) (.imp (.imp D (.imp B C)) (.imp A (.imp B C)))) :=
    .taut (taut_chain A D (.imp B C))
  have h6 : Deriv (.imp A (.imp B C)) := .mp (.mp h5 h3) h4
  have h7 : Deriv (.imp (.imp A (.imp B C)) (.imp (.and A (.neg C)) (.neg B))) :=
    .taut (taut_ak7_glue A B C)
  exact .mp h7 h6

/-! ## Proof translation -/

/-- Erasure translates LKu⁺ theorems to LPr⁺ theorems. -/
theorem deriv_erase {ψ : LKu.Formula} (h : LKu.Deriv ψ) : Deriv (erase ψ) := by
  induction h with
  | taut ht => exact .taut (taut_erase ht)
  | kU φ ψ => exact .kU (erase φ) (erase ψ)
  | tU φ => exact .tU (erase φ)
  | fU φ => exact .fU (erase φ)
  | fvU φ => exact .fvU (erase φ)
  | ap1 φ ψ θ => exact .ap1 (erase φ) (erase ψ) (erase θ)
  | ap2 φ ψ θ => exact .ap2 (erase φ) (erase ψ) (erase θ)
  | ap3O φ θ => exact .ap3O (erase φ) (erase θ)
  | ap3F φ θ => exact .ap3F (erase φ) (erase θ)
  | ap4 φ θ => exact .ap4 (erase φ) (erase θ)
  | ap5O φ ψ θ => exact .ap5O (erase φ) (erase ψ) (erase θ)
  | ap5F φ ψ θ => exact .ap5F (erase φ) (erase ψ) (erase θ)
  | ap5E φ ψ θ =>
    exact .taut (taut_and_right
      (.univ (.and (.imp (erase ψ) (erase θ)) (.imp (erase θ) (erase ψ))))
      (.dia (erase φ)))
  | ap6 φ θ => exact .ap6 (erase φ) (erase θ)
  | ak7 φ ψ θ => exact deriv_k_dia (erase φ) (erase ψ)
  | ak8 φ ψ => exact .taut (taut_imp_self (.dia (erase φ)))
  | mp _ _ ih1 ih2 => exact .mp ih1 ih2
  | nec _ ih => exact .nec ih

/-! ## Completeness -/

/-- **Completeness of LPr⁺** (Thm. 2, converse half): every formula valid on
all LPr⁺-frames is a theorem. -/
theorem completeness {φ : Formula} (h : Valid φ) : Deriv φ := by
  have hK : LKu.Deriv (embed φ) :=
    Scripture.Vedic.LKuCompleteness.completeness (valid_embed h)
  have hE : Deriv (erase (embed φ)) := deriv_erase hK
  rwa [erase_embed φ] at hE

end Scripture.Vedic.LPrCompleteness
