/-!
# Layer 3 — bMDL: basic Mīmāṃsā deontic logic (deep embedding)

Ciabattoni, Freschi, Genco & Lellmann (TABLEAUX 2015; arXiv 1705.03211, Def. 1)
define **bMDL** as S4 extended with a dyadic obligation `O(φ/θ)` ("φ is
obligatory given θ") and three axiom schemata, each traced to a Mīmāṃsā
principle (§2.1 of the paper):

* (1) `(□(φ → ψ) ∧ O(φ/θ)) → O(ψ/θ)` — Tantrarahasya IV.4.3.3;
* (2) `□(ψ → ¬φ) → ¬(O(φ/θ) ∧ O(ψ/θ))` — the "half-hen" principle;
* (3) `(□((ψ → θ) ∧ (θ → ψ)) ∧ O(φ/ψ)) → O(φ/θ)` — Śabara on PMS 6.1.25.

Their semantics (Def. 5–6) is an **m-frame** `(W, R, η)`, `η : W → P(P(W) × P(W))`:

1. `R` is reflexive and transitive;
2. `(X, Y) ∈ η(w)` implies `X, Y ⊆ R[w]`;
3. `(X, Z) ∈ η(w)` and `X ⊆ Y ⊆ R[w]` imply `(Y, Z) ∈ η(w)`;
4. `(∅, X) ∉ η(w)`;
5. `(X, Y) ∈ η(w)` implies `(Xᶜ ∩ R[w], Y) ∉ η(w)`;

with `w ⊨ O(φ/ψ)` iff `(⟦φ⟧ ∩ R[w], ⟦ψ⟧ ∩ R[w]) ∈ η(w)`.

This module is a **deep embedding** over finite m-models (`W = Fin n`, sets as
`Fin n → Bool`):

* `soundness` — every theorem of the Hilbert system (`Deriv`: classical
  tautologies, K, T, 4, axioms (1)–(3), modus ponens, necessitation) is valid in
  every finite m-model; the paper's finite model property (Cor. 3) makes finite
  models the relevant class;
* `deriv_D` — the D-form `¬O(⊥/θ)` is *derived* from axiom (2) (Example 1 of the
  paper), and `D_valid` checks it semantically from condition 4;
* `isMFrame` — a Boolean checker for conditions 1–5 with `isMFrame_sound`;
* `tautB` — a sound decision procedure for propositional tautologies over modal
  atoms; `validIn` — a sound and complete finite-model validity checker;
* **śyena.** `syena_conflict` — once the desire is *necessary* (`□desire`), the
  general prohibition `O(¬harm/⊤)`, the injunction `O(śyena/desire)` and
  `□(śyena → harm)` are jointly refutable *in bMDL itself*;
  `syena_consistent` — without `□desire` the three are consistent (they hold in a
  concrete two-world m-model, so their negation is not a theorem), and
  `no_strengthening` — the general prohibition does not transfer to the desire
  condition; `not_S5` — `◇p → □◇p` is not a theorem (bMDL's □ is S4).  The encoding of the example is ours, in the spirit of the paper's
  Theorem 4; the paper's own formula set was not re-checked.

Mechanized in sibling modules: the sequent calculus GbMDL, its cut admissibility, completeness
and decidability (the paper's Thm 1, Thm 2, Thm 5, Cor. 3) are proved in `Scripture.Vedic.GbMDL`,
into which every bMDL theorem embeds (`hilbert_embedding`). The later logics LPr and LKu
(van Berkel et al., JLLI 2023) are formalized in `Scripture.Vedic.LPr` and `Scripture.Vedic.LKu`
with soundness; their completeness converse is recorded open.

Layer: **L3**.
-/

namespace Scripture.Vedic.BMDL

/-! ## Syntax -/

inductive Formula where
  | atom : Nat → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | box : Formula → Formula
  /-- `ob φ θ` is `O(φ/θ)`: φ is obligatory given θ. -/
  | ob : Formula → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

def neg (φ : Formula) : Formula := imp φ bot
def top : Formula := neg bot
def and (φ ψ : Formula) : Formula := neg (imp φ (neg ψ))
def iff (φ ψ : Formula) : Formula := and (imp φ ψ) (imp ψ φ)

/-- Atomic subformulas, used by the finite validity checker. -/
def atoms : Formula → List Nat
  | atom p => [p]
  | bot => []
  | imp a b => atoms a ++ atoms b
  | box a => atoms a
  | ob a b => atoms a ++ atoms b

end Formula

open Formula

/-! ## Finite m-models -/

/-- A finite frame: an accessibility relation and a neighbourhood function `η`
on pairs of subsets of `Fin n`. -/
structure Frame (n : Nat) where
  R : Fin n → Fin n → Bool
  eta : Fin n → (Fin n → Bool) → (Fin n → Bool) → Bool

variable {n : Nat}

/-- The m-frame conditions 1–5 of Def. 5. -/
structure MFrame (F : Frame n) : Prop where
  refl : ∀ w, F.R w w = true
  trans : ∀ u v w, F.R u v = true → F.R v w = true → F.R u w = true
  sub : ∀ w X Y, F.eta w X Y = true →
    (∀ v, X v = true → F.R w v = true) ∧ (∀ v, Y v = true → F.R w v = true)
  up : ∀ w X Y Z, F.eta w X Z = true → (∀ v, X v = true → Y v = true) →
    (∀ v, Y v = true → F.R w v = true) → F.eta w Y Z = true
  noEmpty : ∀ w X, F.eta w (fun _ => false) X = false
  noCompl : ∀ w X Y, F.eta w X Y = true → F.eta w (fun v => !X v && F.R w v) Y = false

/-- Truth at a world (Def. 6). -/
def Frame.eval (F : Frame n) (val : Nat → Fin n → Bool) : Formula → Fin n → Bool
  | .atom p, w => val p w
  | .bot, _ => false
  | .imp a b, w => !F.eval val a w || F.eval val b w
  | .box a, w => (List.finRange n).all fun v => !F.R w v || F.eval val a v
  | .ob a b, w =>
    F.eta w (fun v => F.eval val a v && F.R w v) (fun v => F.eval val b v && F.R w v)

/-- Validity over all finite m-models and valuations. -/
def Valid (φ : Formula) : Prop :=
  ∀ (n : Nat) (F : Frame n), MFrame F → ∀ val w, F.eval val φ w = true

section Eval

variable {F : Frame n} {val : Nat → Fin n → Bool} {w : Fin n} {a b : Formula}

theorem imp_intro (h : F.eval val a w = true → F.eval val b w = true) :
    F.eval val (.imp a b) w = true := by
  simp only [Frame.eval]
  cases ha : F.eval val a w
  · rfl
  · simp [h ha]

theorem imp_elim (h : F.eval val (.imp a b) w = true) (ha : F.eval val a w = true) :
    F.eval val b w = true := by
  simp only [Frame.eval, ha] at h
  simpa using h

theorem neg_iff : F.eval val (neg a) w = true ↔ F.eval val a w = false := by
  simp [neg, Frame.eval]

theorem and_iff : F.eval val (Formula.and a b) w = true ↔
    F.eval val a w = true ∧ F.eval val b w = true := by
  simp [Formula.and, neg, Frame.eval]

theorem top_true : F.eval val top w = true := rfl

theorem box_iff : F.eval val (.box a) w = true ↔ ∀ v, F.R w v = true → F.eval val a v = true := by
  simp only [Frame.eval, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h v hv
    have := h v
    simpa [hv] using this
  · intro h v
    cases hv : F.R w v
    · rfl
    · simp [h v hv]

theorem ob_eq : F.eval val (.ob a b) w =
    F.eta w (fun v => F.eval val a v && F.R w v) (fun v => F.eval val b v && F.R w v) := rfl

end Eval

/-! ## Propositional tautologies over modal atoms -/

/-- Classical evaluation treating atoms, `□`- and `O`-formulas as opaque. -/
def propEval (f : Formula → Bool) : Formula → Bool
  | .bot => false
  | .imp a b => !propEval f a || propEval f b
  | φ => f φ

/-- `φ` is a substitution instance of a classical tautology. -/
def Taut (φ : Formula) : Prop := ∀ f, propEval f φ = true

theorem eval_eq_propEval (F : Frame n) (val : Nat → Fin n → Bool) (w : Fin n) :
    ∀ φ, F.eval val φ w = propEval (fun χ => F.eval val χ w) φ
  | .atom _ => rfl
  | .bot => rfl
  | .imp a b => by
    simp only [Frame.eval, propEval, eval_eq_propEval F val w a, eval_eq_propEval F val w b]
  | .box _ => rfl
  | .ob _ _ => rfl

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
  | .box a, h => h _ (by simp [patoms])
  | .ob a b, h => h _ (by simp [patoms])

/-- All Boolean assignments to a list of formulas (duplicates are skipped). -/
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

/-! ## The Hilbert system and its soundness -/

/-- Theorems of bMDL: S4 (tautologies, K, T, 4, MP, Nec) plus axioms (1)–(3). -/
inductive Deriv : Formula → Prop
  | taut {φ} : Taut φ → Deriv φ
  | k (φ ψ) : Deriv (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  | t (φ) : Deriv (.imp (.box φ) φ)
  | four (φ) : Deriv (.imp (.box φ) (.box (.box φ)))
  | ax1 (φ ψ θ) : Deriv (.imp (Formula.and (.box (.imp φ ψ)) (.ob φ θ)) (.ob ψ θ))
  | ax2 (φ ψ θ) : Deriv (.imp (.box (.imp ψ (neg φ))) (neg (Formula.and (.ob φ θ) (.ob ψ θ))))
  | ax3 (φ ψ θ) : Deriv (.imp (Formula.and (.box (Formula.and (.imp ψ θ) (.imp θ ψ))) (.ob φ ψ))
      (.ob φ θ))
  | mp {φ ψ} : Deriv (.imp φ ψ) → Deriv φ → Deriv ψ
  | nec {φ} : Deriv φ → Deriv (.box φ)

section Soundness

variable {F : Frame n} (hF : MFrame F) (val : Nat → Fin n → Bool) (w : Fin n)
include hF

omit hF in
theorem k_valid (φ ψ : Formula) :
    F.eval val (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ))) w = true := by
  refine imp_intro fun h1 => imp_intro fun h2 => ?_
  rw [box_iff] at *
  exact fun v hv => imp_elim (h1 v hv) (h2 v hv)

theorem t_valid (φ : Formula) : F.eval val (.imp (.box φ) φ) w = true :=
  imp_intro fun h => (box_iff.mp h) w (hF.refl w)

theorem four_valid (φ : Formula) : F.eval val (.imp (.box φ) (.box (.box φ))) w = true := by
  refine imp_intro fun h => ?_
  rw [box_iff] at *
  exact fun v hv => box_iff.mpr fun u hu => h u (hF.trans w v u hv hu)

/-- Axiom (1) is valid: condition 3 (upward closure). -/
theorem ax1_valid (φ ψ θ : Formula) :
    F.eval val (.imp (Formula.and (.box (.imp φ ψ)) (.ob φ θ)) (.ob ψ θ)) w = true := by
  refine imp_intro fun h => ?_
  obtain ⟨hb, ho⟩ := and_iff.mp h
  rw [ob_eq] at *
  refine hF.up w _ _ _ ho (fun v hv => ?_) (fun v hv => ?_)
  · simp only [Bool.and_eq_true] at hv ⊢
    exact ⟨imp_elim (box_iff.mp hb v hv.2) hv.1, hv.2⟩
  · simp only [Bool.and_eq_true] at hv
    exact hv.2

/-- Axiom (2) is valid: conditions 3 and 5. -/
theorem ax2_valid (φ ψ θ : Formula) :
    F.eval val (.imp (.box (.imp ψ (neg φ))) (neg (Formula.and (.ob φ θ) (.ob ψ θ)))) w = true := by
  refine imp_intro fun hb => neg_iff.mpr ?_
  cases hc : F.eval val (Formula.and (.ob φ θ) (.ob ψ θ)) w
  · rfl
  · obtain ⟨h1, h2⟩ := and_iff.mp hc
    rw [ob_eq] at h1 h2
    have hup := hF.up w _ (fun v => !(F.eval val φ v && F.R w v) && F.R w v) _ h2
      (fun v hv => by
        simp only [Bool.and_eq_true] at hv
        have hn := neg_iff.mp (imp_elim (box_iff.mp hb v hv.2) hv.1)
        simp [hn, hv.2])
      (fun v hv => by simp only [Bool.and_eq_true] at hv; exact hv.2)
    rw [hF.noCompl w _ _ h1] at hup
    cases hup

omit hF in
/-- Axiom (3) is valid: equivalent conditions within `R[w]` have equal truth sets. -/
theorem ax3_valid (φ ψ θ : Formula) :
    F.eval val (.imp (Formula.and (.box (Formula.and (.imp ψ θ) (.imp θ ψ))) (.ob φ ψ))
      (.ob φ θ)) w = true := by
  refine imp_intro fun h => ?_
  obtain ⟨hb, ho⟩ := and_iff.mp h
  rw [ob_eq] at *
  have heq : (fun v => F.eval val ψ v && F.R w v) = (fun v => F.eval val θ v && F.R w v) := by
    funext v
    cases hv : F.R w v
    · simp
    · obtain ⟨h1, h2⟩ := and_iff.mp (box_iff.mp hb v hv)
      cases hψ : F.eval val ψ v
      · cases hθ : F.eval val θ v
        · rfl
        · rw [imp_elim h2 hθ] at hψ; cases hψ
      · simp [imp_elim h1 hψ]
  rw [← heq]
  exact ho

/-- The D-form `¬O(⊥/θ)` is valid: condition 4. -/
theorem D_valid (θ : Formula) : F.eval val (neg (.ob .bot θ)) w = true := by
  refine neg_iff.mpr ?_
  rw [ob_eq]
  have : (fun v => F.eval val Formula.bot v && F.R w v) = (fun _ => false) := by
    funext v; simp [Frame.eval]
  rw [this]
  exact hF.noEmpty w _

end Soundness

/-- **Soundness.** Every theorem of bMDL is valid in every finite m-model. -/
theorem soundness {φ : Formula} (h : Deriv φ) : Valid φ := by
  intro n F hF
  induction h with
  | taut ht => intro val w; rw [eval_eq_propEval]; exact ht _
  | k φ ψ => exact fun val w => k_valid val w φ ψ
  | t φ => exact fun val w => t_valid hF val w φ
  | four φ => exact fun val w => four_valid hF val w φ
  | ax1 φ ψ θ => exact fun val w => ax1_valid hF val w φ ψ θ
  | ax2 φ ψ θ => exact fun val w => ax2_valid hF val w φ ψ θ
  | ax3 φ ψ θ => exact fun val w => ax3_valid val w φ ψ θ
  | mp _ _ ih1 ih2 => exact fun val w => imp_elim (ih1 val w) (ih2 val w)
  | nec _ ih => exact fun val w => box_iff.mpr fun v _ => ih val v

/-- Example 1 of the paper: `¬O(⊥/θ)` is derivable from axiom (2). -/
theorem deriv_D (θ : Formula) : Deriv (neg (.ob .bot θ)) := by
  have h1 : Deriv (.box (.imp .bot (neg .bot))) := .nec (.taut fun _ => rfl)
  have h2 := Deriv.mp (Deriv.ax2 .bot .bot θ) h1
  have h3 : Deriv (.imp (neg (Formula.and (.ob .bot θ) (.ob .bot θ))) (neg (.ob .bot θ))) :=
    .taut fun f => by
      simp only [Formula.and, neg, propEval]
      cases f (.ob .bot θ) <;> rfl
  exact .mp h3 h2

/-! ## Checking the m-frame conditions on a finite frame -/

def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (boolLists k).flatMap fun l => [false :: l, true :: l]

theorem mem_boolLists : ∀ (l : List Bool), l ∈ boolLists l.length
  | [] => List.mem_singleton_self _
  | b :: l => by
    simp only [List.length_cons, boolLists, List.mem_flatMap]
    exact ⟨l, mem_boolLists l, by cases b <;> simp⟩

def ofList (l : List Bool) : Fin n → Bool := fun v => l.getD v.val false

/-- Every subset of `Fin n`. -/
def allSets (n : Nat) : List (Fin n → Bool) := (boolLists n).map ofList

theorem mem_allSets (X : Fin n → Bool) : X ∈ allSets n := by
  refine List.mem_map.mpr ⟨List.ofFn X, ?_, ?_⟩
  · have := mem_boolLists (List.ofFn X)
    rwa [List.length_ofFn] at this
  · funext v
    simp [ofList, List.getD_eq_getElem?_getD]

def subsetB (X Y : Fin n → Bool) : Bool := (List.finRange n).all fun v => !X v || Y v

theorem subsetB_iff {X Y : Fin n → Bool} : subsetB X Y = true ↔ ∀ v, X v = true → Y v = true := by
  simp only [subsetB, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h v hv; simpa [hv] using h v
  · intro h v; cases hv : X v
    · rfl
    · simp [h v hv]

/-- Boolean checker for conditions 1–5. -/
def isMFrame (F : Frame n) : Bool :=
  let W := List.finRange n
  let S := allSets n
  W.all (fun w => F.R w w) &&
  W.all (fun u => W.all fun v => W.all fun w => !(F.R u v && F.R v w) || F.R u w) &&
  W.all (fun w => S.all fun X => S.all fun Y =>
    !F.eta w X Y || (subsetB X (F.R w) && subsetB Y (F.R w))) &&
  W.all (fun w => S.all fun X => S.all fun Y => S.all fun Z =>
    !(F.eta w X Z && subsetB X Y && subsetB Y (F.R w)) || F.eta w Y Z) &&
  W.all (fun w => S.all fun X => !F.eta w (fun _ => false) X) &&
  W.all (fun w => S.all fun X => S.all fun Y =>
    !F.eta w X Y || !F.eta w (fun v => !X v && F.R w v) Y)

theorem isMFrame_sound {F : Frame n} (h : isMFrame F = true) : MFrame F := by
  simp only [isMFrame, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, fun u v w huv hvw => ?_, fun w X Y hη => ?_, fun w X Y Z hη hXY hY => ?_,
    fun w X => ?_, fun w X Y hη => ?_⟩
  · rcases h2 u v w with h | h
    · rw [huv, hvw] at h; cases h
    · exact h
  · rcases h3 w X (mem_allSets X) Y (mem_allSets Y) with h | h
    · rw [hη] at h; cases h
    · exact ⟨subsetB_iff.mp h.1, subsetB_iff.mp h.2⟩
  · rcases h4 w X (mem_allSets X) Y (mem_allSets Y) Z (mem_allSets Z) with h | h
    · rw [hη, subsetB_iff.mpr hXY, subsetB_iff.mpr hY] at h; cases h
    · exact h
  · exact h5 w X (mem_allSets X)
  · rcases h6 w X (mem_allSets X) Y (mem_allSets Y) with h | h
    · rw [hη] at h; cases h
    · exact h

/-! ## Finite-model validity checker -/

/-- All valuations of the atoms in `ps` (other atoms false). -/
def vals (ps : List Nat) : List (Nat → Fin n → Bool) :=
  ps.foldr (fun p acc => acc.flatMap fun v => (allSets n).map fun X q => if q = p then X else v q)
    [fun _ _ => false]

theorem vals_complete : ∀ (ps : List Nat) (val : Nat → Fin n → Bool),
    ∃ v ∈ vals (n := n) ps, ∀ p ∈ ps, v p = val p
  | [], _ => ⟨_, List.mem_singleton_self _, fun _ h => by cases h⟩
  | p :: ps, val => by
    obtain ⟨v, hv, hvv⟩ := vals_complete ps val
    refine ⟨fun q => if q = p then val p else v q, ?_, fun q hq => ?_⟩
    · simp only [vals, List.foldr_cons, List.mem_flatMap, List.mem_map]
      exact ⟨v, hv, val p, mem_allSets _, rfl⟩
    · by_cases hqp : q = p
      · subst hqp; simp
      · simp only [hqp, ite_false]
        exact hvv q ((List.mem_cons.mp hq).resolve_left hqp)

theorem eval_congr (F : Frame n) {v v' : Nat → Fin n → Bool} :
    ∀ φ, (∀ p ∈ φ.atoms, v p = v' p) → F.eval v φ = F.eval v' φ
  | .atom p, h => by funext w; simp [Frame.eval, h p (by simp [Formula.atoms])]
  | .bot, _ => rfl
  | .imp a b, h => by
    funext w
    simp only [Frame.eval]
    rw [eval_congr F a (fun p hp => h p (by simp [Formula.atoms, hp])),
      eval_congr F b (fun p hp => h p (by simp [Formula.atoms, hp]))]
  | .box a, h => by
    funext w
    simp only [Frame.eval]
    rw [eval_congr F a (fun p hp => h p (by simp [Formula.atoms, hp]))]
  | .ob a b, h => by
    funext w
    simp only [Frame.eval]
    rw [eval_congr F a (fun p hp => h p (by simp [Formula.atoms, hp])),
      eval_congr F b (fun p hp => h p (by simp [Formula.atoms, hp]))]

/-- `φ` holds at every world of `F` under every valuation. -/
def validIn (F : Frame n) (φ : Formula) : Bool :=
  (vals φ.atoms).all fun v => (List.finRange n).all fun w => F.eval v φ w

theorem validIn_iff (F : Frame n) (φ : Formula) :
    validIn F φ = true ↔ ∀ val w, F.eval val φ w = true := by
  simp only [validIn, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h val w
    obtain ⟨v, hv, hvv⟩ := vals_complete φ.atoms val
    rw [← eval_congr F φ hvv]
    exact h v hv w
  · exact fun h v _ w => h v w

/-! ## The śyena sacrifice -/

/-- Atoms: the desire to harm an enemy, performing the śyena, harming. -/
def desire : Formula := .atom 0
def syena : Formula := .atom 1
def harm : Formula := .atom 2

/-- *na hiṃsyāt sarvā bhūtāni* — one should not harm (unconditionally). -/
def prohibition : Formula := .ob (neg harm) top
/-- One who desires to harm an enemy should perform the śyena. -/
def injunction : Formula := .ob syena desire
/-- The rite is a means of harming. -/
def means : Formula := .box (.imp syena harm)

/-- **The conflict is a theorem of bMDL.** If the desire were necessary, the three
statements could not hold together: by (3) the injunction detaches to
`O(śyena/⊤)`, by (1) it yields `O(harm/⊤)`, and (2) forbids that next to the
prohibition. -/
theorem syena_conflict :
    Deriv (neg (Formula.and (Formula.and prohibition injunction) (Formula.and means (.box desire)))) := by
  -- □desire → □(desire ↔ ⊤)
  have hE : Deriv (.imp (.box desire)
      (.box (Formula.and (.imp desire top) (.imp top desire)))) :=
    .mp (.k _ _) (.nec (.taut (tautB_sound (by decide))))
  have hN : Deriv (.box (.imp harm (neg (neg harm)))) := .nec (.taut (tautB_sound (by decide)))
  have h2 := Deriv.mp (Deriv.ax2 (neg harm) harm top) hN
  have h3 := Deriv.ax3 syena desire top
  have h1 := Deriv.ax1 syena harm top
  -- propositional glue
  have glue : Deriv (.imp (.imp (.box desire) (.box (Formula.and (.imp desire top) (.imp top desire))))
      (.imp (.imp (Formula.and (.box (Formula.and (.imp desire top) (.imp top desire))) injunction)
          (.ob syena top))
        (.imp (.imp (Formula.and means (.ob syena top)) (.ob harm top))
          (.imp (neg (Formula.and prohibition (.ob harm top)))
            (neg (Formula.and (Formula.and prohibition injunction)
              (Formula.and means (.box desire)))))))) :=
    .taut (tautB_sound (by decide))
  exact .mp (.mp (.mp (.mp glue hE) h3) h1) h2

/-- Semantic form: no finite m-model has a world satisfying all four. -/
theorem syena_conflict_semantic {F : Frame n} (hF : MFrame F) (val : Nat → Fin n → Bool)
    (w : Fin n) :
    ¬ (F.eval val prohibition w = true ∧ F.eval val injunction w = true ∧
      F.eval val means w = true ∧ F.eval val (.box desire) w = true) := by
  intro ⟨hp, hi, hm, hd⟩
  have := soundness syena_conflict n F hF val w
  rw [neg_iff] at this
  rw [and_iff.mpr ⟨and_iff.mpr ⟨hp, hi⟩, and_iff.mpr ⟨hm, hd⟩⟩] at this
  cases this

/-! ### A two-world m-model: the commands are consistent -/

def s0 : Fin 2 → Bool := fun v => v.val == 0
def s1 : Fin 2 → Bool := fun v => v.val == 1
def s01 : Fin 2 → Bool := fun _ => true

def eqSet (X Y : Fin n → Bool) : Bool := (List.finRange n).all fun v => X v == Y v

/-- `η(w) = {({0},{0,1}), ({0,1},{0,1}), ({1},{1}), ({0,1},{1})}` at both worlds. -/
def etaPairs : List ((Fin 2 → Bool) × (Fin 2 → Bool)) := [(s0, s01), (s01, s01), (s1, s1), (s01, s1)]

/-- World 0: no desire, no rite, no harm.  World 1: desire, rite, harm. -/
def syenaFrame : Frame 2 where
  R := fun _ _ => true
  eta := fun _ X Y => etaPairs.any fun p => eqSet p.1 X && eqSet p.2 Y

/-- desire = śyena = harm = `{1}`. -/
def syenaVal : Nat → Fin 2 → Bool := fun p v => p ≤ 2 && v.val == 1

theorem syenaFrame_check : isMFrame syenaFrame = true := by decide

theorem syenaFrame_mframe : MFrame syenaFrame := isMFrame_sound syenaFrame_check

/-- Every world satisfies the prohibition, the injunction and the means clause,
and the desire is not necessary. -/
theorem syena_model :
    ∀ w : Fin 2, syenaFrame.eval syenaVal prohibition w = true ∧
      syenaFrame.eval syenaVal injunction w = true ∧
      syenaFrame.eval syenaVal means w = true ∧
      syenaFrame.eval syenaVal (neg (.box desire)) w = true := by decide

/-- **Consistency** (cf. Thm 4 of the paper): bMDL does not refute the three
commands, because they hold together in an m-model. -/
theorem syena_consistent :
    ¬ Deriv (neg (Formula.and (Formula.and prohibition injunction) means)) := by
  intro h
  have := soundness h 2 syenaFrame syenaFrame_mframe syenaVal 0
  have hm := syena_model 0
  rw [neg_iff, and_iff.mpr ⟨and_iff.mpr ⟨hm.1, hm.2.1⟩, hm.2.2.1⟩] at this
  cases this

/-- The general prohibition does not strengthen to the desire condition:
`O(¬harm/⊤) → O(¬harm/desire)` is not a theorem. -/
theorem no_strengthening : ¬ Deriv (.imp prohibition (.ob (neg harm) desire)) := by
  intro h
  have := soundness h 2 syenaFrame syenaFrame_mframe syenaVal 0
  revert this
  decide

/-- The finite checker agrees with soundness on the śyena frame: this instance of
axiom (2) holds under every valuation of its three atoms (4³ = 64 on two worlds). -/
theorem validIn_ax2 :
    validIn syenaFrame (.imp (.box (.imp harm (neg syena))) (neg (Formula.and (.ob syena desire)
      (.ob harm desire)))) = true := by decide +kernel

/-- …and it refutes what bMDL does not prove: the S5 axiom `◇p → □◇p` fails on a
non-symmetric reflexive–transitive frame.  (The śyena frame is total, so use a
two-world chain with the empty neighbourhood.) -/
def chainFrame : Frame 2 where
  R := fun u v => u.val ≤ v.val
  eta := fun _ _ _ => false

theorem chainFrame_mframe : MFrame chainFrame := isMFrame_sound (by decide)

def dia (φ : Formula) : Formula := neg (.box (neg φ))

theorem not_S5 : ¬ Deriv (.imp (dia desire) (.box (dia desire))) := by
  intro h
  have := (validIn_iff chainFrame _).mpr (soundness h 2 chainFrame chainFrame_mframe)
  revert this
  decide

end Scripture.Vedic.BMDL
