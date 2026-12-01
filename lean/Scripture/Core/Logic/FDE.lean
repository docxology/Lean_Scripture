/-!
# Layer 4 — First-Degree Entailment (Belnap–Dunn) and Priest's fifth value

Truth values are pairs *(told true, told false)*:
`t = (1,0)`, `f = (0,1)`, `b = (1,1)` (both), `n = (0,0)` (neither).
Negation swaps the pair; conjunction and disjunction act componentwise.
Designated values are those told true: `t` and `b`.

Results:

* explosion fails, excluded middle fails, disjunctive syllogism fails,
  and modus tollens for the material conditional fails;
* double negation, addition and simplification hold;
* the non-glut values `{t, f, n}` form a sub-matrix (strong Kleene **K3**),
  as do the non-gap values `{t, f, b}` (**LP**);
* Priest's fifth value `e` (*ineffable*, infectious): `e` is undesignated
  like `n`, so the two agree at the level of designation; yet addition fails
  in FDEₑ, so the fifth value does **not** collapse onto an existing corner at
  the level of consequence.

Layer: **L4** (logic engine; no premises, no custom axioms).
-/

namespace Scripture.Core.Logic.FDE

/-- A Belnap–Dunn value. -/
structure V4 where
  tt : Bool
  ff : Bool
  deriving DecidableEq, Repr

def t : V4 := ⟨true, false⟩
def f : V4 := ⟨false, true⟩
def b : V4 := ⟨true, true⟩
def n : V4 := ⟨false, false⟩

def V4.neg (x : V4) : V4 := ⟨x.ff, x.tt⟩
def V4.conj (x y : V4) : V4 := ⟨x.tt && y.tt, x.ff || y.ff⟩
def V4.disj (x y : V4) : V4 := ⟨x.tt || y.tt, x.ff && y.ff⟩
def V4.designated (x : V4) : Bool := x.tt

/-- Every value is one of the four corners. -/
theorem V4.cases (x : V4) : x = t ∨ x = f ∨ x = b ∨ x = n := by
  obtain ⟨p, q⟩ := x
  cases p <;> cases q <;> simp [t, f, b, n]

/-- Formulas. -/
inductive Fm
  | atom (i : Nat)
  | neg (φ : Fm)
  | conj (φ ψ : Fm)
  | disj (φ ψ : Fm)
  deriving DecidableEq, Repr

/-- Material conditional `φ ⊃ ψ := ¬φ ∨ ψ`. -/
def Fm.imp (φ ψ : Fm) : Fm := .disj (.neg φ) ψ

def eval (v : Nat → V4) : Fm → V4
  | .atom i => v i
  | .neg φ => (eval v φ).neg
  | .conj φ ψ => (eval v φ).conj (eval v ψ)
  | .disj φ ψ => (eval v φ).disj (eval v ψ)

/-- Semantic consequence. -/
def Entails (Γ : List Fm) (φ : Fm) : Prop :=
  ∀ v : Nat → V4, (∀ γ ∈ Γ, (eval v γ).designated = true) → (eval v φ).designated = true

def p : Fm := .atom 0
def q : Fm := .atom 1

/-- Valuation from two atom values. -/
def val2 (x y : V4) : Nat → V4 := fun i => if i = 0 then x else y

theorem explosion_fails : ¬ Entails [.conj p (.neg p)] q := by
  intro h
  have := h (val2 b f) (by intro γ hγ; simp at hγ; subst hγ; decide)
  exact absurd this (by decide)

theorem excluded_middle_fails : ¬ Entails [] (.disj p (.neg p)) := by
  intro h
  exact absurd (h (val2 n n) (by simp)) (by decide)

theorem disjunctive_syllogism_fails : ¬ Entails [.disj p q, .neg p] q := by
  intro h
  have := h (val2 b f) (by intro γ hγ; simp at hγ; rcases hγ with rfl | rfl <;> decide)
  exact absurd this (by decide)

/-- Modus tollens for `⊃` fails at the object level (`p = t`, `q = b`). -/
theorem modus_tollens_fails : ¬ Entails [Fm.imp p q, .neg q] (.neg p) := by
  intro h
  have := h (val2 t b) (by intro γ hγ; simp at hγ; rcases hγ with rfl | rfl <;> decide)
  exact absurd this (by decide)

theorem double_negation (φ : Fm) : Entails [.neg (.neg φ)] φ := by
  intro v hv
  have := hv _ (List.mem_singleton_self _)
  simpa [eval, V4.neg, V4.designated] using this

theorem addition (φ ψ : Fm) : Entails [φ] (.disj φ ψ) := by
  intro v hv
  have := hv _ (List.mem_singleton_self _)
  simp_all [eval, V4.disj, V4.designated]

theorem simplification (φ ψ : Fm) : Entails [.conj φ ψ] φ := by
  intro v hv
  have := hv _ (List.mem_singleton_self _)
  simp only [eval, V4.conj, V4.designated, Bool.and_eq_true] at this
  exact this.1

/-! ## K3 and LP as sub-matrices -/

def V4.nonGlut (x : V4) : Bool := !(x.tt && x.ff)
def V4.nonGap (x : V4) : Bool := x.tt || x.ff

/-- Strong Kleene K3 = the non-glut part of FDE: closed under all connectives. -/
theorem k3_submatrix (x y : V4) (hx : x.nonGlut = true) (hy : y.nonGlut = true) :
    x.neg.nonGlut = true ∧ (x.conj y).nonGlut = true ∧ (x.disj y).nonGlut = true := by
  obtain ⟨a, b'⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b' <;> cases c <;> cases d <;> simp_all [V4.nonGlut, V4.neg, V4.conj, V4.disj]

/-- LP = the non-gap part of FDE: closed under all connectives. -/
theorem lp_submatrix (x y : V4) (hx : x.nonGap = true) (hy : y.nonGap = true) :
    x.neg.nonGap = true ∧ (x.conj y).nonGap = true ∧ (x.disj y).nonGap = true := by
  obtain ⟨a, b'⟩ := x; obtain ⟨c, d⟩ := y
  cases a <;> cases b' <;> cases c <;> cases d <;> simp_all [V4.nonGap, V4.neg, V4.conj, V4.disj]

/-! ## The fifth value (Priest 2010): infectious ineffability -/

/-- FDEₑ values: a corner, or `none` = `e`. -/
abbrev V5 := Option V4

def e : V5 := none

def V5.neg : V5 → V5 | some x => some x.neg | none => none
def V5.conj : V5 → V5 → V5 | some x, some y => some (x.conj y) | _, _ => none
def V5.disj : V5 → V5 → V5 | some x, some y => some (x.disj y) | _, _ => none
def V5.designated : V5 → Bool | some x => x.designated | none => false

def eval5 (v : Nat → V5) : Fm → V5
  | .atom i => v i
  | .neg φ => V5.neg (eval5 v φ)
  | .conj φ ψ => V5.conj (eval5 v φ) (eval5 v ψ)
  | .disj φ ψ => V5.disj (eval5 v φ) (eval5 v ψ)

def Entails5 (Γ : List Fm) (φ : Fm) : Prop :=
  ∀ v : Nat → V5, (∀ γ ∈ Γ, V5.designated (eval5 v γ) = true) → V5.designated (eval5 v φ) = true

/-- **Designation-level collapse.** `e`, like `n`, is undesignated (and so is its negation). -/
theorem e_like_n_at_designation :
    V5.designated e = V5.designated (some n) ∧
    V5.designated (V5.neg e) = V5.designated (V5.neg (some n)) := by
  decide

/-- FDEₑ is conservative over FDE on `e`-free valuations. -/
theorem eval5_embeds (v : Nat → V4) (φ : Fm) : eval5 (fun i => some (v i)) φ = some (eval v φ) := by
  induction φ with
  | atom i => rfl
  | neg φ ih => simp [eval5, eval, ih, V5.neg]
  | conj φ ψ ih₁ ih₂ => simp [eval5, eval, ih₁, ih₂, V5.conj]
  | disj φ ψ ih₁ ih₂ => simp [eval5, eval, ih₁, ih₂, V5.disj]

/-- **Consequence-level non-collapse.** Addition fails in FDEₑ (`p = t`, `q = e`)… -/
theorem addition_fails5 : ¬ Entails5 [p] (.disj p q) := by
  intro h
  have := h (fun i => if i = 0 then some t else e) (by intro γ hγ; simp at hγ; subst hγ; decide)
  exact absurd this (by decide)

/-- …while it holds in FDE: the fifth value changes the logic, so it is not
merely an existing corner. -/
theorem fifth_value_changes_logic : Entails [p] (.disj p q) ∧ ¬ Entails5 [p] (.disj p q) :=
  ⟨addition p q, addition_fails5⟩

end Scripture.Core.Logic.FDE
