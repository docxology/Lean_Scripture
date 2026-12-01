/-!
# Layer 4 — Chrysippus's five indemonstrables

The Stoic logic of propositions (Diogenes Laertius 7.80–81; Sextus Empiricus,
*Adversus Mathematicos* 8.223–227) reduces every valid argument to five
*anapodeiktoi* (indemonstrable) forms, read schematically ("if the first, the
second"):

1. If the first, the second; the first; therefore the second.
2. If the first, the second; not the second; therefore not the first.
3. Not both the first and the second; the first; therefore not the second.
4. Either the first or the second; the first; therefore not the second.
5. Either the first or the second; not the first; therefore the second.

Stoic "either … or" (*diezeugmenon*) is **exclusive**, and the fourth form
depends on it.  This module formalizes the schemata over a propositional
language with two-valued semantics and proves:

* `ind1` … `ind5` — each indemonstrable is valid for **all** formulas
  substituted for "the first" and "the second" (schematic validity);
* `affirming_consequent_invalid` — the tempting "sixth" form (if the first, the
  second; the second; therefore the first) has a countermodel;
* `fourth_needs_exclusive` — with inclusive disjunction the fourth form fails;
* `first_thema` — Chrysippus's first *thema* (if two premises yield a conclusion,
  one premise with the contradictory of the conclusion yields the contradictory
  of the other premise) holds as a general metatheorem, and `ind2_from_ind1`
  derives the second indemonstrable from the first by it;
* `validB_iff` — validity is decided by checking the valuations of the atoms
  that occur, so the kernel decides concrete arguments.

Not modelled: the Stoic theory of *lekta*, time-indexed propositions, the
conditional's truth conditions under dispute (Philonian, Diodorean, connexive —
the semantics here is the Philonian material conditional), and the other three
*themata*.

Layer: **L4**.
-/

namespace Scripture.Stoic.Indemonstrables

/-- Propositional formulas: atoms, negation, conjunction, the (Philonian)
conditional, exclusive and inclusive disjunction. -/
inductive Fm
  | atom (i : Nat)
  | neg (a : Fm)
  | conj (a b : Fm)
  | cond (a b : Fm)
  | xor (a b : Fm)
  | or (a b : Fm)
  deriving DecidableEq, Repr

def eval (v : Nat → Bool) : Fm → Bool
  | .atom i => v i
  | .neg a => !eval v a
  | .conj a b => eval v a && eval v b
  | .cond a b => !eval v a || eval v b
  | .xor a b => eval v a != eval v b
  | .or a b => eval v a || eval v b

/-- An argument: premises and a conclusion. -/
structure Arg where
  premises : List Fm
  concl : Fm

/-- The argument holds under `v`: if every premise is true, so is the conclusion. -/
def Arg.holds (v : Nat → Bool) (A : Arg) : Bool :=
  !(A.premises.all (eval v)) || eval v A.concl

def Arg.Valid (A : Arg) : Prop := ∀ v, A.holds v = true

/-! ## The five indemonstrables, schematically -/

def first (p q : Fm) : Arg := ⟨[.cond p q, p], q⟩
def second (p q : Fm) : Arg := ⟨[.cond p q, .neg q], .neg p⟩
def third (p q : Fm) : Arg := ⟨[.neg (.conj p q), p], .neg q⟩
def fourth (p q : Fm) : Arg := ⟨[.xor p q, p], .neg q⟩
def fifth (p q : Fm) : Arg := ⟨[.xor p q, .neg p], q⟩

/-- The fallacy of affirming the consequent. -/
def affirmConsequent (p q : Fm) : Arg := ⟨[.cond p q, q], p⟩

/-- The fourth form with inclusive disjunction. -/
def fourthInclusive (p q : Fm) : Arg := ⟨[.or p q, p], .neg q⟩

theorem ind1 (p q : Fm) : (first p q).Valid := by
  intro v; simp only [first, Arg.holds, List.all, eval]
  cases eval v p <;> cases eval v q <;> rfl

theorem ind2 (p q : Fm) : (second p q).Valid := by
  intro v; simp only [second, Arg.holds, List.all, eval]
  cases eval v p <;> cases eval v q <;> rfl

theorem ind3 (p q : Fm) : (third p q).Valid := by
  intro v; simp only [third, Arg.holds, List.all, eval]
  cases eval v p <;> cases eval v q <;> rfl

theorem ind4 (p q : Fm) : (fourth p q).Valid := by
  intro v; simp only [fourth, Arg.holds, List.all, eval]
  cases eval v p <;> cases eval v q <;> rfl

theorem ind5 (p q : Fm) : (fifth p q).Valid := by
  intro v; simp only [fifth, Arg.holds, List.all, eval]
  cases eval v p <;> cases eval v q <;> rfl

def a0 : Fm := .atom 0
def a1 : Fm := .atom 1

/-- Affirming the consequent fails: the first false, the second true. -/
theorem affirming_consequent_invalid : ¬ (affirmConsequent a0 a1).Valid := by
  intro h
  have := h (fun i => i == 1)
  exact absurd this (by decide)

/-- With inclusive disjunction the fourth indemonstrable fails (both true). -/
theorem fourth_needs_exclusive : ¬ (fourthInclusive a0 a1).Valid := by
  intro h
  have := h (fun _ => true)
  exact absurd this (by decide)

/-! ## The first *thema* -/

/-- **First thema.** If premises `p₁, p₂` yield `c`, then `p₁` and the
contradictory of `c` yield the contradictory of `p₂`. -/
theorem first_thema (p₁ p₂ c : Fm) (h : (Arg.mk [p₁, p₂] c).Valid) :
    (Arg.mk [p₁, .neg c] (.neg p₂)).Valid := by
  intro v
  have hv := h v
  simp only [Arg.holds, List.all, eval] at hv ⊢
  cases h1 : eval v p₁ <;> cases h2 : eval v p₂ <;> cases h3 : eval v c <;>
    simp_all

/-- The second indemonstrable is the first transformed by the first thema
(with the premises taken in the order conditional, antecedent). -/
theorem ind2_from_ind1 (p q : Fm) : (Arg.mk [.cond p q, .neg q] (.neg p)).Valid :=
  first_thema (.cond p q) p q (ind1 p q)

/-! ## Deciding validity by the atoms that occur -/

def fmAtoms : Fm → List Nat
  | .atom i => [i]
  | .neg a => fmAtoms a
  | .conj a b | .cond a b | .xor a b | .or a b => fmAtoms a ++ fmAtoms b

theorem eval_congr {v w : Nat → Bool} :
    ∀ (φ : Fm), (∀ i ∈ fmAtoms φ, v i = w i) → eval v φ = eval w φ
  | .atom i, h => h i (by simp [fmAtoms])
  | .neg a, h => by simp only [eval]; rw [eval_congr a h]
  | .conj a b, h | .cond a b, h | .xor a b, h | .or a b, h => by
    simp only [fmAtoms, List.mem_append] at h
    simp only [eval]
    rw [eval_congr a (fun i hi => h i (Or.inl hi)), eval_congr b (fun i hi => h i (Or.inr hi))]

/-- All Boolean lists of length `n`. -/
def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

theorem mem_boolLists : ∀ (l : List Bool), l ∈ boolLists l.length
  | [] => by simp [boolLists]
  | b :: l => by
    simp only [boolLists, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_boolLists l, by cases b <;> simp⟩

def assign (l : List Bool) : Nat → Bool := fun i => l.getD i false

def Arg.atoms (A : Arg) : List Nat := (A.premises.flatMap fmAtoms) ++ fmAtoms A.concl

theorem all_congr' {α : Type} {f g : α → Bool} : ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.all_cons]
    rw [h x (by simp), all_congr' l (fun y hy => h y (by simp [hy]))]

/-- Validity checked over the `2^n` valuations of atoms `0 … n-1`. -/
def validB (n : Nat) (A : Arg) : Bool := (boolLists n).all fun l => A.holds (assign l)

theorem holds_congr {v w : Nat → Bool} (A : Arg) (h : ∀ i ∈ A.atoms, v i = w i) :
    A.holds v = A.holds w := by
  have hc : eval v A.concl = eval w A.concl :=
    eval_congr _ (fun i hi => h i (by simp only [Arg.atoms, List.mem_append]; exact Or.inr hi))
  have hp : A.premises.all (eval v) = A.premises.all (eval w) := by
    apply all_congr'
    intro φ hφ
    exact eval_congr φ (fun i hi => h i (by
      simp only [Arg.atoms, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨φ, hφ, hi⟩))
  simp only [Arg.holds, hc, hp]

/-- **Decision procedure.** If every atom of the argument is below `n`, checking
the `2^n` valuations decides validity. -/
theorem validB_iff (n : Nat) (A : Arg) (hn : ∀ i ∈ A.atoms, i < n) :
    validB n A = true ↔ A.Valid := by
  constructor
  · intro h v
    let l := (List.range n).map v
    have hl : l ∈ boolLists n := by
      have := mem_boolLists l
      simpa [l] using this
    have := (List.all_eq_true.mp h) l hl
    rw [holds_congr A (w := assign l)]
    · exact this
    · intro i hi
      have hin := hn i hi
      simp [assign, l, List.getD_eq_getElem?_getD, hin]
  · intro h
    exact List.all_eq_true.mpr fun l _ => h (assign l)

/-- The kernel confirms the concrete forms through the decision procedure. -/
example : validB 2 (first a0 a1) = true ∧ validB 2 (fifth a0 a1) = true ∧
    validB 2 (affirmConsequent a0 a1) = false ∧ validB 2 (fourthInclusive a0 a1) = false := by
  decide

end Scripture.Stoic.Indemonstrables
