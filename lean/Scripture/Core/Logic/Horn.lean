/-!
# Layer 3 — Horn theories, closure operators, and the finite-automaton collapse

A *closed* legal chapter whose rules are propositional Horn clauses
(`body₁ ∧ … ∧ bodyₖ → head`) over finitely many atomic facts has a verdict
function that is (i) computable by bounded forward chaining, (ii) a closure
operator (extensive, monotone, idempotent), and (iii) **independent of the order
in which facts are established**.  Consequently the chapter is a deterministic
finite automaton whose states are closed fact-sets (at most `2ⁿ` of them) and
whose input letters are the established facts.

This is the formal content behind the "finite-state collapse" of closed fiqh
chapters (Abdelwahab 2026, building on *al-sabr wa al-taqsīm* Horn
formalizations); the module proves it for every finite Horn theory.

Layer: **L3**.
-/

namespace Scripture.Core.Logic.Horn

/-- A Horn clause over atoms `Fin n`. -/
structure Clause (n : Nat) where
  body : List (Fin n)
  head : Fin n
  deriving DecidableEq, Repr

/-- A fact set. -/
abbrev Facts (n : Nat) := Fin n → Bool

variable {n : Nat}

/-- Pointwise inclusion of fact sets. -/
def Le (s t : Facts n) : Prop := ∀ a, s a = true → t a = true

/-- One round of forward chaining. -/
def step (rules : List (Clause n)) (s : Facts n) : Facts n := fun a =>
  s a || rules.any fun r => r.head == a && r.body.all s

/-- Iterate forward chaining `k` times. -/
def iter (rules : List (Clause n)) : Nat → Facts n → Facts n
  | 0, s => s
  | k + 1, s => iter rules k (step rules s)

/-- The closure: `n` rounds always suffice (see `close_closed`). -/
def close (rules : List (Clause n)) (s : Facts n) : Facts n := iter rules n s

/-- Number of established facts. -/
def count (s : Facts n) : Nat := (List.finRange n).countP fun a => s a

theorem step_extensive (rules : List (Clause n)) (s : Facts n) : Le s (step rules s) := by
  intro a h; simp [step, h]

theorem step_mono (rules : List (Clause n)) {s t : Facts n} (h : Le s t) :
    Le (step rules s) (step rules t) := by
  intro a ha
  simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.all_eq_true] at ha ⊢
  rcases ha with ha | ⟨r, hr, hh, hb⟩
  · exact Or.inl (h a ha)
  · exact Or.inr ⟨r, hr, hh, fun x hx => h x (hb x hx)⟩

theorem iter_extensive (rules : List (Clause n)) : ∀ k (s : Facts n), Le s (iter rules k s)
  | 0, _ => fun _ h => h
  | k + 1, s => fun a h => iter_extensive rules k _ a (step_extensive rules s a h)

theorem iter_mono (rules : List (Clause n)) : ∀ k {s t : Facts n}, Le s t →
    Le (iter rules k s) (iter rules k t)
  | 0, _, _, h => h
  | k + 1, _, _, h => iter_mono rules k (step_mono rules h)

/-- Counting is monotone, and strict when some fact is newly added. -/
theorem countP_le_of_le {l : List (Fin n)} {s t : Facts n} (h : Le s t) :
    l.countP (fun a => s a) ≤ l.countP (fun a => t a) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases hs : s x
    · cases t x <;> simp <;> omega
    · have ht := h x hs
      simp [ht]; omega

theorem countP_lt_of_le_of_new {l : List (Fin n)} {s t : Facts n} (h : Le s t)
    {a : Fin n} (hal : a ∈ l) (hs : s a = false) (ht : t a = true) :
    l.countP (fun a => s a) < l.countP (fun a => t a) := by
  induction l with
  | nil => cases hal
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hle := countP_le_of_le (l := xs) h
    rcases List.mem_cons.mp hal with rfl | hmem
    · simp [hs, ht]; omega
    · have hlt := ih hmem
      cases hsx : s x
      · cases t x <;> simp <;> omega
      · have htx := h x hsx
        simp [htx]; omega

theorem count_le (s : Facts n) : count s ≤ n := by
  unfold count
  calc (List.finRange n).countP (fun a => s a) ≤ (List.finRange n).length := List.countP_le_length
    _ = n := List.length_finRange

/-- A fact set is *closed* when forward chaining adds nothing. -/
def Closed (rules : List (Clause n)) (s : Facts n) : Prop := ∀ a, step rules s a = s a

/-- Either `s` is closed or one round strictly increases the count. -/
theorem closed_or_grows (rules : List (Clause n)) (s : Facts n) :
    Closed rules s ∨ count s < count (step rules s) := by
  by_cases h : ∀ a, step rules s a = s a
  · exact Or.inl h
  · refine Or.inr ?_
    simp only [Classical.not_forall] at h
    obtain ⟨a, ha⟩ := h
    have hext := step_extensive rules s a
    have hs : s a = false := by
      cases hsa : s a
      · rfl
      · exact absurd (by rw [hext hsa, hsa]) ha
    have ht : step rules s a = true := by
      cases hst : step rules s a
      · exact absurd (by rw [hst, hs]) ha
      · rfl
    exact countP_lt_of_le_of_new (step_extensive rules s) (List.mem_finRange a) hs ht

theorem closed_step_eq {rules : List (Clause n)} {s : Facts n} (h : Closed rules s) :
    step rules s = s := funext h

theorem iter_closed {rules : List (Clause n)} {s : Facts n} (h : Closed rules s) :
    ∀ k, iter rules k s = s
  | 0 => rfl
  | k + 1 => by simp only [iter, closed_step_eq h]; exact iter_closed h k

/-- After `k` rounds either a fixpoint has been reached or `k` facts have been added. -/
theorem iter_closed_or_count (rules : List (Clause n)) :
    ∀ k (s : Facts n), Closed rules (iter rules k s) ∨ count s + k ≤ count (iter rules k s)
  | 0, s => Or.inr (by simp [iter])
  | k + 1, s => by
    rcases closed_or_grows rules s with hc | hg
    · left
      simp only [iter, closed_step_eq hc, iter_closed hc]
      exact hc
    · rcases iter_closed_or_count rules k (step rules s) with h | h
      · exact Or.inl h
      · right; simp only [iter]; omega

/-- **Fixpoint within `n` rounds.** -/
theorem close_closed (rules : List (Clause n)) (s : Facts n) : Closed rules (close rules s) := by
  rcases iter_closed_or_count rules n s with h | h
  · exact h
  · -- every atom is already established, so nothing can be added
    have hle := count_le (iter rules n s)
    have hfull : count (iter rules n s) = (List.finRange n).length := by
      rw [List.length_finRange]; omega
    have hall := List.countP_eq_length.mp hfull
    intro a
    have ha : close rules s a = true := by simpa [close] using hall a (List.mem_finRange a)
    rw [ha, step_extensive rules _ a ha]

/-- **Leastness.** The closure lies below every closed superset. -/
theorem close_least (rules : List (Clause n)) {s t : Facts n} (hst : Le s t)
    (ht : Closed rules t) : Le (close rules s) t := by
  have := iter_mono rules n hst
  rw [iter_closed ht] at this
  exact this

theorem close_extensive (rules : List (Clause n)) (s : Facts n) : Le s (close rules s) :=
  iter_extensive rules n s

/-- Antisymmetry of `Le` gives equality of fact sets. -/
theorem le_antisymm {s t : Facts n} (h₁ : Le s t) (h₂ : Le t s) : s = t := by
  funext a
  cases hs : s a <;> cases ht : t a <;> simp_all [Le] <;>
    first | exact absurd (h₁ a hs) (by simp [ht]) | exact absurd (h₂ a ht) (by simp [hs])

/-- Add a fact. -/
def add (s : Facts n) (a : Fin n) : Facts n := fun x => s x || x == a

/-- **Order independence.** Establishing `a` then `b` (closing in between) yields
the same closed state as establishing `b` then `a`. -/
theorem close_add_comm (rules : List (Clause n)) (s : Facts n) (a b : Fin n) :
    close rules (add (close rules (add s a)) b) = close rules (add (close rules (add s b)) a) := by
  -- both equal the closure of s ∪ {a, b}
  have key : ∀ x y : Fin n,
      close rules (add (close rules (add s x)) y) = close rules (add (add s x) y) := by
    intro x y
    apply le_antisymm
    · apply close_least rules _ (close_closed _ _)
      intro z hz
      simp only [add, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with hz | rfl
      · have h1 : Le (add s x) (add (add s x) y) := by
          intro w hw; simp only [add, Bool.or_eq_true] at hw ⊢; exact Or.inl hw
        exact close_least rules (fun w hw => close_extensive rules _ w (h1 w hw))
          (close_closed _ _) z hz
      · exact close_extensive rules _ _ (by simp [add])
    · apply close_least rules _ (close_closed _ _)
      intro z hz
      simp only [add, Bool.or_eq_true, beq_iff_eq] at hz
      rcases hz with (hz | rfl) | rfl
      · exact close_extensive rules _ _
          (by simp [add, close_extensive rules (add s x) z (by simp [add, hz])])
      · exact close_extensive rules _ _
          (by simp [add, close_extensive rules (add s z) z (by simp [add])])
      · exact close_extensive rules _ _ (by simp [add])
  rw [key, key]
  congr 1
  funext z
  simp only [add]
  cases s z <;> cases z == a <;> cases z == b <;> rfl

/-! ## Deterministic finite automata -/

/-- A DFA over alphabet `σ` with state type `Q`. -/
structure DFA (σ Q : Type) where
  start : Q
  next : Q → σ → Q
  accept : Q → Bool

def DFA.run {σ Q : Type} (M : DFA σ Q) (w : List σ) : Q := w.foldl M.next M.start

/-- **Finite-state collapse.** A Horn chapter with goal atom `g` is a DFA whose
states are fact sets and whose letters are established facts. -/
def toDFA (rules : List (Clause n)) (g : Fin n) : DFA (Fin n) (Facts n) where
  start := close rules (fun _ => false)
  next s a := close rules (add s a)
  accept s := s g

/-- Reachable DFA states are closed fact sets (so at most `2ⁿ` matter). -/
theorem foldl_closed (rules : List (Clause n)) (g : Fin n) :
    ∀ (w : List (Fin n)) (q : Facts n), Closed rules q →
      Closed rules (w.foldl (toDFA rules g).next q)
  | [], _, h => h
  | _ :: w, _, _ => foldl_closed rules g w _ (close_closed _ _)

theorem toDFA_run_closed (rules : List (Clause n)) (g : Fin n) (w : List (Fin n)) :
    Closed rules ((toDFA rules g).run w) :=
  foldl_closed rules g w _ (close_closed _ _)

end Scripture.Core.Logic.Horn
