import Scripture.Core.Logic.Horn

/-!
# Layer 3 — Consequence and countermodels for finite Horn theories

Fix an interpretation of the atoms and choose some starting facts. A positive
verdict means the goal holds in **every** Boolean model extending those facts.
On a negative verdict the very same computation gives a separating model.
This also applies to a theory with premises removed. No closed-world negation
is needed: a false entry means that the atom is not forced.
-/

namespace Scripture.Core.Logic.Consequence

open Horn

variable {n : Nat}

/-- Truth of each implication in a valuation, independently of the algorithm. -/
def Models (rules : List (Clause n)) (v : Facts n) : Prop :=
  ∀ r ∈ rules, (∀ x ∈ r.body, v x = true) → v r.head = true

/-- Semantic consequence relative to supplied facts. -/
def Forces (rules : List (Clause n)) (s : Facts n) (a : Fin n) : Prop :=
  ∀ v, Le s v → Models rules v → v a = true

/-- Finite proof trees. A cyclic set of rules alone does not supply a leaf. -/
inductive Derives (rules : List (Clause n)) (s : Facts n) : Fin n → Prop where
  | given {x} (h : s x = true) : Derives rules s x
  | applyRule (r) (hr : r ∈ rules) (sub : ∀ x ∈ r.body, Derives rules s x) :
      Derives rules s r.head

variable {rs : List (Clause n)} {s v : Facts n} {a : Fin n}

theorem models_iff_closed : Models rs v ↔ Closed rs v := by
  constructor
  · intro h x
    cases e : v x with
    | true => exact step_extensive rs v x e
    | false =>
      apply Bool.eq_false_iff.mpr
      intro hx
      simp only [step, e, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        List.all_eq_true] at hx
      obtain ⟨r, hr, rfl, hb⟩ := hx
      exact absurd (h r hr hb) (by simp [e])
  · intro h r hr hb
    rw [← h r.head]
    simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      List.all_eq_true]
    exact Or.inr ⟨r, hr, rfl, hb⟩

theorem sound (h : Derives rs s a) : Forces rs s a := by
  intro v hs hm
  induction h with
  | given h => exact hs _ h
  | applyRule r hr _ ih => exact hm r hr ih

/-- Each positive entry of every finite round has a proof tree. -/
theorem iter_derives (k : Nat) (t : Facts n) (ht : ∀ x, t x = true → Derives rs s x)
    (h : iter rs k t a = true) : Derives rs s a := by
  induction k generalizing t with
  | zero => exact ht a h
  | succ k ih =>
    apply ih (step rs t) _ h
    intro x hx
    simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true] at hx
    rcases hx with hx | ⟨r, hr, rfl, hb⟩
    · exact ht x hx
    · exact .applyRule r hr (fun y hy => ht y (hb y hy))

theorem close_iff_forces : close rs s a = true ↔ Forces rs s a := by
  constructor
  · intro h v hs hm
    exact close_least rs hs (models_iff_closed.mp hm) a h
  · intro h
    exact h _ (close_extensive rs s) (models_iff_closed.mpr (close_closed rs s))

theorem complete : Forces rs s a ↔ Derives rs s a :=
  ⟨fun h => iter_derives n s (fun _ => .given) (close_iff_forces.mpr h), sound⟩

theorem countermodel_iff : close rs s a = false ↔
    ∃ v, Le s v ∧ Models rs v ∧ v a = false := by
  constructor
  · exact fun h => ⟨_, close_extensive rs s, models_iff_closed.mpr (close_closed rs s), h⟩
  · rintro ⟨v, hs, hm, hv⟩
    exact Bool.eq_false_iff.mpr fun h => by
      have := close_iff_forces.mp h v hs hm
      simp [hv] at this

theorem weaken {more : List (Clause n)} (incl : ∀ r ∈ rs, r ∈ more)
    (hs : Le s v) (h : Forces rs s a) : Forces more v a := by
  intro w hw hm
  exact h w (fun x hx => hw x (hs x hx)) (fun r hr => hm r (incl r hr))

/-- A failed deletion test excludes *every* smaller subtheory as well. -/
theorem failure_persists {more : List (Clause n)} (incl : ∀ r ∈ rs, r ∈ more)
    (hs : Le s v) (h : close more v a = false) : ¬ Forces rs s a := by
  intro forced
  have := close_iff_forces.mpr (weaken incl hs forced)
  simp [h] at this

/-- Materialize every round, so branching calls to a fact in the previous
round reuse a single vector. In particular the interpreter cannot defer
its construction until a partially applied function is called. -/
def rounds (rules : List (Clause n)) : Nat → Facts n → Vector Bool n
  | 0, t => Vector.ofFn t
  | k + 1, t =>
    let values := Vector.ofFn (step rules t)
    rounds rules k (fun x => values[x])

theorem rounds_eq (rules : List (Clause n)) (k : Nat) (t : Facts n) :
    rounds rules k t = Vector.ofFn (iter rules k t) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [rounds, ih, iter]
    have h : (fun x : Fin n => (Vector.ofFn (step rules t))[x]) = step rules t := by
      funext x
      simp
    rw [h]

def run (rules : List (Clause n)) (k : Nat) (t : Facts n) : Facts n :=
  fun x => (rounds rules k t)[x]

theorem run_eq (rules : List (Clause n)) (k : Nat) (t : Facts n) :
    run rules k t = iter rules k t := by
  funext x
  simp [run, rounds_eq]

/-- A finite reading keeps indices in bounds. The labels and the choice to
treat a textual connection as an implication are editorial inputs. -/
structure Reading (n : Nat) where
  labels : Vector String n
  rules : List (Clause n)
  seeds : List (Fin n)
  goal : Fin n

def seed (xs : List (Fin n)) : Facts n := fun x => xs.contains x

def Reading.result (r : Reading n) : Facts n := run r.rules n (seed r.seeds)

theorem result_eq (r : Reading n) : r.result = close r.rules (seed r.seeds) :=
  run_eq _ _ _

theorem verdict (r : Reading n) (x : Fin n) :
    r.result x = true ↔ Forces r.rules (seed r.seeds) x := by
  rw [result_eq, close_iff_forces]

theorem separating_model (r : Reading n) (h : r.result a = false) :
    Le (seed r.seeds) r.result ∧ Models r.rules r.result ∧ r.result a = false := by
  refine ⟨?_, ?_, h⟩
  · rw [result_eq]; exact close_extensive _ _
  · rw [result_eq]; exact models_iff_closed.mpr (close_closed _ _)

/-- Single-premise omissions retain the order of all remaining premises. -/
def Reading.omitRule (r : Reading n) (i : Nat) : Reading n :=
  {r with rules := r.rules.eraseIdx i}

def Reading.omitSeed (r : Reading n) (i : Nat) : Reading n :=
  {r with seeds := r.seeds.eraseIdx i}

def Reading.allRulesNeeded (r : Reading n) : Bool :=
  r.result r.goal && (List.range r.rules.length).all fun i => !(r.omitRule i).result r.goal

def Reading.allSeedsNeeded (r : Reading n) : Bool :=
  r.result r.goal && (List.range r.seeds.length).all fun i => !(r.omitSeed i).result r.goal

theorem rule_essential (r : Reading n) (h : r.allRulesNeeded = true)
    (i : Nat) (hi : i < r.rules.length) :
    Forces r.rules (seed r.seeds) r.goal ∧ ¬ Forces (r.rules.eraseIdx i) (seed r.seeds) r.goal := by
  simp only [Reading.allRulesNeeded, Bool.and_eq_true] at h
  obtain ⟨yes, rest⟩ := h
  have no := List.all_eq_true.mp rest i (List.mem_range.mpr hi)
  refine ⟨(verdict r _).mp yes, ?_⟩
  intro h'
  have := (verdict (r.omitRule i) r.goal).mpr h'
  simp [this] at no

end Scripture.Core.Logic.Consequence
