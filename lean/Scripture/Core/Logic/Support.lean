import Scripture.Core.Logic.Consequence

/-!
# Layer 3 — Reasons for a verdict

Enumerate sublists of the supplied facts, keeping the rules fixed. A support
is an inclusion-minimal sufficient sublist. A cut is an inclusion-minimal
removal that destroys sufficiency. Removing a fact removes all its occurrences.
Exported readings have distinct starting atoms. Enumeration is intended for
small premise sets, independently of the size of the ambient vocabulary.
-/

namespace Scripture.Core.Logic.Support

open Horn Consequence

variable {α : Type} {n : Nat}

/-- All choices in source order, including the empty choice. -/
def choices : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    let rest := choices xs
    rest ++ rest.map (x :: ·)

theorem mem_choices {s xs : List α} : s ∈ choices xs ↔ s.Sublist xs := by
  constructor
  · induction xs generalizing s with
    | nil => simp [choices]
    | cons a xs ih =>
      simp only [choices, List.mem_append, List.mem_map]
      rintro (h | ⟨t, ht, rfl⟩)
      · exact (ih h).cons _
      · exact (ih ht).cons_cons _
  · intro h
    induction h with
    | slnil => simp [choices]
    | cons a _ ih => exact List.mem_append_left _ ih
    | cons_cons a _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

def minima (p : List α → Bool) (xs : List α) : List (List α) :=
  (choices xs).filter fun s =>
    p s && (choices s).all (fun t => decide (s.length ≤ t.length) || !p t)

theorem mem_minima {p : List α → Bool} {s xs : List α} :
    s ∈ minima p xs ↔ s.Sublist xs ∧ p s = true ∧
      ∀ t, t.Sublist s → p t = true → s.length ≤ t.length := by
  simp only [minima, List.mem_filter, mem_choices, Bool.and_eq_true,
    List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h, hp, hmin⟩
    refine ⟨h, hp, fun t ht hw => ?_⟩
    exact (hmin t ht).resolve_right (by simp [hw])
  · rintro ⟨h, hp, hmin⟩
    refine ⟨h, hp, fun t ht => ?_⟩
    cases he : p t with
    | false => exact .inr rfl
    | true => exact .inl (hmin t ht he)

/-- A successful input can be pruned to a minimal successful input. -/
theorem prune {p : List α → Bool} (s : List α) (h : p s = true) :
    ∃ t ∈ minima p s, t.Sublist s := by
  by_cases m : ∀ t, t.Sublist s → p t = true → s.length ≤ t.length
  · exact ⟨s, mem_minima.mpr ⟨.refl _, h, m⟩, .refl _⟩
  · obtain ⟨t, ht⟩ := Classical.not_forall.mp m
    obtain ⟨ht, hw⟩ := Classical.not_forall.mp ht
    obtain ⟨hw, hlt⟩ := Classical.not_forall.mp hw
    obtain ⟨u, hu, hs⟩ := prune t hw
    exact ⟨u, mem_minima.mpr ⟨hs.trans ht, (mem_minima.mp hu).2⟩, hs.trans ht⟩
termination_by s.length
decreasing_by omega

def wins (r : Reading n) (xs : List (Fin n)) : Bool :=
  ({r with seeds := xs} : Reading n).result r.goal

def remaining (xs del : List (Fin n)) := xs.filter (fun a => !del.contains a)
def supports (r : Reading n) := minima (wins r) r.seeds
def blocks (r : Reading n) (del : List (Fin n)) := !wins r (remaining r.seeds del)
def cuts (r : Reading n) := minima (blocks r) r.seeds

variable {r : Reading n} {s t : List (Fin n)}

theorem wins_iff : wins r s = true ↔ Forces r.rules (seed s) r.goal :=
  verdict {r with seeds := s} _

theorem wins_mono (h : s ⊆ t) (hs : wins r s = true) : wins r t = true := by
  apply wins_iff.mpr
  apply weaken (fun _ hr => hr) _ (wins_iff.mp hs)
  intro a ha
  simp only [seed, List.contains_iff_mem] at *
  exact h ha

theorem supports_iff : s ∈ supports r ↔
    s.Sublist r.seeds ∧ Forces r.rules (seed s) r.goal ∧
    ∀ t, t.Sublist s → Forces r.rules (seed t) r.goal → s.length ≤ t.length := by
  simp only [supports, mem_minima, wins_iff]

theorem supported_iff (h : s.Sublist r.seeds) :
    wins r s = true ↔ ∃ t ∈ supports r, t.Sublist s := by
  constructor
  · intro hw
    obtain ⟨u, hu, hs⟩ := prune s hw
    exact ⟨u, mem_minima.mpr ⟨hs.trans h, (mem_minima.mp hu).2⟩, hs⟩
  · rintro ⟨u, hu, hs⟩
    exact wins_mono hs.subset (mem_minima.mp hu).2.1

/-- A blocked goal is precisely one for which every sufficient route is hit. -/
theorem blocks_iff_hits : blocks r s = true ↔
    ∀ t ∈ supports r, ∃ a ∈ t, a ∈ s := by
  constructor
  · intro hb t ht
    apply Classical.byContradiction
    intro miss
    have inc : t ⊆ remaining r.seeds s := by
      intro a ha
      have hn : a ∉ s := fun hm => miss ⟨a, ha, hm⟩
      simp [remaining, (mem_minima.mp ht).1.subset ha, hn]
    have hw := wins_mono inc (mem_minima.mp ht).2.1
    simp [blocks, hw] at hb
  · intro hits
    simp only [blocks, Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro hw
    obtain ⟨u, hu, hs⟩ := (supported_iff (r := r) List.filter_sublist).mp hw
    obtain ⟨a, ha, hm⟩ := hits u hu
    have hn := hs.subset ha
    simp [hm] at hn

theorem cuts_iff : s ∈ cuts r ↔ s.Sublist r.seeds ∧
    (∀ t ∈ supports r, ∃ a ∈ t, a ∈ s) ∧
    ∀ u : List (Fin n), u.Sublist s → (∀ t ∈ supports r, ∃ a ∈ t, a ∈ u) → s.length ≤ u.length := by
  simp only [cuts, mem_minima, blocks_iff_hits]

theorem cut_countermodel (h : s ∈ cuts r) :
    ∃ v, Le (seed (remaining r.seeds s)) v ∧ Models r.rules v ∧ v r.goal = false := by
  apply countermodel_iff.mp
  have no := (mem_minima.mp h).2.1
  simpa only [blocks, wins, result_eq, Bool.not_eq_true'] using no

/-- One row per retained set of starting facts. -/
def scenario (r : Reading n) (s : List (Fin n)) : Reading n := {r with seeds := s}

/-- A pair omission always refers to the original rule indices. -/
def omitPair (r : Reading n) (i j : Nat) : Reading n :=
  if i = j then r.omitRule i
  else {r with rules := (r.rules.eraseIdx (max i j)).eraseIdx (min i j)}

theorem pair_same (r : Reading n) (i : Nat) : omitPair r i i = r.omitRule i := by
  simp [omitPair]

theorem pair_swap (r : Reading n) (i j : Nat) : omitPair r i j = omitPair r j i := by
  by_cases e : i = j
  · rw [e]
  · simp [omitPair, e, Ne.symm e, Nat.max_comm, Nat.min_comm]

theorem pair_persists {i j : Nat} (lt : i < j) (h : (r.omitRule j).result r.goal = false) :
    ¬ Forces (omitPair r i j).rules (seed r.seeds) r.goal := by
  simp only [omitPair, ite_eq_right (Nat.ne_of_lt lt), Nat.max_eq_right (Nat.le_of_lt lt),
    Nat.min_eq_left (Nat.le_of_lt lt)]
  apply failure_persists (more := (r.omitRule j).rules) (v := seed r.seeds)
  · exact (List.eraseIdx_sublist _ _).subset
  · exact fun _ hx => hx
  · rwa [result_eq] at h

/-- A deadline counts rule applications along the longest branch. -/
def Within (rs : List (Clause n)) (s : Facts n) : Nat → Fin n → Prop
  | 0, a => s a = true
  | k + 1, a => Within rs s k a ∨
      ∃ c ∈ rs, c.head = a ∧ ∀ b ∈ c.body, Within rs s k b

theorem next_round (rs : List (Clause n)) (s : Facts n) (k : Nat) :
    iter rs (k + 1) s = step rs (iter rs k s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih (step rs s)

theorem within_iff (rs : List (Clause n)) (s : Facts n) (k : Nat) (a : Fin n) :
    iter rs k s a = true ↔ Within rs s k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Within, next_round, step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true, ih]

theorem deadline (r : Reading n) (a : Fin n) :
    Within r.rules (seed r.seeds) n a ↔ Forces r.rules (seed r.seeds) a := by
  rw [← within_iff]
  exact close_iff_forces

end Scripture.Core.Logic.Support
