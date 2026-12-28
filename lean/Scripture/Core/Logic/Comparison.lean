import Scripture.Core.Logic.Support

/-!
# Layer 3 — Distinguishing two conditional readings

Compare consequences on a specified input vocabulary. A witness for a difference
can always be reduced to a minimal support of the successful side. The other
side stays unsuccessful under that reduction, but can recover on a larger input.
The second test below ranges over arbitrary starting valuations and every atom.
-/
namespace Scripture.Core.Logic.Comparison
open Horn Consequence Support
variable {n : Nat} {r t u : Reading n} {s : List (Fin n)}

/-- Minimal inputs on which the first reading alone entails its goal. -/
def separators (r t : Reading n) :=
  (supports r).filter fun xs => !wins t xs

/-- The input universe is the first reading's starting list. -/
def Preserves (r t : Reading n) : Prop :=
  ∀ xs, xs.Sublist r.seeds → Forces r.rules (seed xs) r.goal → Forces t.rules (seed xs) t.goal

theorem mem_separators : s ∈ separators r t ↔ s ∈ supports r ∧ ¬ Forces t.rules (seed s) t.goal := by
  simp [separators, ← wins_iff]

theorem separates_iff : s ∈ separators r t ↔
    s.Sublist r.seeds ∧ Forces r.rules (seed s) r.goal ∧ ¬ Forces t.rules (seed s) t.goal ∧
    ∀ xs, xs.Sublist s → Forces r.rules (seed xs) r.goal → s.length ≤ xs.length := by
  rw [mem_separators, supports_iff]
  exact ⟨fun h => ⟨h.1.1, h.1.2.1, h.2, h.1.2.2⟩,
         fun h => ⟨⟨h.1, h.2.1, h.2.2.2⟩, h.2.2.1⟩⟩

theorem shrink (h : s.Sublist r.seeds) (yes : Forces r.rules (seed s) r.goal)
    (no : ¬ Forces t.rules (seed s) t.goal) : ∃ xs ∈ separators r t, xs.Sublist s := by
  obtain ⟨xs, hx, hs⟩ := (supported_iff h).mp (wins_iff.mpr yes)
  exact ⟨xs, mem_separators.mpr ⟨hx, fun bad =>
    no (wins_iff.mp (wins_mono hs.subset (wins_iff.mpr bad)))⟩, hs⟩

theorem empty_iff : separators r t = [] ↔ Preserves r t := by
  constructor
  · intro h s hs yes
    apply Classical.byContradiction
    intro no
    obtain ⟨_, hm, _⟩ := shrink hs yes no
    simp [h] at hm
  · intro hp
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro xs hx
    obtain ⟨h, yes, no, _⟩ := separates_iff.mp hx
    exact no (hp xs h yes)

theorem witness_models (h : s ∈ separators r t) :
    Derives r.rules (seed s) r.goal ∧
    ∃ v, Le (seed s) v ∧ Models t.rules v ∧ v t.goal = false := by
  obtain ⟨_, yes, no, _⟩ := separates_iff.mp h
  exact ⟨complete.mp yes, countermodel_iff.mp (Bool.eq_false_iff.mpr
    (fun hw => no (close_iff_forces.mp hw)))⟩

theorem preserves_trans (same : r.seeds = t.seeds) (hrt : Preserves r t)
    (htu : Preserves t u) : Preserves r u :=
  fun xs hx hy => htu xs (same ▸ hx) (hrt xs hx hy)

theorem equivalent_iff (h : r.seeds = t.seeds) :
    separators r t = [] ∧ separators t r = [] ↔
      ∀ xs, xs.Sublist r.seeds →
        (Forces r.rules (seed xs) r.goal ↔ Forces t.rules (seed xs) t.goal) := by
  rw [empty_iff, empty_iff]
  exact ⟨fun p xs hs => ⟨p.1 xs hs, p.2 xs (h ▸ hs)⟩,
         fun p => ⟨fun xs hs => (p xs hs).mp, fun xs hs => (p xs (h.symm ▸ hs)).mpr⟩⟩

/-- A stronger question: does the target validate every source clause? -/
def validates (source target : List (Clause n)) :=
  source.all fun c => run target n (seed c.body) c.head

variable {a b : List (Clause n)}

theorem validates_iff_models : validates a b = true ↔ ∀ v, Models b v → Models a v := by
  simp only [validates, List.all_eq_true, run_eq]
  constructor
  · intro h v hv c hc hbody
    apply close_iff_forces.mp (h c hc) v _ hv
    intro x hx
    exact hbody x (by simpa [seed] using hx)
  · intro h c hc
    apply close_iff_forces.mpr
    intro v hs hv
    exact h v hv c hc fun x hx => hs x (by simpa [seed] using hx)

theorem validates_iff_all : validates a b = true ↔
    ∀ s x, Forces a s x → Forces b s x := by
  rw [validates_iff_models]
  constructor
  · exact fun h s x hx v hs hv => hx v hs (h v hv)
  · intro h v hv c hc hb
    have fx : Forces a v c.head :=
      fun w hw hm => hm c hc (fun x hx => hw x (hb x hx))
    exact h v c.head fx v (fun _ h => h) hv

theorem validates_preserves (goal : r.goal = t.goal)
    (h : validates r.rules t.rules = true) : Preserves r t := by
  intro xs _ hx
  rw [← goal]
  exact validates_iff_all.mp h _ _ hx

/-- Even perfect agreement on the observed goal can hide a different rule. -/
theorem projected_is_weaker :
    let a : Reading 3 := ⟨#v["input", "output", "other"], [⟨[0],1⟩, ⟨[0],2⟩], [0], 1⟩
    let b : Reading 3 := {a with rules := [⟨[0],1⟩]}
    separators a b = [] ∧ separators b a = [] ∧ validates a.rules b.rules = false := by decide

end Scripture.Core.Logic.Comparison
