import Scripture.Core.Logic.Support

/-!
# Layer 4 — Euclid I, common notions one and two

Use equality of natural numbers as one interpretation of equality of
magnitudes. The Horn atoms describe evidence for equations. All four
combinations of direct and mediated component equalities suffice.
-/

namespace Scripture.Greek.CommonNotions

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def totals : Reading 7 where
  labels := #v["x = z", "y = z", "u = w", "v = w", "x = y", "u = v", "x + u = y + v"]
  rules := [⟨[0, 1], 4⟩, ⟨[2, 3], 5⟩, ⟨[4, 5], 6⟩]
  seeds := [0, 1, 2, 3, 4, 5]
  goal := 6

theorem common_standard {α : Type} {x y z : α} (hx : x = z) (hy : y = z) : x = y :=
  hx.trans hy.symm

theorem add_equals {x y u v : Nat} (h : x = y) (k : u = v) : x + u = y + v :=
  by rw [h, k]

theorem two_standards {x y z u v w : Nat}
    (hx : x = z) (hy : y = z) (hu : u = w) (hv : v = w) : x + u = y + v :=
  add_equals (common_standard hx hy) (common_standard hu hv)

theorem not_invertible : ∃ x y u v : Nat, x + u = y + v ∧ x ≠ y ∧ u ≠ v :=
  ⟨1, 2, 3, 2, by decide⟩

theorem only_total : ¬ Forces totals.rules (seed [6]) 4 := by
  intro h
  have hm : Models totals.rules (seed [6]) := by simp [Models, totals, seed]
  exact Bool.false_ne_true (h _ (fun _ hx => hx) hm)

theorem mediated : Forces totals.rules (seed [0,1,2,3]) 6 := by
  intro v h hm
  simp [Models, totals] at hm
  exact hm.2.2 (hm.1 (h 0 (by decide)) (h 1 (by decide)))
    (hm.2.1 (h 2 (by decide)) (h 3 (by decide)))

end Scripture.Greek.CommonNotions
