import Scripture.Core.Logic.Consequence

/-!
# Layer 4 — Yoga Sūtra III.1–4, trayam ekatra

Interpret ekatra as requiring a common object for concentration, meditation
and absorption. Erasing the object index changes the quantifier order.
-/

namespace Scripture.Yoga.Samyama

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def Together {α : Type} (d m s : α → Prop) : Prop := ∃ x, d x ∧ m x ∧ s x

theorem forget_object {α : Type} {d m s : α → Prop} (h : Together d m s) :
    (∃ x, d x) ∧ (∃ x, m x) ∧ (∃ x, s x) := by
  obtain ⟨x, hd, hm, hs⟩ := h
  exact ⟨⟨x, hd⟩, ⟨x, hm⟩, ⟨x, hs⟩⟩

/-- Even pairwise co-occurrence does not suffice. Each practice excludes
a different member of a three-object universe. -/
theorem pairwise_insufficient :
    ∃ d m s : Fin 3 → Prop, (∃ x, d x ∧ m x) ∧ (∃ x, m x ∧ s x) ∧
      (∃ x, s x ∧ d x) ∧ ¬ Together d m s := by
  refine ⟨(· ≠ 0), (· ≠ 1), (· ≠ 2), ⟨2, by decide⟩, ⟨0, by decide⟩,
    ⟨1, by decide⟩, ?_⟩
  rintro ⟨x, h₀, h₁, h₂⟩
  omega

/-- Two possible common objects. In either case all three practices must
share their index. The initial data mix objects, with one full triple. -/
def focus : Reading 7 where
  labels := #v["Concentration A", "Meditation A", "Absorption A", "Concentration B",
    "Meditation B", "Absorption B", "Saṃyama"]
  rules := [⟨[0, 1, 2], 6⟩, ⟨[3, 4, 5], 6⟩]
  seeds := [0, 1, 2, 5]
  goal := 6

theorem mixed_objects : focus.result 6 = true ∧ (focus.omitSeed 2).result 6 = false ∧
    (focus.omitSeed 3).result 6 = true := by decide

end Scripture.Yoga.Samyama
