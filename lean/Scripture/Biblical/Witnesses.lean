import Scripture.Core.Logic.Support

/-!
# Layer 4 — Deuteronomy 19:15

The three slots refer to three *different people* speaking to one matter.
The goal records a witness threshold only. This abstracts neither the
content of their reports nor a verdict on the matter.
-/

namespace Scripture.Biblical.Witnesses

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def hearing : Reading 4 where
  labels := #v["Witness A", "Witness B", "Witness C", "Witness threshold"]
  rules := [⟨[0, 1], 3⟩, ⟨[0, 2], 3⟩, ⟨[1, 2], 3⟩]
  seeds := [0, 1, 2]
  goal := 3

theorem threshold (v : Facts 4) (h : Models hearing.rules v) :
    (v 0 = true ∧ v 1 = true) ∨ (v 0 = true ∧ v 2 = true) ∨
      (v 1 = true ∧ v 2 = true) → v 3 = true := by
  simp [Models, hearing] at h
  rintro (⟨a, b⟩ | ⟨a, c⟩ | ⟨b, c⟩)
  · exact h.1 a b
  · exact h.2.1 a c
  · exact h.2.2 b c

theorem repetition_insufficient : wins hearing [0, 0, 0] = false := by decide

theorem every_single_loss_survives :
    (hearing.omitSeed 0).result 3 = true ∧ (hearing.omitSeed 1).result 3 = true ∧
    (hearing.omitSeed 2).result 3 = true := by decide

theorem two_losses_block : blocks hearing [0, 1] = true := by decide

theorem standards_diverge : 2 ≤ (4 : Nat) ∧ ¬ (4 = 2 ∨ 4 = 3) := by decide

def TwoDistinct {α : Type} (reports : List α) : Prop :=
  ∃ a ∈ reports, ∃ b ∈ reports, a ≠ b

theorem same_person {α : Type} (a : α) : ¬ TwoDistinct [a, a, a] := by
  simp [TwoDistinct]

theorem third_unnecessary {α : Type} {a b : α} (c : α) (h : a ≠ b) :
    TwoDistinct [a,b] ∧ TwoDistinct [a,b,c] :=
  ⟨⟨a, by simp, b, by simp, h⟩, ⟨a, by simp, b, by simp, h⟩⟩

end Scripture.Biblical.Witnesses
