import Scripture.Core.Logic.Comparison

/-!
# Tattvārthasūtra 1.1–3 — evidence for right vision

Take the pronoun in 1.3 to refer to right vision. An origin here is the
positive report of that mode of arising, not mere hearing or lack of study.
The conjunction is a stress test against the disjunctive reading of vā.
-/
namespace Scripture.Jain.Origins
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support Scripture.Core.Logic.Comparison

def eitherOrigin : Reading 6 where
  labels := #v["Spontaneous origin", "Acquired origin", "Right knowledge",
               "Right conduct", "Right vision", "Path to liberation"]
  seeds := [0,1,2,3]
  rules := [⟨[0],4⟩, ⟨[1],4⟩, ⟨[4,2,3],5⟩]
  goal := 5

def bothOrigins : Reading 6 := {eitherOrigin with rules := [⟨[0,1],4⟩, ⟨[4,2,3],5⟩]}

theorem both_preserved : Preserves bothOrigins eitherOrigin :=
  validates_preserves rfl (by decide)

theorem spontaneous_suffices :
    wins eitherOrigin [0,2,3] = true ∧ wins bothOrigins [0,2,3] = false := by decide

theorem acquired_suffices :
    wins eitherOrigin [1,2,3] = true ∧ wins bothOrigins [1,2,3] = false := by decide

theorem origins_alone :
    wins eitherOrigin [0,1] = false ∧ wins bothOrigins [0,1] = false := by decide

theorem vision_without_origin_report :
    wins bothOrigins [2,3,4] = true ∧ wins eitherOrigin [2,3,4] = true := by decide

theorem common_obstacles :
    blocks eitherOrigin [2] = true ∧ blocks eitherOrigin [3] = true ∧
    blocks eitherOrigin [0,1] = true ∧ blocks eitherOrigin [0] = false ∧
    blocks eitherOrigin [1] = false := by decide

end Scripture.Jain.Origins
