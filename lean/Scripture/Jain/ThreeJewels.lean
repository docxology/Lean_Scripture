import Scripture.Core.Logic.Consequence

/-!
# Layer 4 — Tattvārthasūtra 1.1

Use a conjunction for the path (mokṣamārga), distinct from liberation itself.
The first rule assembles the three jewels. Projection rules express the
other half of the definitional reading.
-/

namespace Scripture.Jain.ThreeJewels

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def jewels : Reading 4 where
  labels := #v["Right vision", "Right knowledge", "Right conduct", "Path to liberation"]
  rules := [⟨[0, 1, 2], 3⟩, ⟨[3], 0⟩, ⟨[3], 1⟩, ⟨[3], 2⟩]
  seeds := [0, 1, 2]
  goal := 3

theorem path_iff (v : Facts 4) (h : Models jewels.rules v) :
    v 3 = true ↔ v 0 = true ∧ v 1 = true ∧ v 2 = true := by
  simp [Models, jewels] at h
  constructor
  · exact fun hv => ⟨h.2.1 hv, h.2.2.1 hv, h.2.2.2 hv⟩
  · exact fun ⟨a, b, c⟩ => h.1 a b c

theorem every_jewel_needed : jewels.allSeedsNeeded = true := by decide

theorem projections_optional :
    ({jewels with rules := jewels.rules.take 1} : Reading 4).result 3 = true ∧
    (jewels.omitRule 0).result 3 = false := by decide

end Scripture.Jain.ThreeJewels
