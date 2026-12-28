import Scripture.Core.Logic.Consequence

/-!
# Layer 4 — Romans 5:3–4

Supply the repeated verb in the two elliptical clauses of verse 4. Read
the three links conditionally, without generalizing to a law of psychology.
-/

namespace Scripture.Christian.Romans

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def endurance : Reading 4 where
  labels := #v["Affliction", "Endurance", "Proven character", "Hope"]
  rules := [⟨[0], 1⟩, ⟨[1], 2⟩, ⟨[2], 3⟩]
  seeds := [0]
  goal := 3

theorem hope_by_steps : Derives endurance.rules (seed [0]) 3 :=
  complete.mp ((verdict endurance _).mp (by decide))

theorem no_converse : ({endurance with seeds := [3]} : Reading 4).result 0 = false := by decide

theorem every_link_needed : endurance.allRulesNeeded = true := by decide

end Scripture.Christian.Romans
