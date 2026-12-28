import Scripture.Core.Logic.Consequence

/-!
# Layer 4 — Daodejing 42, the four occurrences of 生

The atom for a term says it has been reached in a reading of the sequence.
We distinguish successive generation from a direct textual occurrence.
The final term 萬物 denotes the myriad things, without a numerical census.
-/

namespace Scripture.Daoist.Generation

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def generation : Reading 5 where
  labels := #v["Dao", "One", "Two", "Three", "Myriad things"]
  rules := [⟨[0], 1⟩, ⟨[1], 2⟩, ⟨[2], 3⟩, ⟨[3], 4⟩]
  seeds := [0]
  goal := 4

theorem mediated : Forces generation.rules (seed [0]) 4 ∧
    (⟨[0], 4⟩ : Clause 5) ∉ generation.rules :=
  ⟨(verdict generation _).mp (by decide), by decide⟩

theorem irreducible : generation.allRulesNeeded = true := by decide

theorem not_reversible : ¬ Forces generation.rules (seed [4]) 0 := by
  intro h
  have contra := h (seed [4]) (fun _ ha => ha) (by
    simp [Models, generation, seed])
  exact Bool.noConfusion contra

end Scripture.Daoist.Generation
