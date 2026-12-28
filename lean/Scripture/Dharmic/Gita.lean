import Scripture.Core.Logic.Consequence

/-!
# Layer 4 — A lexical bridge in Bhagavad Gītā 2.62–63

Dhyāyato viṣayān describes sustained dwelling on sense objects. This is a
conditional reading of the sequence, not a rule about every perception.
Verse 63 moves from smṛtivibhrama to smṛtibhraṃśa. We keep the two terms
apart and expose the proposed link as rule 5 (zero-based).
-/

namespace Scripture.Dharmic.Gita

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Atom labels are glosses. The bridge is deliberately one-way. -/
def descent : Reading 9 where
  labels := #v["Dwelling on objects", "Attachment", "Desire", "Anger", "Bewilderment",
    "Disordered memory", "Lapse of memory", "Loss of discernment", "Ruin"]
  rules := [⟨[0], 1⟩, ⟨[1], 2⟩, ⟨[2], 3⟩, ⟨[3], 4⟩, ⟨[4], 5⟩, ⟨[5], 6⟩, ⟨[6], 7⟩, ⟨[7], 8⟩]
  seeds := [0]
  goal := 8

theorem with_bridge : Forces descent.rules (seed descent.seeds) descent.goal :=
  (verdict descent _).mp (by decide)

theorem without_bridge :
    ¬ Forces (descent.omitRule 5).rules (seed descent.seeds) descent.goal := by
  intro h
  have no : (descent.omitRule 5).result descent.goal = false := by decide
  exact Bool.noConfusion (no.symm.trans ((verdict (descent.omitRule 5) _).mpr h))

/-- The unbridged premises determine the first memory term but leave the
second open. The least model witnesses the gap. -/
theorem memory_boundary :
    (descent.omitRule 5).result 5 = true ∧ (descent.omitRule 5).result 6 = false := by decide

theorem each_step_matters : descent.allRulesNeeded = true := by decide

end Scripture.Dharmic.Gita
