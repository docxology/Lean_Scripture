import Scripture.Core.Logic.Support

/-!
# Layer 4 — Yasna 19.6, scope of recall

Two parsings of the English translation by Mills. An ordered performance
is one atom, so a pair of unordered actions cannot stand in for a sequence.
Fix an intact recitation. Section 7 discusses omissions separately. The goal
means that the promise in this reading applies.
-/

namespace Scripture.Zoroastrian.Recitation

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def localRecall : Reading 5 where
  labels := #v["Mental recall", "Undertone after recall", "Undertone then aloud",
               "Worship with intoned chant", "Bridge promise applies"]
  rules := [⟨[0, 1], 4⟩, ⟨[2], 4⟩, ⟨[3], 4⟩]
  seeds := [0, 1, 2, 3]
  goal := 4

def sharedRecall : Reading 5 :=
  {localRecall with rules := [⟨[0, 1], 4⟩, ⟨[0, 2], 4⟩, ⟨[0, 3], 4⟩]}

theorem local_implies_shared_model (v : Facts 5) (h : Models localRecall.rules v) :
    Models sharedRecall.rules v := by
  simp [Models, sharedRecall, localRecall] at *
  exact ⟨h.1, fun _ => h.2.1, fun _ => h.2.2⟩

theorem scope_monotone (s : Facts 5) (a : Fin 5)
    (h : Forces sharedRecall.rules s a) : Forces localRecall.rules s a :=
  fun v hs hm => h v hs (local_implies_shared_model v hm)

theorem with_recall (s : Facts 5) (h : s 0 = true) (a : Fin 5) :
    Forces localRecall.rules s a ↔ Forces sharedRecall.rules s a := by
  refine ⟨?_, scope_monotone _ _⟩
  intro hf v hs hm
  apply hf v hs
  simp [Models, sharedRecall, localRecall] at *
  exact ⟨hm.1, hm.2.1 (hs 0 h), hm.2.2 (hs 0 h)⟩

theorem separating_performance : wins localRecall [2] = true ∧
    wins sharedRecall [2] = false := by decide

theorem recall_alone : wins localRecall [0] = false ∧ wins sharedRecall [0] = false := by decide

theorem dual_deletion :
    ((scenario localRecall [2,3]).omitRule 1).result 4 = true ∧ ((scenario localRecall [2,3]).omitRule 2).result 4 = true ∧
    (omitPair (scenario localRecall [2,3]) 1 2).result 4 = false := by decide

end Scripture.Zoroastrian.Recitation
