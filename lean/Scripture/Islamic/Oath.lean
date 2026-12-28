import Scripture.Core.Logic.Support

/-!
# Layer 4 — Qurʾān 5:89

Conditional on the specified oath context. Each primary atom denotes the
complete described performance. Inability is a separate piece of evidence.
No ruling on particular circumstances, legal exclusivity or intention is inferred.
-/

namespace Scripture.Islamic.Oath

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def primary : Reading 6 where
  labels := #v["Feed ten as specified", "Clothe them", "Free an enslaved person",
               "Inability established", "Fast three days", "A listed route applies"]
  rules := [⟨[0], 5⟩, ⟨[1], 5⟩, ⟨[2], 5⟩, ⟨[3, 4], 5⟩]
  seeds := [0, 1, 2]
  goal := 5

def fallback : Reading 6 := {primary with seeds := [3, 4]}

theorem any_primary (a : Fin 6) (h : a = 0 ∨ a = 1 ∨ a = 2) :
    wins primary [a] = true := by
  rcases h with rfl | rfl | rfl <;> decide

theorem no_closed_world : wins primary [4] = false ∧
    (scenario primary [4]).result 3 = false := by decide

theorem fallback_exact : fallback.allSeedsNeeded = true := by decide

theorem no_exclusivity : ∃ v, Models primary.rules v ∧ v 0 = true ∧ v 1 = true :=
  ⟨fun _ => true, fun _ _ _ => rfl, rfl, rfl⟩

theorem survives_two_omissions (i j : Fin 3) (lt : i < j) :
    (omitPair primary i.val j.val).result 5 = true := by
  revert i j
  decide

/-- Neither reverse order nor a repeated index deletes the fast rule here. -/
theorem original_indices :
    (omitPair fallback 2 0).result 5 = true ∧ (omitPair fallback 2 2).result 5 = true ∧
    (omitPair fallback 3 0).result 5 = false := by decide

end Scripture.Islamic.Oath
