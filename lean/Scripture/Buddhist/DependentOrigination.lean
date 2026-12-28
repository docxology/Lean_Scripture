import Scripture.Core.Logic.Consequence
import Scripture.Buddhist.Paticcasamuppada

/-!
# Layer 4 — Conditionality and the two sheaves of reeds

Ud 1.3 and SN 12.1 present parallel sequences of arising and cessation.
A rule represents one conditional in a chosen abstraction. The final label
abbreviates aging, death and the accompanying list of afflictions.
SN 12.67 §7 uses a pair of mutually supporting bundles of reeds.
-/

namespace Scripture.Buddhist.DependentOrigination

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def arising : Reading 12 where
  labels := #v["Ignorance", "Formations", "Consciousness", "Name and form", "Six sense bases",
    "Contact", "Feeling", "Craving", "Clinging", "Becoming", "Birth", "Aging and death"]
  rules := [⟨[0], 1⟩, ⟨[1], 2⟩, ⟨[2], 3⟩, ⟨[3], 4⟩, ⟨[4], 5⟩, ⟨[5], 6⟩,
    ⟨[6], 7⟩, ⟨[7], 8⟩, ⟨[8], 9⟩, ⟨[9], 10⟩, ⟨[10], 11⟩]
  seeds := [0]
  goal := 11

/-- Reuse the order, with fresh meanings for every atom. -/
def cessation : Reading 12 :=
  {arising with labels := arising.labels.map (fun s => "Cessation of " ++ s)}

theorem parallel_order : cessation.rules = arising.rules ∧ cessation.result = arising.result :=
  ⟨rfl, rfl⟩

theorem conditional_end : Forces arising.rules (seed arising.seeds) arising.goal :=
  (verdict arising _).mp (by decide)

theorem feeling_gap : (arising.omitRule 6).result 6 = true ∧
    (arising.omitRule 6).result 7 = false ∧ (arising.omitRule 6).result 11 = false := by decide

/-- Even when all arising links hold, cessation at the first stage does
not propagate without its own laws. The two valuations are independent. -/
theorem cessation_needs_laws :
    ∃ a c : Facts 12, Models arising.rules a ∧ a 0 = true ∧ c 0 = true ∧ c 11 = false := by
  exact ⟨fun _ => true, seed [0], fun _ _ _ => rfl, rfl, rfl, rfl⟩

/-- Even reading cessation as absence does not make it a consequence of
sufficient conditions alone. See the separate Requires hypothesis in
Paticcasamuppada.asati_iff_requires. -/
theorem gives_without_requires :
    ∃ p : Nat → Prop, Paticcasamuppada.Gives 11 p ∧ ¬ p 0 ∧ p 11 ∧
      ¬ Paticcasamuppada.Requires 11 p := by
  refine ⟨(fun i => 0 < i), fun k _ _ => Nat.zero_lt_succ k, by decide, by decide, ?_⟩
  intro h
  exact (Nat.lt_irrefl 0) (h 0 (by decide) (by decide))

def reeds : Reading 2 where
  labels := #v["Consciousness", "Name and form"]
  rules := [⟨[0], 1⟩, ⟨[1], 0⟩]
  seeds := [0]
  goal := 1

theorem mutual_support : Forces reeds.rules (seed [0]) 1 ∧ Forces reeds.rules (seed [1]) 0 :=
  ⟨(verdict reeds _).mp (by decide),
    (verdict {reeds with seeds := [1]} _).mp (by decide)⟩

theorem cycle_needs_seed : ¬ Derives reeds.rules (seed []) 0 := by
  intro h
  have no : ({reeds with seeds := []} : Reading 2).result 0 = false := by decide
  exact Bool.noConfusion (no.symm.trans ((verdict {reeds with seeds := []} _).mpr (sound h)))

theorem no_strict_rank :
    ¬ ∃ rank : Fin 2 → Nat, ∀ r ∈ reeds.rules, ∀ x ∈ r.body, rank x < rank r.head := by
  rintro ⟨rank, h⟩
  have h₁ : rank 0 < rank 1 := h ⟨[0], 1⟩ (by decide) 0 (by decide)
  have h₂ : rank 1 < rank 0 := h ⟨[1], 0⟩ (by decide) 1 (by decide)
  exact Nat.lt_asymm h₁ h₂

end Scripture.Buddhist.DependentOrigination
