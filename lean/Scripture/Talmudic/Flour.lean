import Scripture.Core.Logic.Consequence

/-!
# Layer 4 — Mishnah Avot 3:17

The two conditional clauses concern *absences*. No flour, no Torah and
conversely. Their positive reading has a constructive qualification.
-/

namespace Scripture.Talmudic.Flour

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def absences : Reading 2 where
  labels := #v["Flour absent", "Torah absent"]
  rules := [⟨[0], 1⟩, ⟨[1], 0⟩]
  seeds := [1]
  goal := 0

theorem no_unconditional_absence : (absences.omitSeed 0).result 0 = false ∧
    (absences.omitSeed 0).result 1 = false := by decide

theorem double_negations {F T : Prop} (h : ¬ F ↔ ¬ T) : ¬ ¬ F ↔ ¬ ¬ T :=
  ⟨fun f nt => f (h.mpr nt), fun t nf => t (h.mp nf)⟩

theorem stable_equivalence {F T : Prop} (h : ¬ F ↔ ¬ T)
    (sf : ¬ ¬ F → F) (st : ¬ ¬ T → T) : F ↔ T :=
  ⟨fun f => st fun nt => h.mpr nt f, fun t => sf fun nf => h.mp nf t⟩

/-- A uniform upgrade to positive equivalence would eliminate double negation. -/
theorem upgrade_iff_dne :
    (∀ F T : Prop, (¬ F ↔ ¬ T) → (F ↔ T)) ↔ (∀ P : Prop, ¬ ¬ P → P) := by
  constructor
  · intro upgrade P nn
    exact (upgrade P True ⟨fun np => (nn np).elim, fun nt => (nt trivial).elim⟩).mpr trivial
  · exact fun dne F T h => stable_equivalence h (dne F) (dne T)

end Scripture.Talmudic.Flour
