import Scripture.Core.Logic.Support

/-!
# Layer 4 — Analects 8.2

Four parallel warnings under a common qualification. The last atom is
an editorial disjunction of warning labels. No reverse rule infers the
presence of ritual propriety from an untriggered warning.
-/

namespace Scripture.Confucian.Ritual

open Scripture.Core.Logic.Horn Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def cautions : Reading 10 where
  labels := #v["Without ritual propriety", "Respect", "Caution", "Courage", "Frankness",
               "Weariness", "Timidity", "Disorder", "Harshness", "Some warning applies"]
  rules := [⟨[0, 1], 5⟩, ⟨[0, 2], 6⟩, ⟨[0, 3], 7⟩, ⟨[0, 4], 8⟩,
            ⟨[5], 9⟩, ⟨[6], 9⟩, ⟨[7], 9⟩, ⟨[8], 9⟩]
  seeds := [0, 1, 2, 3, 4]
  goal := 9

theorem courage_warning (v : Facts 10) (h : Models cautions.rules v)
    (guard : v 0 = true) (brave : v 3 = true) : v 7 = true ∧ v 9 = true := by
  simp [Models, cautions] at h
  have disorder := h.2.2.1 guard brave
  exact ⟨disorder, h.2.2.2.2.2.2.1 disorder⟩

def traits : Facts 10 := seed [1,2,3,4]

theorem common_guard : ¬ Forces cautions.rules traits 9 := by
  intro h
  have hm : Models cautions.rules traits := by
    simp [Models, cautions, traits, seed]
  exact Bool.false_ne_true (h traits (fun _ hx => hx) hm)

theorem one_trait_suffices : Forces cautions.rules (seed [0, 3]) 9 := by
  intro v h hm
  exact (courage_warning v hm (h 0 (by decide)) (h 3 (by decide))).2

theorem no_converse : ∃ v, Models cautions.rules v ∧ v 9 = true ∧ v 3 = false := by
  refine ⟨seed [9], ?_, by decide, by decide⟩
  simp [Models, cautions, seed]

end Scripture.Confucian.Ritual
