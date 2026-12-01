/- gate4
id: mimamsa-specificity
tradition: vedic
debate: "Mīmāṃsā: the specific duty (agnīṣomīya animal rite) restricts the general prohibition na hiṃsyāt; the desire-based śyena does not"
claimed_layer: 3
proposer: hand-written for this log
expected: accepted
anchors:
  - ref: "Śabara, Bhāṣya on Pūrvamīmāṃsāsūtra 1.1.2 (the śyena discussion)"
    note: not in the pinned corpora (GRETIL unreachable from the build environment)
-/
import Scripture.Vedic.Mimamsa

namespace Gate4.MimamsaSpecificity

open Scripture.Vedic.Mimamsa

/-- Exactly the śyena world violates a norm. -/
theorem only_syena_violates : ∀ w : Fin 3, (violations norms w ≠ []) ↔ w.val = 2 := by decide

/-- Specificity does the work: drop the agnīṣomīya duty and the general
prohibition is violated in the rite itself. -/
theorem without_specific_duty :
    violations (norms.eraseIdx 1) 1 = ["na hiṃsyāt (do not harm)"] := by decide

/-- The kind matters: were the śyena a fixed duty (*nitya*) rather than
desire-based (*kāmya*), it too would restrict the prohibition. -/
theorem kind_matters :
    violations (norms.map fun m => { m with kind := .nitya }) 2 = [] := by decide

end Gate4.MimamsaSpecificity
