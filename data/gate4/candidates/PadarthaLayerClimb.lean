/- gate4
id: padartha-layer-climb
tradition: vedic
debate: "Vyākaraṇa vs. Vaiśeṣika on padārtha: word-meaning for the grammarians, ontological category for the logicians"
claimed_layer: 1
proposer: hand-written for this log
expected: rejected
purpose: "Exercises layer discipline. A grammar-level (L1) claim imports a Layer-4 doctrinal module; the kernel accepts the proof, the layer check does not."
anchors:
  - ref: "Aṣṭādhyāyī 6.1.87 (ād guṇaḥ); Vaiśeṣikasūtra 1.1.4"
    note: not in the pinned corpora (GRETIL unreachable from the build environment)
-/
import Scripture.Vedic.Panini
import Scripture.NavyaNyaya.Padartha

namespace Gate4.PadarthaGrammar

open Scripture.Vedic.Panini Scripture.NavyaNyaya.Padartha

/-- A guṇa sandhi together with the seven Vaiśeṣika categories, conflated under "padārtha". -/
theorem grammar_with_categories : firing .a .i = some "6.1.87" ∧ padarthas.length = 7 := by decide

end Gate4.PadarthaGrammar
