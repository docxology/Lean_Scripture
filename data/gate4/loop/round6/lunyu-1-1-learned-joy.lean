/- gate4
id: lunyu-1-1-learned-joy
tradition: chinese
debate: Analects 1.1 gives study practiced at due times as a joy not conditioned on recognition — the joy holds under being known and under being unknown, while 人不知而不愠 makes non-resentment conditional on ignorance
claimed_layer: 4
proposer: language-model (sixth iterated round; the proposer sees round 5's verdicts)
expected: accepted
anchors:
- shard: lunyu
  ref: Lunyu 1.1
  quote: 学而时习之，不亦说乎？
-/
/-!
# Analects 1.1 — learned joy, not recognized reputation

The opening passage: *学而时习之，不亦说乎？* — to study and practice what one
has learned at due times, is that not a joy? — then the joy of a friend coming
from afar, and the closing mark: *人不知而不愠，不亦君子乎？* — others do not
know one, and one is not resentful; is that not the junzi?

**Model.** The passage's formal content is kept as explicit premises.

1. **Joy is unconditional with respect to recognition.** `joy_unconditional`
   carries both directions: if the practitioner is known, joy holds; if the
   practitioner is not known, joy holds.  Reputation is not a condition of the
   joy of practice.
2. **Non-resentment is conditional on ignorance.** `not_resenting` carries
   the closing clause exactly — not being known implies not resenting.
3. **The junzi mark composes the two.** `junzi_mark` conjoins the joy (which
   survives either epistemic status) with the not-resenting conditional (which
   keeps its own antecedent), so the conjunction holds for every state without
   assuming that the state is known or unknown.

The module asserts nothing about actual practitioners: the conditionals are
the verse's own reading, taken as explicit premises, and the kernel certifies
only their composition — including the case split on whether recognition
obtains.
-/

namespace Gate4.LLM.Lunyu11LearnedJoy

/-- The Analects 1.1 setting as explicit premises — a type of practitioners,
three predicates, and the two conditionals the passage supplies. -/
class LearnedJoy (State : Type) where
  /-- `Known s` — the practitioner `s` is known by others. -/
  Known : State → Prop
  /-- `Resents s` — `s` resents not being known. -/
  Resents : State → Prop
  /-- `Joy s` — `s` has the joy of study and practice. -/
  Joy : State → Prop
  /-- 学而时习之，不亦说乎 — the joy holds whether or not the practitioner is
  known, carried as the two directions of that disjunction. -/
  joy_unconditional : ∀ s : State, (Known s → Joy s) ∧ (¬ Known s → Joy s)
  /-- 人不知而不愠 — not being known carries no resentment. -/
  not_resenting : ∀ s : State, ¬ Known s → ¬ Resents s

/-- **Joy survives ignorance.** If the practitioner is not known, the joy of
practice still holds — the ignorance branch of the unconditional premise. -/
theorem joy_survives_ignorance {State : Type} [LearnedJoy State] (s : State)
    (h : ¬ LearnedJoy.Known s) : LearnedJoy.Joy s :=
  (LearnedJoy.joy_unconditional s).2 h

/-- **Joy survives recognition.** If the practitioner is known, the joy of
practice still holds — the recognition branch; being known adds nothing to
the joy. -/
theorem joy_survives_recognition {State : Type} [LearnedJoy State] (s : State)
    (h : LearnedJoy.Known s) : LearnedJoy.Joy s :=
  (LearnedJoy.joy_unconditional s).1 h

/-- **The junzi mark is one conjunction.** The joy of practice and the
not-resenting conditional hold together for every practitioner, whether or not
recognition obtains — the joy because either epistemic branch yields it, the
not-resenting clause because its antecedent stays inside it. -/
theorem junzi_mark {State : Type} [LearnedJoy State] (s : State) :
    LearnedJoy.Joy s ∧ (¬ LearnedJoy.Known s → ¬ LearnedJoy.Resents s) := by
  constructor
  · by_cases h : LearnedJoy.Known s
    · exact (LearnedJoy.joy_unconditional s).1 h
    · exact (LearnedJoy.joy_unconditional s).2 h
  · exact LearnedJoy.not_resenting s

end Gate4.LLM.Lunyu11LearnedJoy
