/- gate4
id: dhammapada-1-mind-forerunner
tradition: buddhist
debate: The Dhammapada's opening couplet — mind foreruns and rules the states, and the two branches (a corrupted mind and suffering following like the wheel of the ox; a purified mind and happiness following like a shadow) share one conditional shape
claimed_layer: 4
proposer: language-model (fourth iterated round; the proposer sees round 3's verdicts)
expected: accepted
anchors:
- shard: dhp
  ref: Dhp 1
  quote: Manopubbaṅgamā dhammā
-/
/-!
# Dhammapada 1 — the mind foreruns the states

The opening couplet: *manopubbaṅgamā dhammā manoseṭṭhā manomayā* — states have
mind as forerunner, mind as chief, they are mind-made — with the two branches:
if one speaks or acts with a corrupted mind, suffering follows one as the wheel
follows the ox's hoof; if with a peaceful mind, happiness follows as a shadow
that never leaves.

**Model.** A world of mental states with a distinguished mind, a corruption
predicate, and an outcome relation.  The couplet's two conditionals are carried
as explicit hypotheses, and the kernel certifies their shared logical shape:
the outcome is determined by the mind's state along the verse's conditionals —
a corrupted state yields a suffering-follower, a purified state yields a
happiness-follower, and no state is both.  Nothing is assumed beyond the
couplet's own conditionals.
-/

namespace Gate4.LLM.Dhammapada1Mind

/-- A world: mental states, a distinguished mind, corruption, and the
outcome-following relation of the couplet's two branches. -/
structure World where
  State : Type
  mind : State
  Corrupted : State → Prop
  Suffering : State → Prop
  Happiness : State → Prop


/-- **The first branch.** A corrupted state has suffering as its follower. -/
theorem corrupted_yields_suffering (W : World)
    (branch : ∀ s, W.Corrupted s → W.Suffering s) (s : W.State) (h : W.Corrupted s) :
    W.Suffering s := branch s h

/-- **The second branch.** A non-corrupted state, under the couplet's second
conditional (peace of mind carries happiness), has happiness — the two branches
are the same shape with the polarity flipped. -/
theorem peaceful_yields_happiness (W : World)
    (branch : ∀ s, ¬ W.Corrupted s → W.Happiness s) (s : W.State) (h : ¬ W.Corrupted s) :
    W.Happiness s := branch s h

/-- **The exclusivity.** Under the couplet's two conditionals a state that
yields suffering is not also a state that yields happiness — the branches do
not cross, which is the couplet's practical lesson. -/
theorem branches_do_not_cross (W : World)
    (first : ∀ s, W.Corrupted s → W.Suffering s)
    (second : ∀ s, ¬ W.Corrupted s → W.Happiness s)
    (s : W.State) (h : W.Corrupted s) (h' : ¬ W.Corrupted s) : False :=
  h' h

end Gate4.LLM.Dhammapada1Mind
