/- gate4
id: zhongyong-1-way-invariant
tradition: chinese
debate: The opening defines nature, way and teaching as one chain — what Heaven confers is nature, following nature is the way, cultivating the way is teaching — and the way is marked by an invariance, what can be left for an instant is not the way
claimed_layer: 4
proposer: language-model (fifth iterated round; the proposer sees round 4's verdicts)
expected: accepted
anchors:
- shard: zhongyong
  ref: Zhongyong 1.1
  quote: 天命之謂性，率性之謂道，修道之謂教
-/
/-!
# Zhongyong 1 — the way's invariance

The classic's first chapter gives a three-link definitional chain —
"what Heaven confers is called nature; following nature is called the Way;
cultivating the Way is called teaching" — and then marks the Way by an
invariance: "the Way cannot be departed from for an instant; what can be
departed from is not the Way."

**Model.** The chain is a pipeline of three named constructions over states,
and the invariance is a two-sided condition on a departure predicate:

1. **The chain**: nature `⇒` way `⇒` teaching, each link a class hypothesis,
   composing forward.
2. **The invariance**: given the classic's mark — on the way nothing departs
   — the two directions follow as conditionals: on the way, nothing departs;
   and what departs was never on the way.  The reverse of the second
   conditional is NOT valid (an off-the-way state may or may not depart) —
   that overclaim is deliberately absent.
-/

namespace Gate4.LLM.Zhongyong1WayInvariant

/-- The three named things the chain connects, as explicit premises: what
Heaven confers, the following of it, and the cultivating of that. -/
class WayChain (State : Type) where
  Nature : State → Prop
  Way : State → Prop
  Teaching : State → Prop
  /-- What Heaven confers is called nature — nature is what is conferred. -/
  nature_of_conferred : ∀ s : State, Nature s
  /-- Following nature is called the Way. -/
  way_of_nature : ∀ s : State, Nature s → Way s
  /-- Cultivating the Way is called teaching. -/
  teaching_of_way : ∀ s : State, Way s → Teaching s

/-- **The chain closes forward.** Cultivating the way carries a state that
inherits nature into teaching: the three links compose. -/
theorem chain_composes {State : Type} [WayChain State] (s : State)
    (h : WayChain.Nature s) : WayChain.Teaching s :=
  WayChain.teaching_of_way s (WayChain.way_of_nature s h)

/-- **The invariant mark, first half.** Given the classic's mark — the way
admits no departure — a state on the way does not depart. -/
theorem way_never_departs {State : Type} (departs Way : State → Prop)
    (hway : ∀ s : State, Way s → ¬ departs s) (s : State) (h : Way s) :
    ¬ departs s := hway s h

/-- **The invariant mark, second half.** What departs is not the way —
the contrapositive direction the classic states as 可離非道也. -/
theorem departs_not_way {State : Type} (departs Way : State → Prop)
    (hway : ∀ s : State, Way s → ¬ departs s) (s : State) (h : departs s) :
    ¬ Way s :=
  fun _hw => absurd h (hway s _hw)

end Gate4.LLM.Zhongyong1WayInvariant
