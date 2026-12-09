/- gate4
id: itivuttaka-1-1-abandoning-greed
tradition: buddhist
debate: The first Itivuttaka sutta names the abandonment of greed as the one thing to be given up — its verse grounds that abandonment in full understanding, so the sutta's claim is an entailment from understanding to the absence of greed, certified here with its contrapositive and its persistence
claimed_layer: 4
proposer: language-model (seventh iterated round; the proposer sees round 6's verdicts)
expected: accepted
anchors:
- shard: itivuttaka
  ref: Iti 1:2
  quote: Lobhaṁ, bhikkhave, ekadhammaṁ pajahatha
- shard: itivuttaka
  ref: Iti 1:3
  quote: Taṁ lobhaṁ sammadaññāya,
- shard: itivuttaka
  ref: Iti 1:3
  quote: Pahāya na punāyanti
-/
/-!
# Itivuttaka 1.1 — greed abandoned through understanding

The opening sutta of the Itivuttaka, the *Lobhasutta*.  The prose sets out the
one thing to be given up: *Ekadhammaṁ, bhikkhave, pajahatha; ahaṁ vo pāṭibhogo
anāgāmitāya. Katamaṁ ekadhammaṁ? Lobhaṁ, bhikkhave, ekadhammaṁ pajahatha* —
abandon one thing, monks, and I will vouch for your non-return; that one thing
is greed.  The verse then gives the ground of the abandonment:

> *Yena lobhena luddhāse, sattā gacchanti duggatiṁ;*
> *Taṁ lobhaṁ sammadaññāya, pajahanti vipassino;*
> *Pahāya na punāyanti, imaṁ lokaṁ kudācanan”ti.*

By whatever greed beings possessed go to a bad destination; having fully
understood that greed, the insight-seers abandon it; having abandoned it they
do not return to this world again.

**Model.** The module keeps the verse's logical shape and nothing more.
`GreedFrame` carries a type of states, a `Greed` predicate, an
`Understanding` predicate, a step relation, and two premises: understanding
entails the absence of greed, and understanding carries forward along a step.

1. **Understanding entails abandonment.** `greedless_after_understanding` is
   the premise applied — a state that understands greed has no greed.
2. **The contrapositive.** `greed_excludes_understanding` turns the same
   premise around — greed present means understanding absent.
3. **Persistence as an invariant.** `understanding_invariant` lifts the
   persistence premise along the reflexive-transitive closure of the step
   relation, and `greed_absent_invariant` reads greed's absence off it at
   every reachable state.

The sutta asserts the entailment of abandonment from understanding; the module
certifies that entailment, its contrapositive, and its persistence along a
chain of steps taken as premise.  It does not assert that anyone in fact
understands or abandons greed, and it takes no position on the destinations
the verse names.
-/

namespace Gate4.LLM.Iti11AbandoningGreed

/-- The frame of the Lobhasutta's verse — states, the greed and understanding
predicates, a step relation, and the two conditionals the verse supplies. -/
class GreedFrame (State : Type) where
  /-- `Greed s` — `s` is possessed by greed. -/
  Greed : State → Prop
  /-- `Understanding s` — `s` has fully understood greed. -/
  Understanding : State → Prop
  /-- `Step s t` — `t` is the next state after `s`. -/
  Step : State → State → Prop
  /-- *Taṁ lobhaṁ sammadaññāya, pajahanti vipassino* — a state that has
  understood greed is not a state in which greed is present. -/
  understanding_abandons : ∀ s : State, Understanding s → ¬ Greed s
  /-- *Pahāya na punāyanti* — understanding, once held, carries forward along
  a step. -/
  understanding_persists : ∀ s t : State, Step s t → Understanding s → Understanding t

/-- The reflexive-transitive closure of a step relation, kept as an inductive
so that persistence can be lifted along arbitrary finite chains. -/
inductive Reaches {State : Type} (Step : State → State → Prop) : State → State → Prop where
  /-- Every state reaches itself. -/
  | refl (s : State) : Reaches Step s s
  /-- A chain extended by one step. -/
  | tail {s t u : State} : Reaches Step s t → Step t u → Reaches Step s u

/-- **Greedless after understanding.** A state that has fully understood greed
is one in which greed is not present — the verse's own entailment, carried as
the class premise and applied. -/
theorem greedless_after_understanding {State : Type} [GreedFrame State] (s : State)
    (h : GreedFrame.Understanding s) : ¬ GreedFrame.Greed s :=
  GreedFrame.understanding_abandons s h

/-- **Greed present excludes understanding.** The contrapositive of the verse's
entailment — where greed is, the understanding that abandons it is not. -/
theorem greed_excludes_understanding {State : Type} [GreedFrame State] (s : State)
    (h : GreedFrame.Greed s) : ¬ GreedFrame.Understanding s :=
  fun hu => GreedFrame.understanding_abandons s hu h

/-- **Understanding is invariant along steps.** Once understanding is held, it
holds at every state reachable from it by the step relation — the persistence
premise lifted along the chain by induction. -/
theorem understanding_invariant {State : Type} [GreedFrame State] (s t : State)
    (hr : Reaches GreedFrame.Step s t) (hu : GreedFrame.Understanding s) :
    GreedFrame.Understanding t := by
  induction hr with
  | refl => exact hu
  | tail _ hstep ih => exact GreedFrame.understanding_persists _ _ hstep ih

/-- **Greed stays absent as an invariant.** From a state that understands
greed, greed is absent at every state reachable by the step relation — the
verse's abandonment held as an invariant, not a single moment. -/
theorem greed_absent_invariant {State : Type} [GreedFrame State] (s t : State)
    (hr : Reaches GreedFrame.Step s t) (hu : GreedFrame.Understanding s) :
    ¬ GreedFrame.Greed t :=
  GreedFrame.understanding_abandons t (understanding_invariant s t hr hu)

end Gate4.LLM.Iti11AbandoningGreed
