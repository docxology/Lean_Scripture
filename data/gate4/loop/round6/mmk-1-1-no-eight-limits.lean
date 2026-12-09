/- gate4
id: mmk-1-1-no-eight-limits
tradition: buddhist
debate: MMK 1.1 denies arising in four ways — from self, from another, from both, without cause — and the middle way's eightfold negation denies cessation, arising, annihilation and permanence on both sides of a conditioning relation, composed here into one conjunction
claimed_layer: 4
proposer: language-model (sixth iterated round; the proposer sees round 5's verdicts)
expected: accepted
anchors:
- shard: mmk
  ref: MMK 1.1
  quote: utpannā jātu vidyante bhāvāḥ kva cana ke cana
-/
/-!
# MMK 1.1 — the eight negations as one conjunction

The opening verse: *na svato nāpi parato na dvābhyāṃ nāpy ahetutaḥ /
utpannā jātu vidyante bhāvāḥ kva cana ke cana* — entities are never found to
arise, not from themselves, not from another, not from both, not without a
cause.  The verse's fourfold denial of arising is read by the tradition
together with the eightfold negation — no cessation, no arising, no
annihilation, no permanence, each denied on both sides of the conditioned
relation.

**Model.** The module formalizes the verse's logical shape, not a metaphysical
thesis.  `OverCond` carries a type of states, a conditioning relation `cond`,
four mark predicates, and the four paired denials as explicit hypotheses.

1. **Four marks denied.** `no_cessation`, `no_arising`, `no_annihilation` and
   `no_permanence` each say that neither state standing in `cond` carries the
   mark — two conjuncts per premise, eight in all.
2. **One conjunction.** `eight_negations` collects the four paired denials
   into the single eight-conjunct proposition.
3. **Regrouped and extracted.** `two_sided_pairs` regroups the same eight
   conjuncts state by state, and `no_arising_at_all` extracts the verse's own
   denial of arising as a corollary.

Nothing here asserts that conditioned states in fact lack these marks; the
hypotheses are the tradition's negations taken as premises, and the kernel
certifies only that they compose as one conjunction.  The anchor records the
verse's own wording, and the module does not use it to claim that entities are
or are not produced.
-/

namespace Gate4.LLM.Mmk11NoEightLimits

/-- The conditioning frame of the opening verse — states, a relation of
conditioning, four marks, and the four two-sided negations as premises. -/
class OverCond (State : Type) where
  /-- `cond s t` — `t` stands as a condition for `s`. -/
  cond : State → State → Prop
  /-- `Ceases s` — `s` ceases. -/
  Ceases : State → Prop
  /-- `Arises s` — `s` arises. -/
  Arises : State → Prop
  /-- `Annihilated s` — `s` is annihilated. -/
  Annihilated : State → Prop
  /-- `Permanent s` — `s` is permanent. -/
  Permanent : State → Prop
  /-- No cessation on either side of a conditioned pair. -/
  no_cessation : ∀ s t : State, cond s t → ¬ Ceases s ∧ ¬ Ceases t
  /-- No arising on either side of a conditioned pair. -/
  no_arising : ∀ s t : State, cond s t → ¬ Arises s ∧ ¬ Arises t
  /-- No annihilation on either side of a conditioned pair. -/
  no_annihilation : ∀ s t : State, cond s t → ¬ Annihilated s ∧ ¬ Annihilated t
  /-- No permanence on either side of a conditioned pair. -/
  no_permanence : ∀ s t : State, cond s t → ¬ Permanent s ∧ ¬ Permanent t

/-- **The eight negations are one conjunction.** For states standing in the
conditioning relation, the four marks are denied of both — the eight conjuncts
of the four paired premises collected into one proposition. -/
theorem eight_negations {State : Type} [OverCond State] (s t : State)
    (h : OverCond.cond s t) :
    (¬ OverCond.Ceases s ∧ ¬ OverCond.Ceases t) ∧
      (¬ OverCond.Arises s ∧ ¬ OverCond.Arises t) ∧
      (¬ OverCond.Annihilated s ∧ ¬ OverCond.Annihilated t) ∧
      (¬ OverCond.Permanent s ∧ ¬ OverCond.Permanent t) :=
  ⟨OverCond.no_cessation s t h,
    ⟨OverCond.no_arising s t h,
      ⟨OverCond.no_annihilation s t h, OverCond.no_permanence s t h⟩⟩⟩

/-- **The same conjunction regrouped by side.** Neither side of the
conditioned pair carries any of the four marks — the eight negations read
state by state rather than mark by mark. -/
theorem two_sided_pairs {State : Type} [OverCond State] (s t : State)
    (h : OverCond.cond s t) :
    (¬ OverCond.Ceases s ∧ ¬ OverCond.Arises s ∧
        ¬ OverCond.Annihilated s ∧ ¬ OverCond.Permanent s) ∧
      (¬ OverCond.Ceases t ∧ ¬ OverCond.Arises t ∧
        ¬ OverCond.Annihilated t ∧ ¬ OverCond.Permanent t) := by
  have hc := OverCond.no_cessation s t h
  have ha := OverCond.no_arising s t h
  have hn := OverCond.no_annihilation s t h
  have hp := OverCond.no_permanence s t h
  exact ⟨⟨hc.1, ⟨ha.1, ⟨hn.1, hp.1⟩⟩⟩, ⟨hc.2, ⟨ha.2, ⟨hn.2, hp.2⟩⟩⟩⟩

/-- **No arising at all.** The verse's own denial, read two-sidedly — of two
states standing in the conditioning relation, neither arises. -/
theorem no_arising_at_all {State : Type} [OverCond State] (s t : State)
    (h : OverCond.cond s t) : ¬ (OverCond.Arises s ∨ OverCond.Arises t) := by
  intro h'
  rcases h' with hs | ht
  · exact (OverCond.no_arising s t h).1 hs
  · exact (OverCond.no_arising s t h).2 ht

end Gate4.LLM.Mmk11NoEightLimits
