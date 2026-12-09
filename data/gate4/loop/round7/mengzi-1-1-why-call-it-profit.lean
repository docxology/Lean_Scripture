/- gate4
id: mengzi-1-1-why-call-it-profit
tradition: chinese
debate: Mencius 1.1 opens with the king asking what will profit his state and Mencius redirecting him to benevolence and righteousness — the pair is sufficient for order while profit alone is not, and the insufficiency is kept as an explicit counterexample premise rather than proved from the text
claimed_layer: 4
proposer: language-model (seventh iterated round; the proposer sees round 6's verdicts)
expected: accepted
anchors:
- shard: mengzi
  ref: Mengzi 1.1
  quote: 王曰：「叟不遠千里而來，亦將有以利吾國乎？」
- shard: mengzi
  ref: Mengzi 1.2
  quote: 王何必曰利？亦有仁義而已矣。
-/
/-!
# Mengzi 1.1 — why call it profit?

The opening of the *Liang Hui Wang* book.  The king greets Mencius:
*王曰：「叟不遠千里而來，亦將有以利吾國乎？」* — "Venerable sir, you have not
counted a thousand *li* distant as far, and have come here; will you also have
something to profit my state?"  Mencius answers: *王何必曰利？亦有仁義而已矣。*
— "Why must the king say profit?  There is benevolence and righteousness, and
that is all."  He then draws the consequence of the opposite course:
*上下交征利而國危矣* — when superiors and inferiors seize profit from one
another, the state is in danger; and he closes with *未有仁而遺其親者也，
未有義而後其君者也* — there is no benevolent person who abandons his parents,
no righteous person who puts his ruler last.

**Model.** The module keeps the passage's logical shape and no more.
`ProfitFrame` carries a type of policies, the predicates `Profit`,
`Benevolence`, `Righteousness` and `Order`, and three premises: benevolence and
righteousness together suffice for order; some profit-seeking policy fails to
order the state; and some profit-seeking policy is not jointly benevolent and
righteous.

1. **The redirection is sufficient.** `redirection_sufficient` applies the
   sufficiency premise — a benevolent and righteous policy orders the state.
2. **Profit alone is insufficient.** `profit_alone_insufficient` derives the
   failure of the implication from profit to order from the counterexample the
   passage supplies in the danger of competing for profit.
3. **Profit yields no virtue.** `profit_does_not_yield_virtue` draws the
   exclusion out of the third premise — profit alone does not entail the
   conjunction of benevolence and righteousness.

The sufficiency of benevolence and righteousness is the text's explicit claim;
the failure of profit alone is a premise, not a theorem about all economies.
Nothing here asserts that a real state is ordered, that any policy is in fact
benevolent, or that profit-seeking always fails — only that the passage's
sufficiency claim composes with the stated insufficiency.
-/

namespace Gate4.LLM.Mengzi11WhyCallItProfit

/-- The frame of Mencius 1.1 — policies, four predicates, and the three
premises the passage supplies about them. -/
class ProfitFrame (Policy : Type) where
  /-- `Profit p` — `p` is a policy pursued for profit. -/
  Profit : Policy → Prop
  /-- `Benevolence p` — `p` is a benevolent policy. -/
  Benevolence : Policy → Prop
  /-- `Righteousness p` — `p` is a righteous policy. -/
  Righteousness : Policy → Prop
  /-- `Order p` — `p` orders the state. -/
  Order : Policy → Prop
  /-- *亦有仁義而已矣* — benevolence and righteousness together suffice for
  order. -/
  benevolence_righteousness_suffice :
    ∀ p : Policy, Benevolence p → Righteousness p → Order p
  /-- *上下交征利而國危矣* — some profit-seeking policy does not order the
  state, the failing case the passage supplies. -/
  profit_without_order : ∃ p : Policy, Profit p ∧ ¬ Order p
  /-- *王何必曰利* — some profit-seeking policy is not jointly benevolent and
  righteous, the counterexample the redirection presupposes. -/
  profit_without_both : ∃ p : Policy, Profit p ∧ ¬ (Benevolence p ∧ Righteousness p)

/-- **The redirection is sufficient.** A policy that is benevolent and
righteous orders the state — the passage's own sufficiency claim, applied to
the two virtues it names. -/
theorem redirection_sufficient {Policy : Type} [ProfitFrame Policy] (p : Policy)
    (hb : ProfitFrame.Benevolence p) (hr : ProfitFrame.Righteousness p) :
    ProfitFrame.Order p :=
  ProfitFrame.benevolence_righteousness_suffice p hb hr

/-- **Profit alone is insufficient.** The implication from profit to order is
not universal — the danger of superiors and inferiors seizing profit from one
another supplies the failing case, and that failure is drawn from the class's
counterexample premise. -/
theorem profit_alone_insufficient {Policy : Type} [ProfitFrame Policy] :
    ¬ ∀ p : Policy, ProfitFrame.Profit p → ProfitFrame.Order p := by
  intro h
  obtain ⟨p, hp, hno⟩ := ProfitFrame.profit_without_order (Policy := Policy)
  exact hno (h p hp)

/-- **Profit yields no virtue.** From a profit-seeking policy alone one cannot
conclude benevolence and righteousness together — the counterexample premise
refutes the universal implication. -/
theorem profit_does_not_yield_virtue {Policy : Type} [ProfitFrame Policy] :
    ¬ ∀ p : Policy, ProfitFrame.Profit p →
      (ProfitFrame.Benevolence p ∧ ProfitFrame.Righteousness p) := by
  intro h
  obtain ⟨p, hp, hnp⟩ := ProfitFrame.profit_without_both (Policy := Policy)
  exact hnp (h p hp)

end Gate4.LLM.Mengzi11WhyCallItProfit
