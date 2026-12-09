/- gate4
id: shijing-1-1-ordered-delight
tradition: chinese
debate: The Guan ju stanza pairs the ospreys' answering calls with the modest and virtuous young woman and the lord's delight — pairing is symmetric and self-free, delight follows from both virtues together, and each virtue alone is an explicit failing case
claimed_layer: 4
proposer: language-model (eighth iterated round; the proposer sees round 7's verdicts)
expected: accepted
anchors:
- shard: shijing
  ref: Shijing 1.1
  quote: 关关雎鸠，在河之洲。窈窕淑女，君子好逑。
- shard: shijing
  ref: Shijing 1.5
  quote: 窈窕淑女，钟鼓乐之。
-/
/-!
# Shijing 1.1 — the ordered pairing of Guan ju

The first poem of the *Zhou nan* section, 關雎 *Guan ju*.  The opening stanza:
*关关雎鸠，在河之洲。窈窕淑女，君子好逑。* — the ospreys call *guan guan* to one
another on the islet in the river; the modest and virtuous young woman is a good
mate for the lord.  The poem returns to the same figure at its close:
*窈窕淑女，钟鼓乐之。* — the modest and virtuous young woman is delighted with
bells and drums.

**Model.** The module keeps the stanza's logical shape and no more.
`GuanJuFrame` carries a type of beings, the ospreys' `Pair` relation with its two
structural premises — paired calls answer one another, and a bird is never paired
with itself — the predicates `Modest` and `Virtuous`, the delight relation, and
three premises: the two virtues together suffice for delight, while a modest
match alone and a virtuous match alone each fail to delight.

1. **The pairing is symmetric.** `pairing_symmetric` turns a pair around.
2. **The pairing is self-free.** `pairing_self_free` rules out a being paired
   with itself — the pair is always two.
3. **The ordered pairing suffices.** `delight_of_both` applies the sufficiency
   premise — modesty and virtue together delight.
4. **Modesty alone does not suffice.** `modest_alone_insufficient` refutes the
   universal implication from modesty to delight with the frame's witness.
5. **Virtue alone does not suffice.** `virtuous_alone_insufficient` does the same
   for virtue.

The sufficiency of the two virtues together is the stanza's explicit claim; the
two failures of the single virtues are premises, not theorems about every match.
Nothing here asserts that any real pair exists, that anyone is modest or
virtuous, or that the ospreys' calls mean what the commentary says they mean —
only that the stanza's sufficiency claim composes with the two stated failures.
-/

namespace Gate4.LLM.Shijing11OrderedDelight

/-- The frame of the Guan ju stanza — the ospreys' pairing, the two virtues of
the young woman, delight, and the premises the stanza supplies. -/
class GuanJuFrame (Being : Type) where
  /-- `Pair a b` — `a` and `b` are paired, as the ospreys answer one another. -/
  Pair : Being → Being → Prop
  /-- *关关雎鸠* — the answering calls make the pair symmetric. -/
  pair_symm : ∀ a b : Being, Pair a b → Pair b a
  /-- A bird is never paired with itself; the pair is always two distinct sides. -/
  pair_irrefl : ∀ a : Being, ¬ Pair a a
  /-- 窈窕 — the young woman is modest. -/
  Modest : Being → Prop
  /-- 淑 — the young woman is virtuous. -/
  Virtuous : Being → Prop
  /-- `Delights a b` — `b` is a match that delights `a`. -/
  Delights : Being → Being → Prop
  /-- *窈窕淑女，君子好逑* — modesty and virtue together suffice for delight. -/
  modest_virtuous_suffice : ∀ a b : Being, Modest b → Virtuous b → Delights a b
  /-- Some modest match does not delight — modesty alone is not sufficient. -/
  modest_alone_fails : ∃ a b : Being, Modest b ∧ ¬ Delights a b
  /-- Some virtuous match does not delight — virtue alone is not sufficient. -/
  virtuous_alone_fails : ∃ a b : Being, Virtuous b ∧ ¬ Delights a b

/-- **The pairing is symmetric.**  A pair read from either side is the same pair
— the stanza's answering calls. -/
theorem pairing_symmetric {Being : Type} [frame : GuanJuFrame Being] (a b : Being)
    (h : frame.Pair a b) : frame.Pair b a :=
  frame.pair_symm a b h

/-- **The pairing is self-free.**  No being is paired with itself, so the pair
is always two distinct sides. -/
theorem pairing_self_free {Being : Type} [frame : GuanJuFrame Being] (a : Being) :
    ¬ frame.Pair a a :=
  frame.pair_irrefl a

/-- **The ordered pairing suffices.**  A match that is both modest and virtuous
delights — the stanza's own sufficiency claim, applied to the two virtues it
names. -/
theorem delight_of_both {Being : Type} [frame : GuanJuFrame Being] (a b : Being)
    (hm : frame.Modest b) (hv : frame.Virtuous b) : frame.Delights a b :=
  frame.modest_virtuous_suffice a b hm hv

/-- **Modesty alone does not suffice.**  The implication from modesty to delight
is not universal — the stanza's ordered pairing requires virtue as well, and the
failing case is drawn from the frame's witness. -/
theorem modest_alone_insufficient {Being : Type} [frame : GuanJuFrame Being] :
    ¬ ∀ a b : Being, frame.Modest b → frame.Delights a b := by
  intro h
  obtain ⟨a, b, hm, hno⟩ := frame.modest_alone_fails
  exact hno (h a b hm)

/-- **Virtue alone does not suffice.**  The symmetric failure for virtue — the
failing case is drawn from the frame's witness rather than assumed. -/
theorem virtuous_alone_insufficient {Being : Type} [frame : GuanJuFrame Being] :
    ¬ ∀ a b : Being, frame.Virtuous b → frame.Delights a b := by
  intro h
  obtain ⟨a, b, hv, hno⟩ := frame.virtuous_alone_fails
  exact hno (h a b hv)

end Gate4.LLM.Shijing11OrderedDelight
