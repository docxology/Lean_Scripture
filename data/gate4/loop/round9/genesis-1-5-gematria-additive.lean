/- gate4
id: genesis-1-5-gematria-additive
tradition: biblical
debate: Genesis 1:5's "one day" supplies the word echad, whose consonantal letter-values sum to thirteen; the gematria law the tradition assumes is that letter-values are additive over concatenation and invariant under letter order, so a word's value doubles when the word is repeated — arithmetic only, with no claim that the text encodes the number
claimed_layer: 4
proposer: language-model (ninth iterated round; the proposer sees rounds 1-8's verdicts — the anchor is copied from the pinned shard unit, the round 1 lesson)
expected: accepted
anchors:
- shard: oshb
  ref: Gen.1.5
  quote: י֥וֹם אֶחָֽד
-/
/-!
# Genesis 1:5 — the gematria law as letter-value arithmetic

*וַֽיְהִי־ עֶ֥רֶב וַֽיְהִי־ בֹ֖קֶר י֥וֹם אֶחָֽד* — and there was evening and there
was morning, one day.  The word translated *one*, **אחד**, is the classic
gematria case: aleph 1, chet 8, dalet 4, thirteen.  What the tradition assumes
when it reads such a number off a word is a law about the letter-value map,
which this module states and proves.

**Model.** `letterValue` gives the decimal value of the twenty-two Hebrew
consonants, with the final forms taking their standard values; `gematria` sums
the values of a consonantal word.  The module proves the two structural laws the
practice needs and computes the worked example.

1. **Additivity.**  `gematria_append`: the value of a concatenation is the sum of
   the values.  `gematria_cons` is the single-letter step.
2. **Order-independence.**  `gematria_reverse`: a word and its reverse have the
   same value, so value is a property of the multiset of letters and not of
   their order.  `gematria_replicate` gives the value of a repeated letter.
3. **The worked cases.**  `echad_value` and `echad_reverse` (both 13),
   `yom_value` (יום, 56), `gematria_double` (a doubled word has twice the value)
   and `alphabet_total` (the twenty-two consonants sum to 1495).

The module is careful about what it does *not* say: nothing here asserts that
Gen 1:5 means, encodes or was composed to yield thirteen, that gematria is an
authoritative reading, or that the pointed text's vowels carry values.  It
proves only the arithmetic law that any such reading presupposes — additivity
over concatenation and invariance under order — and the values of the words
named.
-/

namespace Gate4.LLM.Genesis15GematriaAdditive

/-- The decimal value of the twenty-two Hebrew consonants, final forms at their
standard values. -/
def letterValue : Char → Nat
  | 'א' => 1
  | 'ב' => 2
  | 'ג' => 3
  | 'ד' => 4
  | 'ה' => 5
  | 'ו' => 6
  | 'ז' => 7
  | 'ח' => 8
  | 'ט' => 9
  | 'י' => 10
  | 'ך' => 20
  | 'כ' => 20
  | 'ל' => 30
  | 'ם' => 40
  | 'מ' => 40
  | 'ן' => 50
  | 'נ' => 50
  | 'ס' => 60
  | 'ע' => 70
  | 'ף' => 80
  | 'פ' => 80
  | 'ץ' => 90
  | 'צ' => 90
  | 'ק' => 100
  | 'ר' => 200
  | 'ש' => 300
  | 'ת' => 400
  | _ => 0

/-- The gematria of a consonantal word: the sum of its letters' values. -/
def gematria (word : List Char) : Nat := (word.map letterValue).sum

/-- The empty word has value zero. -/
theorem gematria_nil : gematria [] = 0 := rfl

/-- **Single letter.**  A one-letter word is worth its letter. -/
theorem gematria_singleton (c : Char) : gematria [c] = letterValue c := by
  simp [gematria]

/-- **Additivity.**  The value of a concatenation is the sum of the values —
the law that makes gematria compositional. -/
theorem gematria_append (xs ys : List Char) :
    gematria (xs ++ ys) = gematria xs + gematria ys := by
  simp [gematria, List.map_append, List.sum_append]

/-- **The single-letter step.**  Prepending a letter adds its value. -/
theorem gematria_cons (c : Char) (xs : List Char) :
    gematria (c :: xs) = letterValue c + gematria xs := by
  simp [gematria]

/-- **Doubling the word doubles the value.**  A word written twice is worth twice
as much. -/
theorem gematria_double (xs : List Char) : gematria (xs ++ xs) = 2 * gematria xs := by
  rw [gematria_append, Nat.two_mul]

/-- **Order-independence.**  A word and its reverse have the same value: gematria
depends on the letters, not on their order. -/
theorem gematria_reverse (xs : List Char) : gematria xs.reverse = gematria xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.reverse_cons, gematria_append, ih, gematria_singleton, gematria_cons,
        Nat.add_comm]

/-- **Repeated letters.**  A letter repeated `n` times is worth `n` times its
value. -/
theorem gematria_replicate (n : Nat) (c : Char) :
    gematria (List.replicate n c) = n * letterValue c := by
  induction n with
  | zero => rw [List.replicate_zero, gematria_nil, Nat.zero_mul]
  | succ n ih =>
      rw [List.replicate_succ, gematria_cons, ih, Nat.succ_mul]
      ac_rfl

/-- **אחד — *one*.**  Aleph, chet, dalet: 1 + 8 + 4 = 13. -/
theorem echad_value : gematria ['א', 'ח', 'ד'] = 13 := by decide

/-- **The reverse of אחד.**  Dalet, chet, aleph still sums to 13 — the worked
instance of `gematria_reverse`. -/
theorem echad_reverse : gematria ['ד', 'ח', 'א'] = 13 := by decide

/-- **יום — *day*.**  Yod, vav, final mem: 10 + 6 + 40 = 56. -/
theorem yom_value : gematria ['י', 'ו', 'ם'] = 56 := by decide

/-- The twenty-two Hebrew consonants in order. -/
def allConsonants : List Char :=
  ['א', 'ב', 'ג', 'ד', 'ה', 'ו', 'ז', 'ח', 'ט', 'י', 'כ', 'ל', 'מ', 'נ', 'ס',
   'ע', 'פ', 'צ', 'ק', 'ר', 'ש', 'ת']

/-- **The alphabet's total.**  The twenty-two consonants sum to 1495 — the fixed
total that makes a word's value comparable across words. -/
theorem alphabet_total : (allConsonants.map letterValue).sum = 1495 := by decide

end Gate4.LLM.Genesis15GematriaAdditive
