import Scripture.Judaic.Gematria

/-!
# Layer 1 — Abjad numerals

The 28 Arabic letters, taken in the old Semitic order (*abjad hawwaz ḥuṭṭī …*),
are numerals: 1–9, 10–90, 100–900 and 1000.  Its first 22 letters are the
22 letters of the Hebrew alphabet in the same order, with the same values;
the six added letters (ث خ ذ ض ظ غ) carry 500–1000.

Proved in general:

* `abjad_place` — the 28 values follow the place-value law of
  `Scripture.Judaic.Gematria.placeValue` (with 1000 for the 28th letter);
* `abjad_hebrew` — the first 22 abjad values are exactly the 22 Hebrew values;
* `abjadValue_append` — the abjad value of a text is additive.

Example: the *basmala* (بسم الله الرحمن الرحيم), written without vowel signs,
has value 786 (`basmala`).

Not modelled: the Maghribi order, vowel signs and hamza seats beyond alif,
*tāʾ marbūṭa*, and every interpretive use of the numbers.

Layer: **L1** (grammars, recitation and combinatorial indices).
-/

namespace Scripture.Islamic.Abjad

open Scripture.Judaic.Gematria

/-- The 28 letters in abjad order. -/
def abjadLetters : List Char :=
  ['ا', 'ب', 'ج', 'د', 'ه', 'و', 'ز', 'ح', 'ط', 'ي', 'ك', 'ل', 'م', 'ن', 'س', 'ع', 'ف', 'ص', 'ق', 'ر',
   'ش', 'ت', 'ث', 'خ', 'ذ', 'ض', 'ظ', 'غ']

/-- Values in abjad order. -/
def abjadValues : List Nat :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 200, 300, 400, 500, 600, 700, 800,
   900, 1000]

/-- Index of a letter; alif with hamza or madda counts as alif. -/
def abjadIndex (c : Char) : Option Nat :=
  if c = 'أ' ∨ c = 'إ' ∨ c = 'آ' ∨ c = 'ٱ' then some 0 else abjadLetters.idxOf? c

/-- Abjad value of one character (other characters, spaces and marks: 0). -/
def charValue (c : Char) : Nat := ((abjadIndex c).map (abjadValues.getD · 0)).getD 0

/-- Abjad value of a text. -/
def abjadValue (w : List Char) : Nat := (w.map charValue).sum

/-- **Place value.** -/
theorem abjad_place : ∀ i, i < 27 → abjadValues.getD i 0 = placeValue i := by decide

theorem abjad_thousand : abjadValues.getD 27 0 = 1000 := by decide

/-- **The Hebrew alignment.** The first 22 abjad values are the 22 Hebrew values. -/
theorem abjad_hebrew : abjadValues.take 22 = values := by decide

/-- **Additivity.** -/
theorem abjadValue_append (u v : List Char) : abjadValue (u ++ v) = abjadValue u + abjadValue v := by
  simp [abjadValue, List.map_append, List.sum_append]

/-- The *basmala*, unvocalized, has abjad value 786. -/
theorem basmala : abjadValue "بسم الله الرحمن الرحيم".toList = 786 := by decide

end Scripture.Islamic.Abjad
