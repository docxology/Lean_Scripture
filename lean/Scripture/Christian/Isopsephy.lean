import Scripture.Judaic.Gematria

/-!
# Layer 1 — Greek isopsephy

Greek letters served as numerals: 27 signs, the 24 classical letters plus
three archaic ones — *stigma/digamma* ϛ (6), *koppa* ϟ (90) and *sampi* ϡ (900) —
fill units, tens and hundreds exactly.  Isopsephy sums them over a word.

Proved in general:

* `greek_place` — all 27 values follow the place-value law
  `Scripture.Judaic.Gematria.placeValue` (the Hebrew alphabet fills only the
  first 22 places);
* `isopsephy_append` — isopsephy is additive over concatenation.

Example: Ἰησοῦς, written in lower case without diacritics (ιησους), has value
888 (`iesous`).

Not modelled: accents and breathings (strip them first), upper-case letters,
and every interpretive use.

Layer: **L1** (grammars, recitation and combinatorial indices).
-/

namespace Scripture.Christian.Isopsephy

open Scripture.Judaic.Gematria

/-- The 27 numeral letters in order (lower case). -/
def greekLetters : List Char :=
  ['α', 'β', 'γ', 'δ', 'ε', 'ϛ', 'ζ', 'η', 'θ', 'ι', 'κ', 'λ', 'μ', 'ν', 'ξ', 'ο', 'π', 'ϟ', 'ρ', 'σ', 'τ', 'υ',
   'φ', 'χ', 'ψ', 'ω', 'ϡ']

def greekValues : List Nat := (List.range 27).map placeValue

/-- Index of a letter; final sigma counts as sigma. -/
def greekIndex (c : Char) : Option Nat := if c = 'ς' then some 19 else greekLetters.idxOf? c

def charValue (c : Char) : Nat := ((greekIndex c).map placeValue).getD 0

def isopsephy (w : List Char) : Nat := (w.map charValue).sum

/-- **Place value.** The 27 values are 1–9, 10–90, 100–900. -/
theorem greek_place :
    greekValues = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 200, 300, 400,
      500, 600, 700, 800, 900] := by
  decide

/-- The Hebrew values are the first 22 Greek values. -/
theorem hebrew_prefix : greekValues.take 22 = values := by decide

/-- **Additivity.** -/
theorem isopsephy_append (u v : List Char) : isopsephy (u ++ v) = isopsephy u + isopsephy v := by
  simp [isopsephy, List.map_append, List.sum_append]

/-- Ἰησοῦς (ιησους) = 888. -/
theorem iesous : isopsephy ['ι', 'η', 'σ', 'ο', 'υ', 'ς'] = 888 := by decide

end Scripture.Christian.Isopsephy
