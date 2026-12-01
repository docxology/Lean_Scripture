/-!
# Layer 1 — Gematria and Atbash

The 22 letters of the Hebrew alphabet double as numerals: units 1–9, tens
10–90, hundreds 100–400 (*mispar hechrachi*).  The five final forms (ך ם ן ף ץ)
count as their ordinary letters, or 500–900 in the *mispar gadol*.  *Atbash*
exchanges the first letter with the last, the second with the second-last,
and so on; Jeremiah uses it to write Babylon (בבל) as Sheshach (ששך) in
Jer 25:26 and 51:41, and the Chaldeans (כשדים) as Lev-qamai (לב קמי) in Jer 51:1.

Proved in general:

* `value_place` — the 22 values follow one place-value law,
  `value i = 10^(i/9) · (i mod 9 + 1)` (`placeValue`, shared with the Arabic abjad
  and Greek isopsephy modules);
* `hechrachi_append` — gematria is additive over concatenation;
* `atbash_index_invol` and `atbash_atbash` — Atbash is an involution on the
  alphabet and, on words, returns the word with final forms normalized;
* `values_nodup` — no two letters share a value.

Examples (by `decide`): אחד (one) and אהבה (love) are both 13; יהוה is 26;
אליעזר is 318, the number of Abraham's servants in Gen 14:14, as the Talmud
(Nedarim 32a) observes; Atbash maps ששך to בבל and לבקמי to כשדימ (= כשדים).

Not modelled: niqqud and cantillation (ignored, value 0), the other
gematria methods (*mispar katan*, *kolel*, …) and any claim about meaning.

Layer: **L1** (grammars, recitation and combinatorial indices).
-/

namespace Scripture.Judaic.Gematria

/-- The place-value law of alphabetic numerals: units, tens, hundreds. -/
def placeValue (i : Nat) : Nat := 10 ^ (i / 9) * (i % 9 + 1)

/-- The 22 letters in alphabetical order. -/
def alefBet : List Char :=
  ['א', 'ב', 'ג', 'ד', 'ה', 'ו', 'ז', 'ח', 'ט', 'י', 'כ', 'ל', 'מ', 'נ', 'ס', 'ע', 'פ', 'צ', 'ק', 'ר', 'ש', 'ת']

/-- The standard values, 1 … 400. -/
def values : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 200, 300, 400]

def value (i : Nat) : Nat := values.getD i 0

/-- Alphabet index of a letter; final forms map to their ordinary letter. -/
def letterIndex : Char → Option Nat
  | 'א' => some 0 | 'ב' => some 1 | 'ג' => some 2 | 'ד' => some 3 | 'ה' => some 4 | 'ו' => some 5
  | 'ז' => some 6 | 'ח' => some 7 | 'ט' => some 8 | 'י' => some 9 | 'כ' => some 10 | 'ך' => some 10
  | 'ל' => some 11 | 'מ' => some 12 | 'ם' => some 12 | 'נ' => some 13 | 'ן' => some 13
  | 'ס' => some 14 | 'ע' => some 15 | 'פ' => some 16 | 'ף' => some 16 | 'צ' => some 17
  | 'ץ' => some 17 | 'ק' => some 18 | 'ר' => some 19 | 'ש' => some 20 | 'ת' => some 21
  | _ => none

/-- *Mispar hechrachi* of one character (non-letters, niqqud and marks count 0). -/
def charValue (c : Char) : Nat := ((letterIndex c).map value).getD 0

/-- *Mispar hechrachi* of a word. -/
def hechrachi (w : List Char) : Nat := (w.map charValue).sum

/-- *Mispar gadol* of one character: final forms 500 (ך) … 900 (ץ). -/
def gadolChar (c : Char) : Nat :=
  if c = 'ך' then 500 else if c = 'ם' then 600 else if c = 'ן' then 700
  else if c = 'ף' then 800 else if c = 'ץ' then 900 else charValue c

def gadol (w : List Char) : Nat := (w.map gadolChar).sum

/-- **Place value.** The 22 values follow one law. -/
theorem value_place : ∀ i, i < 22 → value i = placeValue i := by decide

/-- No two letters share a value. -/
theorem values_nodup : values.Nodup := by decide

/-- **Additivity.** -/
theorem hechrachi_append (u v : List Char) : hechrachi (u ++ v) = hechrachi u + hechrachi v := by
  simp [hechrachi, List.map_append, List.sum_append]

theorem gadol_append (u v : List Char) : gadol (u ++ v) = gadol u + gadol v := by
  simp [gadol, List.map_append, List.sum_append]

/-! ## Atbash -/

/-- Atbash on alphabet indices. -/
def atbashIndex (i : Nat) : Nat := 21 - i

theorem atbash_index_invol (i : Nat) (h : i < 22) : atbashIndex (atbashIndex i) = i := by
  unfold atbashIndex; omega

/-- The letter with a given index. -/
def letter (i : Nat) : Char := alefBet.getD i ' '

/-- Atbash on a character; non-letters are fixed. -/
def atbashChar (c : Char) : Char :=
  match letterIndex c with
  | some i => letter (atbashIndex i)
  | none => c

/-- Final forms replaced by ordinary letters; other characters fixed. -/
def normFinal (c : Char) : Char :=
  match letterIndex c with
  | some i => letter i
  | none => c

theorem letterIndex_letter : ∀ i, i < 22 → letterIndex (letter i) = some i := by decide

theorem letterIndex_lt (c : Char) (i : Nat) (h : letterIndex c = some i) : i < 22 := by
  unfold letterIndex at h
  split at h <;> (try cases h) <;> decide

/-- **Atbash is an involution** (up to final forms), on every character. -/
theorem atbash_atbash (c : Char) : atbashChar (atbashChar c) = normFinal c := by
  unfold atbashChar normFinal
  cases h : letterIndex c with
  | none => simp only [h]
  | some i =>
    have hi := letterIndex_lt c i h
    have hj : atbashIndex i < 22 := by unfold atbashIndex; omega
    simp only [letterIndex_letter _ hj, atbash_index_invol i hi]

/-- Atbash on words. -/
def atbash (w : List Char) : List Char := w.map atbashChar

/-- **Atbash is an involution on words**, up to final forms. -/
theorem atbash_atbash_word (w : List Char) : atbash (atbash w) = w.map normFinal := by
  unfold atbash; rw [List.map_map]; apply List.map_congr_left; intro c _; exact atbash_atbash c

/-! ## Examples -/

/-- אחד (one) = אהבה (love) = 13; יהוה = 26; אליעזר = 318 (Gen 14:14, Nedarim 32a). -/
theorem gematria_examples :
    hechrachi ['א', 'ח', 'ד'] = 13 ∧ hechrachi ['א', 'ה', 'ב', 'ה'] = 13 ∧
    hechrachi ['י', 'ה', 'ו', 'ה'] = 26 ∧ hechrachi ['א', 'ל', 'י', 'ע', 'ז', 'ר'] = 318 := by
  decide

/-- שלום: 376 in the standard reckoning, 936 in the *mispar gadol* (final mem = 600). -/
theorem shalom : hechrachi ['ש', 'ל', 'ו', 'ם'] = 376 ∧ gadol ['ש', 'ל', 'ו', 'ם'] = 936 := by decide

/-- Jer 25:26 and 51:41: Sheshach (ששך) is Babylon (בבל); Jer 51:1: Lev-qamai (לבקמי)
is the Chaldeans (כשדים, final mem normalized). -/
theorem jeremiah_atbash :
    atbash ['ש', 'ש', 'ך'] = ['ב', 'ב', 'ל'] ∧
    atbash ['ל', 'ב', 'ק', 'מ', 'י'] = ['כ', 'ש', 'ד', 'י', 'מ'] ∧
    atbash ['ב', 'ב', 'ל'] = ['ש', 'ש', 'כ'] := by
  decide

end Scripture.Judaic.Gematria
