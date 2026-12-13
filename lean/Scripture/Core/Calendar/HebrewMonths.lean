import Scripture.Judaic.Calendar

/-!
# Layer 1 — Hebrew month lengths: the year types and their month patterns

`Judaic/Calendar.lean` fixes the *year* lengths of the Hillel II calendar
(353–355 for a common year, 383–385 for a leap year) from the molad and the
four deḥiyyot.  This module fills in the *months* inside the year.  In the
fixed calendar the month lengths are not decided month by month: once the year
length is known the whole pattern is fixed, and only two months carry the
adjustment that separates the three year qualities —

* a **deficient** year (ḥaser, 353 or 383 days) has Heshvan 29 and Kislev 29;
* a **regular** year (kesidrah, 354 or 384 days) has Heshvan 29 and Kislev 30;
* a **complete** year (shalem, 355 or 385 days) has Heshvan 30 and Kislev 30;

and a leap year carries 13 months, Adar I (30 days) followed by Adar II (29),
while a common year carries 12.  The year type is the *keviah*: the
two-variable pair (weekday of Rosh Hashanah, year length) of
`Judaic/Calendar.lean`.

Proved for **every** year (no enumeration of years):

* `monthLengths_sum` — the month lengths sum to the year length, one case for
  each of the six year lengths (`monthPattern_sum`);
* `monthLengths_determined` — the month-length sequence is determined by the
  year type, and in fact by the year length alone (`monthLengths_by_length`);
* `monthLengths_sizes` — every month is 29 or 30 days;
* `monthLengths_count` — a common year has 12 months, a leap year 13;
* `yearType_keviah` — the year type is one of the 14 classical keviyot;
* `pattern_examples` lists the six month patterns, and `anchor_complete_5785`
  checks the complete year AM 5785 against the fixed calendar.

The pattern is a *total* function of the year length — outside the six year
lengths it falls back to the regular common-year pattern — so no partial
function and no division is involved.

Layer: **L1** (rule systems over a liturgical calendar).
-/

namespace Scripture.Core.Calendar.HebrewMonths

open Scripture.Judaic.Calendar

/-! ## The year type and the month pattern -/

/-- The year type of year `j` (the year beginning at `rosh j`): its *keviah*,
the two-variable pair (weekday of Rosh Hashanah, year length). -/
def yearType (j : Nat) : Nat × Nat := (rosh j % 7, yearLength j)

/-- The month-length pattern of a year of length `L`: Tishri 30, then the two
adjustable months Heshvan and Kislev, then the fixed months (Tevet 29, Shevat
30, Adar 29, Nisan 30, Iyyar 29, Sivan 30, Tammuz 29, Av 30, Elul 29).  A leap
year (length at least 383) carries 13 months, Adar I (30) followed by Adar II
(29); a common year carries 12.  Heshvan and Kislev are 29 and 29 in a
deficient year (353, 383), 29 and 30 in a regular year (354, 384), and 30 and
30 in a complete year (355, 385).  Total on every `L`: outside the six year
lengths the pattern is the regular common-year one. -/
def monthPattern (L : Nat) : List Nat :=
  let h := if L = 355 ∨ L = 385 then 30 else 29
  let k := if L = 353 ∨ L = 383 then 29 else 30
  if 383 ≤ L then
    [30, h, k, 29, 30, 30, 29, 30, 29, 30, 29, 30, 29]
  else
    [30, h, k, 29, 30, 29, 30, 29, 30, 29, 30, 29]

/-- The month lengths of year `j`, read off its year type. -/
def monthLengths (j : Nat) : List Nat := monthPattern (yearType j).2

/-- The pattern depends on the year only through its length. -/
theorem monthLengths_eq (j : Nat) : monthLengths j = monthPattern (yearLength j) := rfl

/-! ## The month lengths sum to the year length -/

/-- **One case per year type.** The pattern of any of the six year lengths sums
to that length. -/
theorem monthPattern_sum (L : Nat)
    (hL : L = 353 ∨ L = 354 ∨ L = 355 ∨ L = 383 ∨ L = 384 ∨ L = 385) :
    (monthPattern L).sum = L := by
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Every year length is one of the six. -/
theorem yearLength_cases (j : Nat) :
    yearLength j = 353 ∨ yearLength j = 354 ∨ yearLength j = 355 ∨
    yearLength j = 383 ∨ yearLength j = 384 ∨ yearLength j = 385 := by
  obtain ⟨⟨hc, hl⟩, -⟩ := yearLength_mem j
  cases hj : LeapJ j
  · have h := hc hj
    rcases h with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h
  · have h := hl hj
    rcases h with h | h | h
    · right; right; right; left; exact h
    · right; right; right; right; left; exact h
    · right; right; right; right; right; exact h

/-- **The months fill the year.** The month lengths of every year sum to its
length. -/
theorem monthLengths_sum (j : Nat) : (monthLengths j).sum = yearLength j := by
  rw [monthLengths_eq]
  exact monthPattern_sum (yearLength j) (yearLength_cases j)

/-! ## Determined by the year type -/

/-- The pattern depends on the year length alone, not on the weekday of Rosh
Hashanah. -/
theorem monthLengths_by_length (j₁ j₂ : Nat) (h : yearLength j₁ = yearLength j₂) :
    monthLengths j₁ = monthLengths j₂ := by
  rw [monthLengths_eq, monthLengths_eq, h]

/-- **Determined by the year type.** Two years with the same keviah have the
same month-length sequence. -/
theorem monthLengths_determined (j₁ j₂ : Nat) (h : yearType j₁ = yearType j₂) :
    monthLengths j₁ = monthLengths j₂ := by
  apply monthLengths_by_length
  have h2 : (yearType j₁).2 = (yearType j₂).2 := congrArg Prod.snd h
  simpa [yearType] using h2

/-! ## Sizes, counts and the keviah -/

/-- Every month is 29 or 30 days. -/
theorem monthLengths_sizes (j : Nat) : ∀ m ∈ monthLengths j, m = 29 ∨ m = 30 := by
  rw [monthLengths_eq]
  obtain ⟨⟨hc, hl⟩, -⟩ := yearLength_mem j
  cases hj : LeapJ j
  · have h := hc hj
    rcases h with h | h | h <;> rw [h] <;> decide
  · have h := hl hj
    rcases h with h | h | h <;> rw [h] <;> decide

/-- A common year has 12 months and a leap year 13. -/
theorem monthLengths_count (j : Nat) :
    (LeapJ j = true → (monthLengths j).length = 13) ∧
    (LeapJ j = false → (monthLengths j).length = 12) := by
  obtain ⟨⟨hc, hl⟩, -⟩ := yearLength_mem j
  constructor
  · intro hj
    have h := hl hj
    rw [monthLengths_eq]
    rcases h with h | h | h <;> rw [h] <;> decide
  · intro hj
    have h := hc hj
    rw [monthLengths_eq]
    rcases h with h | h | h <;> rw [h] <;> decide

/-- The year type is one of the 14 classical keviyot. -/
theorem yearType_keviah (j : Nat) : Keviah (yearType j).1 (yearType j).2 :=
  (yearLength_mem j).2

/-! ## The six patterns and an anchor -/

/-- The six month-length patterns, exhibited. -/
theorem pattern_examples :
    monthPattern 353 = [30, 29, 29, 29, 30, 29, 30, 29, 30, 29, 30, 29] ∧
    monthPattern 354 = [30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29] ∧
    monthPattern 355 = [30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29] ∧
    monthPattern 383 = [30, 29, 29, 29, 30, 30, 29, 30, 29, 30, 29, 30, 29] ∧
    monthPattern 384 = [30, 29, 30, 29, 30, 30, 29, 30, 29, 30, 29, 30, 29] ∧
    monthPattern 385 = [30, 30, 30, 29, 30, 30, 29, 30, 29, 30, 29, 30, 29] := by
  decide

/-- **Anchor.** AM 5785 was a complete year (355 days, `anchors` in
`Judaic/Calendar.lean`), so both adjustable months are 30. -/
theorem anchor_complete_5785 :
    monthLengths 5784 = [30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29] := by
  -- AM 5785 is the complete year beginning at `rosh 5784`.
  have h : yearLength 5784 = 355 := anchors.2.2.2.1
  rw [monthLengths_eq, h]
  decide

/-! ## The liturgical ordering: the year begins at Nisan -/

/-- The civil index (1-based) of Nisan, the first liturgical month: **8** in a
leap year (Adar I precedes it) and **7** in a common year.  The civil count
begins at Tishri. -/
def nisanCivil (j : Nat) : Nat := if 383 ≤ yearLength j then 8 else 7

/-- **The leap shifts the liturgical calendar.** Nisan sits at civil position
8 exactly when the year carries thirteen months. -/
theorem nisan_leap_shift (j : Nat) : nisanCivil j = 8 ↔ 383 ≤ yearLength j := by
  simp [nisanCivil]

/-- The month lengths in **liturgical order**: the civil lengths rotated to
begin at Nisan.  In a common year Tishri…Adar follow Iyyar…Elul; in a leap
year Adar I sits between Shevat and Nisan. -/
def liturgicalLengths (j : Nat) : List Nat :=
  let n := nisanCivil j
  (monthLengths j).drop (n - 1) ++ (monthLengths j).take (n - 1)

/-- The liturgical rotation of a common year: the civil lengths rotated past
the six months Tishri…Adar. -/
theorem lit_rot_common (L : Nat) (hL : L = 353 ∨ L = 354 ∨ L = 355) :
    ((monthPattern L).drop 6 ++ (monthPattern L).take 6).sum = L := by
  rcases hL with rfl | rfl | rfl <;> rfl

/-- **The liturgical year is the civil year.** Re-ordering the months to begin
at Nisan is a permutation: the liturgical lengths sum to the year length. -/
theorem liturgicalLengths_sum (j : Nat) : (liturgicalLengths j).sum = yearLength j := by
  rw [liturgicalLengths, monthLengths_eq, nisanCivil]
  obtain h | h | h | h | h | h := yearLength_cases j
  · rw [h, ite_eq_right (by decide : ¬ (383 : Nat) ≤ 353)]
    exact lit_rot_common 353 (Or.inl rfl)
  · rw [h, ite_eq_right (by decide : ¬ (383 : Nat) ≤ 354)]
    exact lit_rot_common 354 (Or.inr (Or.inl rfl))
  · rw [h, ite_eq_right (by decide : ¬ (383 : Nat) ≤ 355)]
    exact lit_rot_common 355 (Or.inr (Or.inr rfl))
  · rw [h, ite_eq_left (by decide : (383 : Nat) ≤ 383)]; rfl
  · rw [h, ite_eq_left (by decide : (383 : Nat) ≤ 384)]; rfl
  · rw [h, ite_eq_left (by decide : (383 : Nat) ≤ 385)]; rfl

/-- **Nisan is always full.** For every one of the six year types the
liturgical list begins with 30 — Nisan's length never depends on the keviah. -/
theorem nisan_always_full (j : Nat) : (liturgicalLengths j).head? = some 30 := by
  rw [liturgicalLengths, monthLengths_eq, nisanCivil]
  obtain h | h | h | h | h | h := yearLength_cases j
  · rw [h, ite_eq_right (by decide : ¬ (383 : Nat) ≤ 353)]
    exact rfl
  · rw [h, ite_eq_right (by decide : ¬ (383 : Nat) ≤ 354)]
    exact rfl
  · rw [h, ite_eq_right (by decide : ¬ (383 : Nat) ≤ 355)]
    exact rfl
  · rw [h, ite_eq_left (by decide : (383 : Nat) ≤ 383)]
    exact rfl
  · rw [h, ite_eq_left (by decide : (383 : Nat) ≤ 384)]
    exact rfl
  · rw [h, ite_eq_left (by decide : (383 : Nat) ≤ 385)]
    exact rfl

/-- The first-of-month day-counts of year `j` in civil order: the running sum
of the month lengths, beginning at 0 (Tishri 1 = day 0); the last entry is the
year's own length. -/
def monthStarts (j : Nat) : List Nat := (monthLengths j).scanl (· + ·) 0

/-- A left-fold of addition is the sum plus the seed. -/
theorem foldl_add_sum : ∀ (l : List Nat) (b : Nat), List.foldl (· + ·) b l = b + l.sum := by
  intro l
  induction l with
  | nil => intro b; simp [List.foldl]
  | cons a as ih =>
    intro b
    simp only [List.foldl_cons, ih, List.sum_cons]
    omega

/-- **The running sum reaches the year.** The last first-of-month count is the
year length: the months exactly fill the liturgical cycle. -/
theorem monthStarts_last (j : Nat) : (monthStarts j).getLast? = some (yearLength j) := by
  rw [monthStarts, List.getLast?_scanl, foldl_add_sum, monthLengths_sum]
  simp

/-- **Tishri 1 is day zero.** The civil year begins at its first month. -/
theorem monthStarts_head (j : Nat) : (monthStarts j).head? = some 0 := by
  rw [monthStarts, List.head?_scanl]
end Scripture.Core.Calendar.HebrewMonths
