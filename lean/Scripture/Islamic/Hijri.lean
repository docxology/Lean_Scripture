import Scripture.Core.Calendar.JDN

/-!
# Layer 1 — The tabular Islamic (Hijri) calendar

The religious calendar is observational; the *tabular* calendar replaces
observation by arithmetic.  Months alternate 30 and 29 days (Muḥarram 30,
Ṣafar 29, …), and Dhū al-Ḥijja gains a 30th day in leap years.  This module
uses the most widely used scheme, with leap years 2, 5, 7, 10, 13, 16, 18,
21, 24, 26 and 29 of each 30-year cycle (equivalently `(14 + 11y) mod 30 < 11`),
and the civil epoch 1 Muḥarram 1 AH = Friday 16 July 622 (Julian), JDN 1948440.
Other tabular variants (another leap pattern, the Thursday epoch) differ by
a parameter; the observed calendar of any community is not modelled.

Conversions are closed-form integer formulas, stated on 0-based indices
(`j = year − 1`, `i = month − 1`, `t = day − 1`) so that no truncated
subtraction enters the arithmetic.  Proved for **every** date:

* `fromDays_toDays` and `toDays_fromDays` — the two conversions are mutually
  inverse: a certified bijection between valid dates and day counts;
* `yearLength` — a year has 355 days exactly in a leap year, 354 otherwise;
* `cycle` — every 30 years add exactly 10631 days (11 leap years);
* `leap_years` — the eleven leap years of the cycle, by `decide`.
* `isLeap_periodic` — leap status repeats with the 30-year cycle, for every year;
* `monthLen_range` — every month is 30 or 29 days, and a valid day index is below 30;

The proofs split each statement into an unbounded part about years, made
linear by naming every floor explicitly, and a bounded part about the twelve
months, checked by the kernel over all cases.

Layer: **L1** (rule systems over a liturgical calendar).
-/

namespace Scripture.Islamic.Hijri

open Scripture.Core.Calendar.JDN

/-- Leap years (1-based): `(14 + 11y) mod 30 < 11`. -/
def IsLeap (y : Nat) : Prop := (14 + 11 * y) % 30 < 11

instance (y : Nat) : Decidable (IsLeap y) := by unfold IsLeap; infer_instance

/-- Year `j + 1` is a leap year (0-based form of `IsLeap`). -/
def LeapJ (j : Nat) : Prop := (25 + 11 * j) % 30 < 11

instance (j : Nat) : Decidable (LeapJ j) := by unfold LeapJ; infer_instance

theorem isLeap_succ (j : Nat) : IsLeap (j + 1) ↔ LeapJ j := by
  unfold IsLeap LeapJ
  have : 14 + 11 * (j + 1) = 25 + 11 * j := by omega
  rw [this]

/-- Days before year `j + 1`. -/
def daysBefore (j : Nat) : Nat := 354 * j + (14 + 11 * j) / 30

/-- Days before month `i + 1` within a year. -/
def monthBefore (i : Nat) : Nat := 29 * i + (6 * i + 5) / 11

/-- Length of month `i + 1` of year `j + 1`. -/
def monthLen (j i : Nat) : Nat :=
  if i % 2 = 0 then 30 else if i = 11 ∧ LeapJ j then 30 else 29

/-- A valid 0-based date. -/
def Valid (j i t : Nat) : Prop := i < 12 ∧ t < monthLen j i

/-- Days elapsed since 1 Muḥarram 1 AH. -/
def toDays (j i t : Nat) : Nat := daysBefore j + monthBefore i + t

/-- Closed-form inverse. -/
def fromDays (n : Nat) : Nat × Nat × Nat :=
  let j := (30 * n + 15) / 10631
  let i := (11 * (n - daysBefore j) + 5) / 325
  (j, i, n - daysBefore j - monthBefore i)

/-- The civil epoch: 1 Muḥarram 1 AH = JDN 1948440. -/
def epoch : Nat := 1948440

/-- 1-based interface: year `y`, month `m`, day `d` (all ≥ 1). -/
def toJDN (y m d : Nat) : Nat := epoch + toDays (y - 1) (m - 1) (d - 1)

/-- `daysBefore` with its floor named: `14 + 11j = 30q + ρ`. -/
theorem daysBefore_split (j : Nat) :
    ∃ q ρ, 14 + 11 * j = 30 * q + ρ ∧ ρ < 30 ∧ daysBefore j = 354 * j + q ∧
      daysBefore (j + 1) = 354 * (j + 1) + q + (if 19 ≤ ρ then 1 else 0) ∧ (LeapJ j ↔ 19 ≤ ρ) := by
  have tab : ∀ ρ, ρ < 30 → (ρ + 11) / 30 = (if 19 ≤ ρ then 1 else 0) ∧ ((ρ + 11) % 30 < 11 ↔ 19 ≤ ρ) := by
    decide
  have hdm := Nat.div_add_mod (14 + 11 * j) 30
  obtain ⟨t1, t2⟩ := tab ((14 + 11 * j) % 30) (Nat.mod_lt _ (by decide))
  refine ⟨(14 + 11 * j) / 30, (14 + 11 * j) % 30, hdm.symm, Nat.mod_lt _ (by decide), rfl, ?_, ?_⟩
  · have e : 14 + 11 * (j + 1) = ((14 + 11 * j) % 30 + 11) + 30 * ((14 + 11 * j) / 30) := by omega
    unfold daysBefore
    rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 30), t1]
    split <;> omega
  · have e : 25 + 11 * j = ((14 + 11 * j) % 30 + 11) + 30 * ((14 + 11 * j) / 30) := by omega
    unfold LeapJ
    rw [e, Nat.add_mul_mod_self_left]
    exact t2

/-- **Year length.** Year `j + 1` has 355 days exactly when it is a leap year. -/
theorem yearLength (j : Nat) :
    daysBefore (j + 1) = daysBefore j + (if LeapJ j then 355 else 354) := by
  obtain ⟨q, ρ, -, -, hd, hd1, hl⟩ := daysBefore_split j
  rw [hd, hd1]
  by_cases h : 19 ≤ ρ
  · have h' := hl.mpr h
    simp only [h, h', ↓reduceIte]; omega
  · have h' : ¬LeapJ j := fun hh => h (hl.mp hh)
    simp only [h, h', ↓reduceIte]; omega

/-- **Cycle.** Thirty years add exactly 10631 days. -/
theorem cycle (j : Nat) : daysBefore (j + 30) = daysBefore j + 10631 := by
  unfold daysBefore
  have e : 14 + 11 * (j + 30) = (14 + 11 * j) + 30 * 11 := by omega
  rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 30)]
  omega

/-- The eleven leap years of the cycle (1-based). -/
theorem leap_years :
    (List.range 30).filter (fun i => decide (IsLeap (i + 1))) = [1, 4, 6, 9, 12, 15, 17, 20, 23, 25, 28] := by
  decide

/-- The twelve month offsets (Dhū al-Ḥijja begins on day 325). -/
theorem monthBefore_table :
    (List.range 12).map monthBefore = [0, 30, 59, 89, 118, 148, 177, 207, 236, 266, 295, 325] := by
  decide

/-- Within a year (finite check): the month of day `M(i) + t` is `i`, and the day
lies before day 354 unless it is the 30th of Dhū al-Ḥijja. -/
theorem month_table : ∀ i, i < 12 → ∀ t, t < 30 → (i % 2 = 0 ∨ t < 29 ∨ i = 11) →
    (11 * (monthBefore i + t) + 5) / 325 = i ∧
    (monthBefore i + t < 354 ∨ (monthBefore i + t = 354 ∧ i = 11 ∧ t = 29)) := by
  decide

set_option maxRecDepth 20000 in
/-- Conversely (finite check): every day `r ≤ 354` of a year falls in month
`(11r + 5) / 325`, inside that month's length (day 354 only as Dhū al-Ḥijja 30). -/
theorem day_table : ∀ r, r < 355 →
    (11 * r + 5) / 325 < 12 ∧ monthBefore ((11 * r + 5) / 325) ≤ r ∧
    (r - monthBefore ((11 * r + 5) / 325) < (if (11 * r + 5) / 325 % 2 = 0 then 30 else 29) ∨
      ((11 * r + 5) / 325 = 11 ∧ r = 354)) := by
  decide

/-- The year of a day count. -/
theorem year_of (j s : Nat) (hs : s < 354 ∨ (s = 354 ∧ LeapJ j)) :
    (30 * (daysBefore j + s) + 15) / 10631 = j := by
  obtain ⟨q, ρ, e, hρ, hd, -, hl⟩ := daysBefore_split j
  rw [hd]
  have hs' : s < 354 ∨ (s = 354 ∧ 19 ≤ ρ) := by
    rcases hs with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, hl.mp h2⟩
  have : 30 * (354 * j + q + s) + 15 = (29 + 30 * s - ρ) + 10631 * j := by omega
  rw [this, Nat.add_mul_div_left _ _ (by decide : 0 < 10631)]
  omega

/-- **Round trip 1.** Every valid date is recovered from its day count. -/
theorem fromDays_toDays (j i t : Nat) (h : Valid j i t) : fromDays (toDays j i t) = (j, i, t) := by
  obtain ⟨hi, ht⟩ := h
  have hcond : t < 30 ∧ (i % 2 = 0 ∨ t < 29 ∨ i = 11) ∧ (i = 11 → t = 29 → LeapJ j) := by
    unfold monthLen at ht
    split at ht
    · next he => exact ⟨by omega, Or.inl he, fun _ _ => by omega⟩
    · split at ht
      · next hl => exact ⟨by omega, Or.inr (Or.inr hl.1), fun _ _ => hl.2⟩
      · exact ⟨by omega, Or.inr (Or.inl ht), fun _ h29 => by omega⟩
  obtain ⟨ht30, hc, hleap⟩ := hcond
  obtain ⟨hm, hw⟩ := month_table i hi t ht30 hc
  have hs : monthBefore i + t < 354 ∨ (monthBefore i + t = 354 ∧ LeapJ j) := by
    rcases hw with h | ⟨h1, h2, h3⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, hleap h2 h3⟩
  have hy := year_of j (monthBefore i + t) hs
  have e1 : toDays j i t = daysBefore j + (monthBefore i + t) := by unfold toDays; omega
  unfold fromDays
  rw [e1]
  dsimp only
  rw [hy, Nat.add_sub_cancel_left, hm, Nat.add_sub_cancel_left]

/-- **Round trip 2.** Every day count is the count of a valid date. -/
theorem toDays_fromDays (n : Nat) :
    Valid (fromDays n).1 (fromDays n).2.1 (fromDays n).2.2 ∧
      toDays (fromDays n).1 (fromDays n).2.1 (fromDays n).2.2 = n := by
  unfold fromDays
  dsimp only
  have hn := Nat.div_add_mod (30 * n + 15) 10631
  have hσ := Nat.mod_lt (30 * n + 15) (show 10631 > 0 by decide)
  generalize (30 * n + 15) / 10631 = j at *
  generalize (30 * n + 15) % 10631 = σ at *
  obtain ⟨q, ρ, e, hρ, hd, hd1, hl⟩ := daysBefore_split j
  have hlow : daysBefore j ≤ n := by rw [hd]; omega
  have hr : n - daysBefore j < 354 ∨ (n - daysBefore j = 354 ∧ 19 ≤ ρ) := by
    rw [hd]; split at hd1 <;> omega
  generalize hrdef : n - daysBefore j = r at *
  have hr355 : r < 355 := by omega
  obtain ⟨hi, hM, hlen⟩ := day_table r hr355
  generalize hidef : (11 * r + 5) / 325 = i at *
  refine ⟨⟨hi, ?_⟩, ?_⟩
  · unfold monthLen
    rcases hlen with h | ⟨h1, h2⟩
    · split
      · split at h <;> omega
      · split <;> (split at h <;> omega)
    · subst h1; subst h2
      have hL : LeapJ j := hl.mpr (by omega)
      have h11 : (11 : Nat) % 2 = 1 := rfl
      simp only [h11, hL, and_self, ↓reduceIte, show ¬((1 : Nat) = 0) from by decide]
      have : monthBefore 11 = 325 := by decide
      omega
  · unfold toDays; omega

/-- The epoch, 1 Muḥarram 1 AH, is Friday 16 July 622 in the Julian calendar. -/
theorem epoch_julian : toJDN 1 1 1 = julian 622 7 16 ∧ weekday (toJDN 1 1 1) = 5 := by decide

/-- The first years: 1 and 3 are common (354 days), 2 is leap (355); the cycle is 10631 days. -/
theorem first_years :
    toDays 1 0 0 = 354 ∧ toDays 2 0 0 = 709 ∧ toDays 3 0 0 = 1063 ∧ daysBefore 30 = 10631 := by
  decide

/-- **Periodicity.** Leap status depends only on the year modulo the 30-year cycle. -/
theorem isLeap_periodic (y : Nat) : IsLeap (y + 30) ↔ IsLeap y := by
  unfold IsLeap
  have e : 14 + 11 * (y + 30) = (14 + 11 * y) + 30 * 11 := by omega
  rw [e, Nat.add_mul_mod_self_left]

/-- **Month lengths.** Every month has 30 or 29 days: odd-indexed months are always
30, Dhū al-Ḥijja is 30 exactly in a leap year, and the rest are 29. -/
theorem monthLen_range (j i : Nat) : monthLen j i = 30 ∨ monthLen j i = 29 := by
  unfold monthLen
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- A valid day index never reaches 30. -/
theorem valid_t_lt_30 {j i t : Nat} (h : Valid j i t) : t < 30 := by
  have := h.2
  rcases monthLen_range j i with h30 | h29 <;> omega

/--! ## Parameterized tabular schemes

The development above fixes the leap pattern `(14 + 11y) mod 30 < 11` and the
Friday epoch. The arithmetic generalises: the stride 11 and the cycle length
(30 years, 10631 days) are fixed, so every scheme has the same cycle and the
same month structure; only the leap-pattern *offset* (which years within the
cycle are leap) and the *epoch* (where year 1 sits on the day axis) vary.
This section parameterises both and re-proves the structural theorems for
every scheme, then instantiates them.

Schemes whose *cycle length* differs (the Persian 33-year cycle, a 16-year
cycle) change the closed-form inverse `fromDays` and need a per-scheme
re-derivation; they are not covered here and require sourced parameters. -/

structure Scheme where
  offset : Nat
  epochJDN : Nat

namespace Scheme

/-- Leap years (1-based) of a scheme: `(offset + 11y) mod 30 < 11`. -/
def IsLeap (s : Scheme) (y : Nat) : Prop := (s.offset + 11 * y) % 30 < 11

instance (s : Scheme) (y : Nat) : Decidable (IsLeap s y) := by unfold IsLeap; infer_instance

/-- Year `j + 1` is a leap year (0-based form). -/
def LeapJ (s : Scheme) (j : Nat) : Prop := (s.offset + 11 * (j + 1)) % 30 < 11

instance (s : Scheme) (j : Nat) : Decidable (LeapJ s j) := by unfold LeapJ; infer_instance

theorem isLeap_succ (s : Scheme) (j : Nat) : IsLeap s (j + 1) ↔ LeapJ s j := Iff.rfl

/-- Days before year `j + 1`. -/
def daysBefore (s : Scheme) (j : Nat) : Nat := 354 * j + (s.offset + 11 * j) / 30

/-- Length of month `i + 1` of year `j + 1`. -/
def monthLen (s : Scheme) (j i : Nat) : Nat :=
  if i % 2 = 0 then 30 else if i = 11 ∧ LeapJ s j then 30 else 29

/-- A valid 0-based date. -/
def Valid (s : Scheme) (j i t : Nat) : Prop := i < 12 ∧ t < monthLen s j i

/-- Days elapsed since 1 Muḥarram 1 AH. -/
def toDays (s : Scheme) (j i t : Nat) : Nat := daysBefore s j + monthBefore i + t

/-- Closed-form inverse. The cycle 10631 and the month denominator 325 are
scheme-independent. -/
def fromDays (s : Scheme) (n : Nat) : Nat × Nat × Nat :=
  let j := (30 * n + 15) / 10631
  let i := (11 * (n - daysBefore s j) + 5) / 325
  (j, i, n - daysBefore s j - monthBefore i)

/-- 1-based interface: year `y`, month `m`, day `d` (all ≥ 1). -/
def toJDN (s : Scheme) (y m d : Nat) : Nat := s.epochJDN + toDays s (y - 1) (m - 1) (d - 1)

/-- **The split lemma, generic in the offset.** The carry condition `19 ≤ ρ`
comes from the stride 11 over modulus 30 and is offset-independent. -/
theorem daysBefore_split (s : Scheme) (j : Nat) :
    ∃ q ρ, s.offset + 11 * j = 30 * q + ρ ∧ ρ < 30 ∧ daysBefore s j = 354 * j + q ∧
      daysBefore s (j + 1) = 354 * (j + 1) + q + (if 19 ≤ ρ then 1 else 0) ∧ (LeapJ s j ↔ 19 ≤ ρ) := by
  have tab : ∀ ρ, ρ < 30 → (ρ + 11) / 30 = (if 19 ≤ ρ then 1 else 0) ∧ ((ρ + 11) % 30 < 11 ↔ 19 ≤ ρ) := by
    decide
  have hdm := Nat.div_add_mod (s.offset + 11 * j) 30
  obtain ⟨t1, t2⟩ := tab ((s.offset + 11 * j) % 30) (Nat.mod_lt _ (by decide))
  refine ⟨(s.offset + 11 * j) / 30, (s.offset + 11 * j) % 30, hdm.symm, Nat.mod_lt _ (by decide), rfl, ?_, ?_⟩
  · have e : s.offset + 11 * (j + 1) = ((s.offset + 11 * j) % 30 + 11) + 30 * ((s.offset + 11 * j) / 30) := by omega
    unfold daysBefore
    rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 30), t1]
    split <;> omega
  · have e : s.offset + 11 * (j + 1) = ((s.offset + 11 * j) % 30 + 11) + 30 * ((s.offset + 11 * j) / 30) := by omega
    unfold LeapJ
    rw [e, Nat.add_mul_mod_self_left]
    exact t2

/-- **Year length**, generic in the offset. -/
theorem yearLength (s : Scheme) (j : Nat) :
    daysBefore s (j + 1) = daysBefore s j + (if LeapJ s j then 355 else 354) := by
  obtain ⟨q, ρ, -, -, hd, hd1, hl⟩ := daysBefore_split s j
  rw [hd, hd1]
  by_cases h : 19 ≤ ρ
  · have h' := hl.mpr h
    simp only [h, h', ↓reduceIte]; omega
  · have h' : ¬LeapJ s j := fun hh => h (hl.mp hh)
    simp only [h, h', ↓reduceIte]; omega

/-- **Cycle.** Thirty years add exactly 10631 days, for every offset. -/
theorem cycle (s : Scheme) (j : Nat) : daysBefore s (j + 30) = daysBefore s j + 10631 := by
  unfold daysBefore
  have e : s.offset + 11 * (j + 30) = (s.offset + 11 * j) + 30 * 11 := by omega
  rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 30)]
  omega

/-- **Periodicity**, generic in the offset. -/
theorem isLeap_periodic (s : Scheme) (y : Nat) : IsLeap s (y + 30) ↔ IsLeap s y := by
  unfold IsLeap
  have e : s.offset + 11 * (y + 30) = (s.offset + 11 * y) + 30 * 11 := by omega
  rw [e, Nat.add_mul_mod_self_left]

/-! The structural theorems above — `daysBefore_split`, `yearLength`, `cycle`,
`isLeap_periodic` — hold for **every** offset: the stride 11 and the 30-year,
10631-day cycle are fixed, so rotating the leap pattern changes *which* years
are leap but not the cycle arithmetic.

The closed-form inverse `fromDays` and the bijection `fromDays ∘ toDays = id`
are **not** offset-generic. Their constants are tuned to offset 14: the year
recovery `(30n + 15) / 10631` and the leap-case bound require the offset to be
exactly 14 (a smaller offset lets the remainder expression underflow, a larger
one overflows the 354th-day case). The base development above proves the
bijection for offset 14; the schemes `friday` and `thursday` below share offset
14 and inherit it (see the conversion equalities after their definitions).
Schemes whose cycle *length* differs — the Persian 33-year cycle, a 16-year
cycle — change `fromDays` itself and need a full per-scheme re-derivation from
sourced parameters; they are not modelled here. -/

end Scheme

/-- The Friday scheme: the base of this module (offset 14, epoch JDN 1948440). -/
def friday : Scheme := { offset := 14, epochJDN := 1948440 }

/-- The Thursday scheme: the same leap pattern, epoch one day earlier —
1 Muḥarram 1 AH = Thursday 15 July 622 (Julian), JDN 1948439. The weekday is
verified by computation below, not assumed. -/
def thursday : Scheme := { offset := 14, epochJDN := 1948439 }

/-- A rotated leap pattern (offset 0): the offset changes which years within
the 30-year cycle are leap while preserving the cycle length and month
structure. A mathematical variant demonstrating the parameter; historical
rotated schemes require sourced parameters. -/
def rotated : Scheme := { offset := 0, epochJDN := 1948440 }

/-- The Friday epoch anchor: 1 Muḥarram 1 AH = Friday 16 July 622, JDN 1948440. -/
theorem friday_epoch_julian :
    friday.toJDN 1 1 1 = julian 622 7 16 ∧ weekday (friday.toJDN 1 1 1) = 5 := by decide

/-- The Thursday epoch anchor: 1 Muḥarram 1 AH = Thursday 15 July 622,
JDN 1948439. The weekday is computed, not assumed. -/
theorem thursday_epoch_julian :
    thursday.toJDN 1 1 1 = julian 622 7 15 ∧ weekday (thursday.toJDN 1 1 1) = 4 := by decide

/-- The Friday scheme recovers the base leap-year list. -/
theorem friday_leap_years :
    (List.range 30).filter (fun i => decide (friday.IsLeap (i + 1))) =
      [1, 4, 6, 9, 12, 15, 17, 20, 23, 25, 28] := by decide

/-- The rotated scheme also has exactly eleven leap years per cycle: the offset
rotates which years are leap but, the stride 11 being invertible mod 30, the
count is invariant. Verified by computation, not assumed. -/
theorem rotated_leap_count :
    ((List.range 30).filter (fun i => decide (rotated.IsLeap (i + 1)))).length = 11 := by decide

/-- The Friday and Thursday schemes use the base offset 14, so their day
arithmetic is definitionally the base day arithmetic — only the epoch differs.
They therefore inherit the certified bijection proved above for offset 14. The
`rotated` scheme (offset 0) shares the cycle theorems but not this inverse. -/
theorem friday_daysBefore_eq (j : Nat) : friday.daysBefore j = daysBefore j := rfl
theorem thursday_daysBefore_eq (j : Nat) : thursday.daysBefore j = daysBefore j := rfl
theorem thursday_toDays_eq (j i t : Nat) : thursday.toDays j i t = toDays j i t := rfl
theorem thursday_fromDays_eq (n : Nat) : thursday.fromDays n = fromDays n := rfl


end Scripture.Islamic.Hijri
