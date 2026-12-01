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
subtraction enters the arithmetic.  Proved for **every** date, not by
enumeration:

* `fromDays_toDays` and `toDays_fromDays` — the two conversions are mutually
  inverse: a certified bijection between valid dates and day counts;
* `yearLength` — a year has 355 days exactly in a leap year, 354 otherwise;
* `cycle` — every 30 years add exactly 10631 days (11 leap years);
* `leap_years` — the eleven leap years of the cycle, by `decide`.

Layer: **L1** (rule systems over a liturgical calendar).
-/

namespace Scripture.Islamic.Hijri

open Scripture.Core.Calendar.JDN

/-- Leap years (1-based): `(14 + 11y) mod 30 < 11`. -/
def IsLeap (y : Nat) : Prop := (14 + 11 * y) % 30 < 11

instance (y : Nat) : Decidable (IsLeap y) := by unfold IsLeap; infer_instance

/-- Days before year `j + 1`. -/
def daysBefore (j : Nat) : Nat := 354 * j + (14 + 11 * j) / 30

/-- Days before month `i + 1` within a year. -/
def monthBefore (i : Nat) : Nat := 29 * i + (6 * i + 5) / 11

/-- Length of month `i + 1` of year `j + 1`. -/
def monthLen (j i : Nat) : Nat :=
  if i % 2 = 0 then 30 else if i = 11 ∧ IsLeap (j + 1) then 30 else 29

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

/-- **Year length.** Year `j + 1` has 355 days exactly when it is a leap year. -/
theorem yearLength (j : Nat) :
    daysBefore (j + 1) = daysBefore j + (if IsLeap (j + 1) then 355 else 354) := by
  unfold daysBefore IsLeap
  split <;> omega

/-- **Cycle.** Thirty years add exactly 10631 days. -/
theorem cycle (j : Nat) : daysBefore (j + 30) = daysBefore j + 10631 := by
  unfold daysBefore; omega

/-- The eleven leap years of the cycle (1-based). -/
theorem leap_years :
    (List.range 30).filter (fun i => decide (IsLeap (i + 1))) = [1, 4, 6, 9, 12, 15, 17, 20, 23, 25, 28] := by
  decide

theorem monthBefore_succ (i : Nat) (hi : i < 11) :
    monthBefore (i + 1) = monthBefore i + (if i % 2 = 0 then 30 else 29) := by
  unfold monthBefore; split <;> omega

theorem monthBefore_eleven : monthBefore 11 = 325 := by decide

/-- A valid date lies inside its year: before day 354, or on day 354 of a leap year. -/
theorem valid_within_year (j i t : Nat) (h : Valid j i t) :
    monthBefore i + t < 354 ∨ (monthBefore i + t = 354 ∧ (25 + 11 * j) % 30 < 11) := by
  obtain ⟨hi, ht⟩ := h
  unfold monthLen IsLeap at ht
  unfold monthBefore
  split at ht
  · omega
  · split at ht
    · next hl => omega
    · omega

/-- The month of a valid date is recovered from its day within the year. -/
theorem month_of (j i t : Nat) (h : Valid j i t) : (11 * (monthBefore i + t) + 5) / 325 = i := by
  obtain ⟨hi, ht⟩ := h
  unfold monthLen at ht
  unfold monthBefore
  split at ht
  · omega
  · split at ht
    · next hl => omega
    · omega

/-- The year of a day count. -/
theorem year_of (j s : Nat) (hs : s < 354 ∨ (s = 354 ∧ (25 + 11 * j) % 30 < 11)) :
    (30 * (daysBefore j + s) + 15) / 10631 = j := by
  unfold daysBefore; omega

/-- **Round trip 1.** Every valid date is recovered from its day count. -/
theorem fromDays_toDays (j i t : Nat) (h : Valid j i t) : fromDays (toDays j i t) = (j, i, t) := by
  have hy := year_of j (monthBefore i + t) (valid_within_year j i t h)
  have hm := month_of j i t h
  unfold fromDays toDays
  have e1 : daysBefore j + monthBefore i + t = daysBefore j + (monthBefore i + t) := by omega
  rw [e1, hy, Nat.add_sub_cancel_left, hm]
  simp only [Prod.mk.injEq, true_and]
  omega

/-- The day count of the first day of the year after `j`. -/
theorem daysBefore_succ (j : Nat) :
    daysBefore (j + 1) = daysBefore j + 354 + (if (25 + 11 * j) % 30 < 11 then 1 else 0) := by
  unfold daysBefore; split <;> omega

/-- **Round trip 2.** Every day count is the count of a valid date. -/
theorem toDays_fromDays (n : Nat) :
    Valid (fromDays n).1 (fromDays n).2.1 (fromDays n).2.2 ∧
      toDays (fromDays n).1 (fromDays n).2.1 (fromDays n).2.2 = n := by
  have hj1 : daysBefore ((30 * n + 15) / 10631) ≤ n := by unfold daysBefore; omega
  have hj2 : n < daysBefore ((30 * n + 15) / 10631 + 1) := by unfold daysBefore; omega
  have hs := daysBefore_succ ((30 * n + 15) / 10631)
  unfold fromDays
  dsimp only
  generalize (30 * n + 15) / 10631 = j at *
  obtain ⟨r, rfl⟩ : ∃ r, n = daysBefore j + r := ⟨n - daysBefore j, by omega⟩
  rw [Nat.add_sub_cancel_left]
  have hr : r < 354 ∨ (r = 354 ∧ (25 + 11 * j) % 30 < 11) := by
    split at hs <;> omega
  have hi : (11 * r + 5) / 325 < 12 := by omega
  have hM : monthBefore ((11 * r + 5) / 325) ≤ r := by unfold monthBefore; omega
  generalize hi' : (11 * r + 5) / 325 = i at *
  have hbound : r < monthBefore i + monthLen j i := by
    unfold monthLen IsLeap
    by_cases h11 : i = 11
    · subst h11; rw [monthBefore_eleven]
      split
      · omega
      · split
        · omega
        · next hn => omega
    · have := monthBefore_succ i (by omega)
      have hlt : r < monthBefore (i + 1) := by unfold monthBefore; omega
      split <;> (try split) <;> omega
  refine ⟨⟨hi, by omega⟩, ?_⟩
  unfold toDays; omega

/-- The epoch, 1 Muḥarram 1 AH, is Friday 16 July 622 in the Julian calendar. -/
theorem epoch_julian : toJDN 1 1 1 = julian 622 7 16 ∧ weekday (toJDN 1 1 1) = 5 := by decide

/-- The first cycle: years 1 and 3 are common (354 days), year 2 is leap (355). -/
theorem first_years : toDays 1 0 0 = 354 ∧ toDays 2 0 0 = 709 ∧ toDays 3 0 0 = 1063 ∧ daysBefore 30 = 10631 := by
  decide

end Scripture.Islamic.Hijri
