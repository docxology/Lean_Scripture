/-!
# Layer 0 — Julian Day Numbers: one time axis for every calendar

Each calendar module maps its dates to the integer (noon-based) Julian Day
Number, so cross-calendar statements become equations between numbers.  The
proleptic Gregorian and Julian conversions below are the standard integer
formulas, here for natural-number years; the weekday convention is
`0 = Sunday, …, 6 = Saturday` (JDN 0 was a Monday).

General results (for every year and day, not by enumeration):

* `gregorian_march`, `julian_march` — for March dates the formulas are
  additive: no truncated subtraction ever bites;
* `gregorian_add_day`, `julian_add_day` — adding `n` days to the day field
  adds `n` to the day number;
* `gregorian_overflow`, `julian_overflow` — "March 32" is 1 April, so date
  arithmetic across the month boundary needs no case analysis;
* `weekday_add_week` — weekdays repeat every seven days.

Layer: **L0** (certified alignment of time axes).
-/

namespace Scripture.Core.Calendar.JDN

/-- Proleptic Gregorian date → Julian Day Number. -/
def gregorian (y m d : Nat) : Nat :=
  let a := (14 - m) / 12
  let y' := y + 4800 - a
  let m' := m + 12 * a - 3
  d + (153 * m' + 2) / 5 + 365 * y' + y' / 4 - y' / 100 + y' / 400 - 32045

/-- Proleptic Julian date → Julian Day Number. -/
def julian (y m d : Nat) : Nat :=
  let a := (14 - m) / 12
  let y' := y + 4800 - a
  let m' := m + 12 * a - 3
  d + (153 * m' + 2) / 5 + 365 * y' + y' / 4 - 32083

/-- Weekday of a Julian Day Number: `0 = Sunday`, `1 = Monday`, …, `6 = Saturday`. -/
def weekday (j : Nat) : Nat := (j + 1) % 7

theorem weekday_add_week (j k : Nat) : weekday (j + 7 * k) = weekday j := by
  unfold weekday; omega

theorem gregorian_march_form (y d : Nat) :
    gregorian y 3 d = d + 365 * (y + 4800) + (y + 4800) / 4 - (y + 4800) / 100 + (y + 4800) / 400 - 32045 :=
  rfl

theorem gregorian_april_form (y d : Nat) :
    gregorian y 4 d = d + 31 + 365 * (y + 4800) + (y + 4800) / 4 - (y + 4800) / 100 + (y + 4800) / 400 - 32045 :=
  rfl

theorem julian_march_form (y d : Nat) :
    julian y 3 d = d + 365 * (y + 4800) + (y + 4800) / 4 - 32083 := rfl

theorem julian_april_form (y d : Nat) :
    julian y 4 d = d + 31 + 365 * (y + 4800) + (y + 4800) / 4 - 32083 := rfl

/-- The March formula without truncated subtraction. -/
theorem gregorian_march (y d : Nat) :
    gregorian y 3 d + (y + 4800) / 100 + 32045 = d + 365 * (y + 4800) + (y + 4800) / 4 + (y + 4800) / 400 := by
  rw [gregorian_march_form]; omega

theorem julian_march (y d : Nat) :
    julian y 3 d + 32083 = d + 365 * (y + 4800) + (y + 4800) / 4 := by
  rw [julian_march_form]; omega

theorem gregorian_add_day (y d n : Nat) : gregorian y 3 (d + n) = gregorian y 3 d + n := by
  have h1 := gregorian_march y (d + n); have h2 := gregorian_march y d; omega

theorem julian_add_day (y d n : Nat) : julian y 3 (d + n) = julian y 3 d + n := by
  have h1 := julian_march y (d + n); have h2 := julian_march y d; omega

/-- Day overflow: the 31 days of March run straight into April. -/
theorem gregorian_overflow (y d : Nat) : gregorian y 3 (d + 31) = gregorian y 4 d := by
  rw [gregorian_march_form, gregorian_april_form]; all_goals omega

theorem julian_overflow (y d : Nat) : julian y 3 (d + 31) = julian y 4 d := by
  rw [julian_march_form, julian_april_form]; all_goals omega

/-- Anchor: 1 January 2000 (Gregorian) is JDN 2451545, a Saturday. -/
theorem j2000 : gregorian 2000 1 1 = 2451545 ∧ weekday 2451545 = 6 := by decide

/-- The reform of October 1582: Thursday 4 October (Julian) was followed by
Friday 15 October (Gregorian). -/
theorem reform_1582 :
    julian 1582 10 4 + 1 = gregorian 1582 10 15 ∧ weekday (julian 1582 10 4) = 4 := by decide

end Scripture.Core.Calendar.JDN
