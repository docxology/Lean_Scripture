/-!
# Layer 0 — Julian Day Numbers: one time axis for every calendar

Each calendar module maps its dates to the integer (noon-based) Julian Day
Number, so cross-calendar statements are equations between numbers.  The
proleptic Gregorian and Julian conversions below are the standard integer
formulas (valid for years ≥ −4800 + 1, here for natural-number years); the
weekday convention is `0 = Sunday, …, 6 = Saturday` (JDN 0 was a Monday).

General results:

* `gregorian_overflow`, `julian_overflow` — the formulas are linear in the
  day, so "March 32" is April 1: day arithmetic needs no case analysis;
* `gregorian_march_year` — from 1 March to 1 March the year has 366 days
  exactly when the Gregorian leap rule holds for the following year;
* `julian_march_year` — the same with the Julian rule (every fourth year);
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

/-- The Gregorian leap rule. -/
def GregorianLeap (y : Nat) : Prop := y % 4 = 0 ∧ (y % 100 ≠ 0 ∨ y % 400 = 0)

instance (y : Nat) : Decidable (GregorianLeap y) := by unfold GregorianLeap; infer_instance

theorem weekday_add_week (j k : Nat) : weekday (j + 7 * k) = weekday j := by
  unfold weekday; omega

/-- Day overflow: the 31 days of March run straight into April. -/
theorem gregorian_overflow (y d : Nat) : gregorian y 3 (d + 31) = gregorian y 4 d := by
  unfold gregorian; dsimp only; all_goals omega

theorem julian_overflow (y d : Nat) : julian y 3 (d + 31) = julian y 4 d := by
  unfold julian; dsimp only; all_goals omega

/-- From 1 March to 1 March: 366 days exactly in a year before a Gregorian leap day. -/
theorem gregorian_march_year (y : Nat) :
    gregorian (y + 1) 3 1 = gregorian y 3 1 + 365 + (if GregorianLeap (y + 1) then 1 else 0) := by
  unfold gregorian GregorianLeap; dsimp only
  split <;> omega

/-- The Julian year: 366 days exactly before every fourth February. -/
theorem julian_march_year (y : Nat) :
    julian (y + 1) 3 1 = julian y 3 1 + 365 + (if (y + 1) % 4 = 0 then 1 else 0) := by
  unfold julian; dsimp only
  split <;> omega

/-- Anchor: 1 January 2000 (Gregorian) is JDN 2451545, a Saturday. -/
theorem j2000 : gregorian 2000 1 1 = 2451545 ∧ weekday 2451545 = 6 := by decide

/-- The Julian–Gregorian offset in October 1582: 4 October (Julian) was followed by
15 October (Gregorian). -/
theorem reform_1582 : julian 1582 10 4 + 1 = gregorian 1582 10 15 := by decide

end Scripture.Core.Calendar.JDN
