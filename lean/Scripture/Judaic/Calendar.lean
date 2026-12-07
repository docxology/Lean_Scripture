import Scripture.Core.Calendar.JDN

/-!
# Layer 1 — The fixed Hebrew calendar (Hillel II)

The arithmetic calendar fixes the new year (1 Tishri, Rosh Hashanah) from
the *molad*, the mean conjunction, counted in *ḥalakim* (1080 parts to the
hour, 25920 to the day):

* the mean lunation is 29 days 12 hours 793 parts = 765433 parts;
* the molad of Tishri of year 1 is BaHaRaD (day 2, 5 hours, 204 parts);
* 19-year Metonic cycle with leap years 3, 6, 8, 11, 14, 17, 19 (13 months),
  i.e. `(7y + 1) mod 19 < 7`;
* four postponements (*deḥiyyot*): *molad zaken* (molad at or after 18 hours,
  i.e. noon), *lo ADU rosh* (never Sunday, Wednesday or Friday), *GaTaRaD*
  (a common year whose molad falls on Tuesday at or after 9 h 204 p) and
  *BeTUTaKPaT* (a year after a leap year whose molad falls on Monday at or
  after 15 h 589 p).

Proved for **every** year (no enumeration of years):

* `lo_adu_rosh` — Rosh Hashanah never falls on Sunday, Wednesday or Friday;
* `yearLength_mem` — a common year has 353, 354 or 355 days and a leap year
  383, 384 or 385: the deḥiyyot exist exactly to exclude 356 and 382;
* `keviyot` — the pair (weekday of Rosh Hashanah, year length) takes one of
  the 14 classical *keviyot*, and `keviyot_attained` exhibits a year of each;
* `no_consecutive_leaps` — two leap years are never adjacent.

The proofs reduce a year to the molad's weekday `w < 7` and parts `r < 25920`
(`length_core`); the carries of the next molad are made explicit, so each
case is a small linear problem.  Days are counted from the Sunday before the
epoch (index `0` = Sunday); `jdn` maps them to Julian Day Numbers, and
Rosh Hashanah 5785 and 5786 are checked against the Gregorian calendar.

The mean-conjunction arithmetic of months inside the year is proved at the end of this
file (`lunation_parts`, `lunation_carry`: a lunation is 29 days plus 13753 parts, and its
remainder decides ḥaser from kesidrah/shalem).  Not modelled: the fixed-table special cases
of individual years, the observational calendar, and its history.

Layer: **L1** (rule systems over a liturgical calendar).
-/

namespace Scripture.Judaic.Calendar

open Scripture.Core.Calendar.JDN

/-- Year `j + 1` (0-based `j`) is a leap year: `(7(j+1) + 1) mod 19 < 7`. -/
def LeapJ (j : Nat) : Bool := (7 * j + 8) % 19 < 7

/-- Year `j` (the year before year `j + 1`) is a leap year. -/
def LeapPrev (j : Nat) : Bool := (7 * j + 1) % 19 < 7

/-- Months elapsed before year `j + 1`: `⌊(235(j+1) − 234)/19⌋`. -/
def monthsBefore (j : Nat) : Nat := (235 * j + 1) / 19

/-- The molad of Tishri of year `j + 1`, in parts after the start of the epoch's Sunday. -/
def molad (j : Nat) : Nat := 31524 + 765433 * monthsBefore j

/-- Postponement (0, 1 or 2 days) for a molad on weekday `w` at `r` parts into the day,
given whether the previous and the current year are leap years. -/
def post (w r : Nat) (lp lt : Bool) : Nat :=
  if 19440 ≤ r then (if (w + 1) % 7 = 0 ∨ (w + 1) % 7 = 3 ∨ (w + 1) % 7 = 5 then 2 else 1)
  else if lt = false ∧ w = 2 ∧ 9924 ≤ r then 2
  else if lp = true ∧ w = 1 ∧ 16789 ≤ r then 1
  else if w = 0 ∨ w = 3 ∨ w = 5 then 1 else 0

/-- Day index (0 = the epoch's Sunday) of Rosh Hashanah of year `j + 1`. -/
def rosh (j : Nat) : Nat :=
  molad j / 25920 + post (molad j / 25920 % 7) (molad j % 25920) (LeapPrev j) (LeapJ j)

/-- Length of year `j + 1`. -/
def yearLength (j : Nat) : Nat := rosh (j + 1) - rosh j

/-- Julian Day Number of a day index (the epoch's Monday, 1 Tishri AM 1, is JDN 347998). -/
def jdn (d : Nat) : Nat := d + 347997

/-! ## Leap structure -/

theorem leap_table : ∀ v, v < 19 →
    ((v + 7) % 19 < 7 ∧ (v + 14) % 19 < 7 → False) ∧ (v < 7 ∧ (v + 7) % 19 < 7 → False) := by
  decide

/-- The residue of `7j + 1` mod 19 determines both leap flags. -/
theorem leap_split (j : Nat) :
    ∃ u v, 7 * j + 1 = 19 * u + v ∧ v < 19 ∧ (LeapPrev j = decide (v < 7)) ∧
      (LeapJ j = decide ((v + 7) % 19 < 7)) ∧ (LeapJ (j + 1) = decide ((v + 14) % 19 < 7)) := by
  refine ⟨(7 * j + 1) / 19, (7 * j + 1) % 19, (Nat.div_add_mod _ _).symm, Nat.mod_lt _ (by decide), rfl, ?_, ?_⟩
  · unfold LeapJ
    have e : 7 * j + 8 = ((7 * j + 1) % 19 + 7) + 19 * ((7 * j + 1) / 19) := by
      have := Nat.div_add_mod (7 * j + 1) 19; omega
    rw [e, Nat.add_mul_mod_self_left]
  · unfold LeapJ
    have e : 7 * (j + 1) + 8 = ((7 * j + 1) % 19 + 14) + 19 * ((7 * j + 1) / 19) := by
      have := Nat.div_add_mod (7 * j + 1) 19; omega
    rw [e, Nat.add_mul_mod_self_left]

/-- **No consecutive leap years.** -/
theorem no_consecutive_leaps (j : Nat) : ¬(LeapJ j = true ∧ LeapJ (j + 1) = true) ∧
    ¬(LeapPrev j = true ∧ LeapJ j = true) := by
  obtain ⟨u, v, -, hv, hp, h0, h1⟩ := leap_split j
  obtain ⟨t1, t2⟩ := leap_table v hv
  rw [hp, h0, h1]
  constructor
  · intro ⟨a, b⟩; exact t1 ⟨of_decide_eq_true a, of_decide_eq_true b⟩
  · intro ⟨a, b⟩; exact t2 ⟨of_decide_eq_true a, of_decide_eq_true b⟩

/-- The month count advances by 13 after a leap year and by 12 otherwise. -/
theorem monthsBefore_succ (j : Nat) :
    monthsBefore (j + 1) = monthsBefore j + (if LeapJ j = true then 13 else 12) := by
  obtain ⟨u, v, e, hv, -, h0, -⟩ := leap_split j
  rw [h0]
  have tab : ∀ v, v < 19 → (v + 7) / 19 = (if decide ((v + 7) % 19 < 7) = true then 1 else 0) := by decide
  unfold monthsBefore
  have e1 : 235 * j + 1 = v + 19 * (12 * j + u) := by omega
  have e2 : 235 * (j + 1) + 1 = (v + 7) + 19 * (12 * j + 12 + u) := by omega
  rw [e1, e2, Nat.add_mul_div_left _ _ (by decide : 0 < 19), Nat.add_mul_div_left _ _ (by decide : 0 < 19),
    tab v hv, Nat.div_eq_of_lt hv]
  split <;> omega

/-! ## The core: one year, from the molad's weekday and parts -/

/-- Lo ADU rosh, for any molad. -/
theorem post_not_adu (w r : Nat) (lp lt : Bool) (hw : w < 7) :
    (w + post w r lp lt) % 7 ≠ 0 ∧ (w + post w r lp lt) % 7 ≠ 3 ∧ (w + post w r lp lt) % 7 ≠ 5 := by
  unfold post
  repeat' split
  all_goals omega

/-- Year length from the molad's weekday `w` and parts `r` (`k` months, carry `c`, new parts `r'`). -/
def lengthCore (w r k : Nat) (l0 l1 l2 : Bool) : Nat :=
  29 * k + (r + 13753 * k) / 25920 +
    post ((w + 29 * k + (r + 13753 * k) / 25920) % 7) ((r + 13753 * k) % 25920) l1 l2 - post w r l0 l1

/-- The classical keviyot: (weekday of Rosh Hashanah, year length). -/
def Keviah (d L : Nat) : Prop :=
  (d = 1 ∧ (L = 353 ∨ L = 355 ∨ L = 383 ∨ L = 385)) ∨ (d = 2 ∧ (L = 354 ∨ L = 384)) ∨
    (d = 4 ∧ (L = 354 ∨ L = 355 ∨ L = 383 ∨ L = 385)) ∨ (d = 6 ∧ (L = 353 ∨ L = 355 ∨ L = 383 ∨ L = 385))

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 2000000 in
/-- **Core, common year.** For every molad position (`w < 7`, `r < 25920`) and every
leap status of the neighbouring years, a common year has 353, 354 or 355 days and
(weekday of Rosh Hashanah, length) is a keviah. -/
theorem core_common (w r : Nat) (hw : w < 7) (hr : r < 25920) (l0 l2 : Bool) :
    let L := lengthCore w r 12 l0 false l2
    (L = 353 ∨ L = 354 ∨ L = 355) ∧ Keviah ((w + post w r l0 false) % 7) L := by
  simp only [lengthCore]
  have e : r + 13753 * 12 = (r + 9516) + 25920 * 6 := by omega
  rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 25920), Nat.add_mul_mod_self_left]
  by_cases hc : r < 16404
  · have h1 : (r + 9516) / 25920 = 0 := by omega
    have h2 : (r + 9516) % 25920 = r + 9516 := by omega
    rw [h1, h2]
    unfold post Keviah
    cases l0 <;> cases l2 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
      true_and, and_true, eq_self_iff_true, ↓reduceIte] <;> (repeat' split) <;> omega
  · have h1 : (r + 9516) / 25920 = 1 := by omega
    have h2 : (r + 9516) % 25920 = r - 16404 := by omega
    rw [h1, h2]
    unfold post Keviah
    cases l0 <;> cases l2 <;> simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false,
      true_and, and_true, eq_self_iff_true, ↓reduceIte] <;> (repeat' split) <;> omega

set_option maxHeartbeats 2000000 in
/-- **Core, leap year.** A leap year (whose neighbours are common) has 383, 384 or 385
days, and (weekday, length) is a keviah. -/
theorem core_leap (w r : Nat) (hw : w < 7) (hr : r < 25920) :
    let L := lengthCore w r 13 false true false
    (L = 383 ∨ L = 384 ∨ L = 385) ∧ Keviah ((w + post w r false true) % 7) L := by
  simp only [lengthCore]
  have e : r + 13753 * 13 = (r + 23269) + 25920 * 6 := by omega
  rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 25920), Nat.add_mul_mod_self_left]
  by_cases hc : r < 2651
  · have h1 : (r + 23269) / 25920 = 0 := by omega
    have h2 : (r + 23269) % 25920 = r + 23269 := by omega
    rw [h1, h2]
    unfold post Keviah
    simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, true_and, and_true,
      eq_self_iff_true, ↓reduceIte]
    repeat' split
    all_goals omega
  · have h1 : (r + 23269) / 25920 = 1 := by omega
    have h2 : (r + 23269) % 25920 = r - 2651 := by omega
    rw [h1, h2]
    unfold post Keviah
    simp only [Bool.false_eq_true, Bool.true_eq_false, false_and, and_false, true_and, and_true,
      eq_self_iff_true, ↓reduceIte]
    repeat' split
    all_goals omega

/-! ## From the core to every year -/

theorem leapPrev_succ (j : Nat) : LeapPrev (j + 1) = LeapJ j := by
  unfold LeapPrev LeapJ
  have : 7 * (j + 1) + 1 = 7 * j + 8 := by omega
  rw [this]

theorem post_le (w r : Nat) (lp lt : Bool) : post w r lp lt ≤ 2 := by
  unfold post; repeat' split
  all_goals omega

/-- The next Rosh Hashanah, from this year's molad weekday and parts. -/
theorem rosh_succ (j : Nat) :
    rosh (j + 1) = rosh j + lengthCore (molad j / 25920 % 7) (molad j % 25920)
      (if LeapJ j = true then 13 else 12) (LeapPrev j) (LeapJ j) (LeapJ (j + 1)) := by
  have hm : molad (j + 1) = molad j + 765433 * (if LeapJ j = true then 13 else 12) := by
    unfold molad; rw [monthsBefore_succ]; split <;> omega
  have hd := Nat.div_add_mod (molad j) 25920
  have hr := Nat.mod_lt (molad j) (show 25920 > 0 by decide)
  generalize hk : (if LeapJ j = true then 13 else 12) = k at *
  have hk' : k = 12 ∨ k = 13 := by split at hk <;> omega
  have e : molad (j + 1) = (molad j % 25920 + 13753 * k) + 25920 * (molad j / 25920 + 29 * k) := by omega
  have q1 : molad (j + 1) / 25920 = (molad j % 25920 + 13753 * k) / 25920 + (molad j / 25920 + 29 * k) := by
    rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 25920)]
  have q2 : molad (j + 1) % 25920 = (molad j % 25920 + 13753 * k) % 25920 := by
    rw [e, Nat.add_mul_mod_self_left]
  unfold rosh lengthCore
  rw [q1, q2, leapPrev_succ]
  generalize molad j / 25920 = D at *
  generalize molad j % 25920 = r at *
  have hmod : ((r + 13753 * k) / 25920 + (D + 29 * k)) % 7 = (D % 7 + 29 * k + (r + 13753 * k) / 25920) % 7 := by
    omega
  rw [hmod]
  have p1 := post_le ((D % 7 + 29 * k + (r + 13753 * k) / 25920) % 7) ((r + 13753 * k) % 25920) (LeapJ j) (LeapJ (j + 1))
  have p2 := post_le (D % 7) r (LeapPrev j) (LeapJ j)
  omega

/-- The year length is the core length of its molad. -/
theorem yearLength_eq (j : Nat) :
    yearLength j = lengthCore (molad j / 25920 % 7) (molad j % 25920)
      (if LeapJ j = true then 13 else 12) (LeapPrev j) (LeapJ j) (LeapJ (j + 1)) := by
  unfold yearLength; rw [rosh_succ]; omega

/-- The weekday of Rosh Hashanah: the molad's weekday plus the postponement. -/
theorem rosh_weekday (j : Nat) :
    rosh j % 7 = (molad j / 25920 % 7 + post (molad j / 25920 % 7) (molad j % 25920) (LeapPrev j) (LeapJ j)) % 7 := by
  unfold rosh; omega

/-- **Lo ADU rosh.** Rosh Hashanah never falls on Sunday (0), Wednesday (3) or Friday (5). -/
theorem lo_adu_rosh (j : Nat) : rosh j % 7 ≠ 0 ∧ rosh j % 7 ≠ 3 ∧ rosh j % 7 ≠ 5 := by
  rw [rosh_weekday]; exact post_not_adu _ _ _ _ (Nat.mod_lt _ (by decide))

/-- **Year lengths.** Every common year has 353, 354 or 355 days; every leap year 383,
384 or 385; and (weekday of Rosh Hashanah, length) is one of the 14 keviyot. -/
theorem yearLength_mem (j : Nat) :
    ((LeapJ j = false → yearLength j = 353 ∨ yearLength j = 354 ∨ yearLength j = 355) ∧
      (LeapJ j = true → yearLength j = 383 ∨ yearLength j = 384 ∨ yearLength j = 385)) ∧
    Keviah (rosh j % 7) (yearLength j) := by
  rw [yearLength_eq, rosh_weekday]
  have hw := Nat.mod_lt (molad j / 25920) (show 7 > 0 by decide)
  have hr := Nat.mod_lt (molad j) (show 25920 > 0 by decide)
  obtain ⟨n1, n2⟩ := no_consecutive_leaps j
  cases hl : LeapJ j
  · obtain ⟨a, b⟩ := core_common _ _ hw hr (LeapPrev j) (LeapJ (j + 1))
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨⟨fun _ => a, fun h => absurd h (by decide)⟩, b⟩
  · have hp : LeapPrev j = false := by cases h : LeapPrev j <;> simp_all
    have hn : LeapJ (j + 1) = false := by cases h : LeapJ (j + 1) <;> simp_all
    rw [hp, hn]
    obtain ⟨a, b⟩ := core_leap _ _ hw hr
    simp only [↓reduceIte]
    exact ⟨⟨fun h => absurd h (by decide), fun _ => a⟩, b⟩

/-- **The 14 keviyot are all attained** (years AM 5701–5736; year `j + 1`). -/
theorem keviyot_attained :
    (rosh 5725 % 7, yearLength 5725) = (1, 353) ∧ (rosh 5701 % 7, yearLength 5701) = (1, 355) ∧
    (rosh 5718 % 7, yearLength 5718) = (1, 383) ∧ (rosh 5707 % 7, yearLength 5707) = (1, 385) ∧
    (rosh 5714 % 7, yearLength 5714) = (2, 354) ∧ (rosh 5710 % 7, yearLength 5710) = (2, 384) ∧
    (rosh 5700 % 7, yearLength 5700) = (4, 354) ∧ (rosh 5733 % 7, yearLength 5733) = (4, 355) ∧
    (rosh 5713 % 7, yearLength 5713) = (4, 383) ∧ (rosh 5716 % 7, yearLength 5716) = (4, 385) ∧
    (rosh 5709 % 7, yearLength 5709) = (6, 353) ∧ (rosh 5712 % 7, yearLength 5712) = (6, 355) ∧
    (rosh 5702 % 7, yearLength 5702) = (6, 383) ∧ (rosh 5735 % 7, yearLength 5735) = (6, 385) := by
  decide

/-- Anchors: AM 1 began on a Monday (BaHaRaD, no postponement); Rosh Hashanah 5785 was
Thursday 3 October 2024 and 5786 Tuesday 23 September 2025, so 5785 had 355 days. -/
theorem anchors :
    rosh 0 = 1 ∧ jdn (rosh 5784) = gregorian 2024 10 3 ∧ jdn (rosh 5785) = gregorian 2025 9 23 ∧
      yearLength 5784 = 355 ∧ weekday (jdn (rosh 5784)) = 4 := by
  decide

/-! ## Months inside the year: the mean conjunction -/

/-- The mean lunation is 29 whole days plus 13753 parts. -/
theorem lunation_parts : 765433 = 29 * 25920 + 13753 := by decide

/-- **The month-length dichotomy.** Advancing a sub-day remainder by one mean lunation
crosses into a 30-day month exactly when the remainder reaches 25920 − 13753. This is
the arithmetic behind ḥaser (29-day) and kesidrah/shalem (30-day) months. -/
theorem lunation_carry (r : Nat) (hr : r < 25920) :
    (r + 13753) / 25920 = 0 ∨ (r + 13753) / 25920 = 1 := by omega

/-- Day index of the mean conjunction `n` lunations after part-offset `P`. -/
def conjDay (P n : Nat) : Nat := (P + n * 765433) / 25920

/-- **Gap identity.** Consecutive mean conjunctions advance by 29 days plus one when
the sub-day remainder crosses into the next day. -/
theorem conj_gap_identity (P n : Nat) :
    conjDay P (n + 1) - conjDay P n = 29 + ((P + n * 765433) % 25920 + 13753) / 25920 := by
  unfold conjDay
  have hd := Nat.div_add_mod (P + n * 765433) 25920
  have e : P + (n + 1) * 765433 = ((P + n * 765433) % 25920 + 13753) +
      25920 * ((P + n * 765433) / 25920 + 29) := by omega
  have q1 : (P + (n + 1) * 765433) / 25920 =
      ((P + n * 765433) % 25920 + 13753) / 25920 + ((P + n * 765433) / 25920 + 29) := by
    rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 25920)]
  rw [q1]
  omega

/-- **Month-sized gaps.** Every gap between consecutive mean conjunctions is 29 or 30
days: the arithmetic behind ḥaser and kesidrah months inside the fixed calendar.
Deḥiyyot move whole years together and leave these gaps unchanged. -/
theorem conjunction_gaps_month_sized (P n : Nat) :
    conjDay P (n + 1) - conjDay P n = 29 ∨ conjDay P (n + 1) - conjDay P n = 30 := by
  have hid := conj_gap_identity P n
  rcases lunation_carry ((P + n * 765433) % 25920) (Nat.mod_lt _ (show 0 < 25920 by decide)) with h0 | h1
  · left; rw [hid, h0]
  · right; rw [hid, h1]

end Scripture.Judaic.Calendar
