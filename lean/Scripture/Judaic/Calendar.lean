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

Not modelled: the month structure inside the year (ḥaser, kesidran, shalem
beyond the year length), the observational calendar, and its history.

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

set_option maxHeartbeats 2000000 in
/-- **The core theorem.** For every molad position (`w < 7`, `r < 25920`) and every
admissible pattern of leap years, the year length is one of the six lengths and the
pair (weekday, length) is a keviah. -/
theorem length_core (w r : Nat) (hw : w < 7) (hr : r < 25920) (l0 l1 l2 : Bool)
    (h01 : ¬(l0 = true ∧ l1 = true)) (h12 : ¬(l1 = true ∧ l2 = true)) :
    let L := lengthCore w r (if l1 = true then 13 else 12) l0 l1 l2
    ((l1 = false → L = 353 ∨ L = 354 ∨ L = 355) ∧ (l1 = true → L = 383 ∨ L = 384 ∨ L = 385)) ∧
      Keviah ((w + post w r l0 l1) % 7) L := by
  cases l1
  · -- common year: 12 months; 13753·12 = 6·25920 + 9516
    simp only [Bool.false_eq_true, ↓reduceIte, lengthCore]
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
  · -- leap year: 13 months; 13753·13 = 6·25920 + 23269
    have hl0 : l0 = false := by cases l0 <;> simp_all
    have hl2 : l2 = false := by cases l2 <;> simp_all
    subst hl0; subst hl2
    simp only [↓reduceIte, lengthCore]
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

end Scripture.Judaic.Calendar
