import Scripture.Judaic.Calendar

/-!
# Layer 1 — The 19-year cycle of the fixed Hebrew calendar

`Judaic/Calendar.lean` proves facts about *each* year (lo ADU rosh, year
lengths, keviyot).  This module proves the *cycle* structure of the same
arithmetic calendar, reusing its definitions:

* `leap_period`, `leapPrev_period` — the leap rule `(7j + 8) mod 19 < 7`
  is periodic with period 19;
* `leap_count_cycle` — **every window of 19 years contains exactly 7 leap
  years**: as `k` runs through `0 … 18`, the residues `v + 7k` run through
  all of `ℤ/19` (7 is invertible mod 19), so exactly the seven residues
  below 7 occur;
* `leap_years_cycle` — the leap years of the first cycle: AM years 3, 6, 8,
  11, 14, 17, 19;
* `months_cycle` — nineteen years contain exactly 235 months,
  `12 × 19 + 7 = 235`, the Metonic count;
* `molad_cycle`, `molad_cycle_parts` — the molad of Tishri advances by
  exactly 235 mean lunations per cycle: `765433 × 235` parts = 6939 days
  and 17875 parts (16 h 33 m 1 part), the day carry being decided by the
  molad's parts;
* `metonic_drift` — 235 mean lunations fall 1565 parts short of 6939 days
  18 hours, the mean length of 19 Julian years (`19 × 365.25` days).

Every proof is computational: one bounded `decide` over the 19 residues
(`count_residue`) and linear arithmetic (`omega`) elsewhere; nothing is
proved by enumerating years.

Not modelled: the distribution of year lengths and Rosh Hashanah weekdays
over a cycle (they vary with the deḥiyyot), the observational calendar,
and its history.

Layer: **L1** (rule systems over a liturgical calendar).
-/

namespace Scripture.Judaic.Cycle

open Scripture.Judaic.Calendar

/-! ## The leap structure is 19-periodic -/

/-- **Period.** The leap rule repeats every 19 years:
`7(j + 19) + 8 = (7j + 8) + 19 · 7`. -/
theorem leap_period (j : Nat) : LeapJ (j + 19) = LeapJ j := by
  unfold LeapJ
  have e : 7 * (j + 19) + 8 = (7 * j + 8) + 19 * 7 := by omega
  rw [e, Nat.add_mul_mod_self_left]

/-- The same period for the previous year's leap flag. -/
theorem leapPrev_period (j : Nat) : LeapPrev (j + 19) = LeapPrev j := by
  unfold LeapPrev
  have e : 7 * (j + 19) + 1 = (7 * j + 1) + 19 * 7 := by omega
  rw [e, Nat.add_mul_mod_self_left]

/-- The leap status of year `j + k` is decided by the residue
`v = (7j + 8) mod 19` alone. -/
theorem leap_shift (j k : Nat) :
    LeapJ (j + k) = decide (((7 * j + 8) % 19 + 7 * k) % 19 < 7) := by
  unfold LeapJ
  have e : 7 * (j + k) + 8 = ((7 * j + 8) % 19 + 7 * k) + 19 * ((7 * j + 8) / 19) := by
    have := Nat.div_add_mod (7 * j + 8) 19; omega
  rw [e, Nat.add_mul_mod_self_left]

/-! ## Seven leap years per cycle -/

/-- For every residue `v < 19`, the 19 values `(v + 7k) mod 19` with
`k < 19` hit the seven residues below 7 exactly once each. -/
theorem count_residue : ∀ v, v < 19 →
    (List.range 19).countP (fun k => decide ((v + 7 * k) % 19 < 7)) = 7 := by
  decide

/-- **Every window of 19 years contains exactly 7 leap years.** -/
theorem leap_count_cycle (j : Nat) :
    (List.range 19).countP (fun k => LeapJ (j + k)) = 7 := by
  have hf : (fun k => LeapJ (j + k))
      = (fun k => decide (((7 * j + 8) % 19 + 7 * k) % 19 < 7)) := by
    funext k; exact leap_shift j k
  rw [hf]
  exact count_residue ((7 * j + 8) % 19) (Nat.mod_lt _ (by decide))

/-- The leap years of the first cycle, 0-based: AM years 3, 6, 8, 11, 14,
17 and 19. -/
theorem leap_years_cycle :
    (List.range 19).filter LeapJ = [2, 5, 7, 10, 13, 16, 18] := by
  decide

/-! ## The Metonic count and the molad -/

/-- **Metonic count.** Nineteen years contain exactly 235 months,
`12 × 19 + 7 = 235`. -/
theorem months_cycle (j : Nat) : monthsBefore (j + 19) = monthsBefore j + 235 := by
  unfold monthsBefore
  have e : 235 * (j + 19) + 1 = (235 * j + 1) + 19 * 235 := by omega
  rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 19)]

/-- **Molad advance.** The molad of Tishri of year `j + 19` falls exactly
235 mean lunations (765433 parts each) after that of year `j`. -/
theorem molad_cycle (j : Nat) : molad (j + 19) = molad j + 765433 * 235 := by
  unfold molad
  rw [months_cycle]
  omega

/-- The advance in days and parts: `765433 × 235 = 6939 × 25920 + 17875`,
that is 6939 days and 17875 parts (16 h 33 m 1 part). -/
theorem advance_parts : 765433 * 235 = 6939 * 25920 + 17875 := by decide

/-- **Molad advance, decomposed.** The day index of the molad grows by 6939
plus a carry decided by the molad's parts (`r + 17875 ≥ 25920`, i.e.
`r ≥ 8045`); the parts advance by 17875 modulo the day. -/
theorem molad_cycle_parts (j : Nat) :
    molad (j + 19) / 25920 = molad j / 25920 + 6939 + (if molad j % 25920 < 8045 then 0 else 1) ∧
    molad (j + 19) % 25920 = (molad j % 25920 + 17875) % 25920 := by
  have hd := Nat.div_add_mod (molad j) 25920
  have hr := Nat.mod_lt (molad j) (show 25920 > 0 by decide)
  generalize molad j / 25920 = D at *
  generalize molad j % 25920 = r at *
  have e : molad (j + 19) = (r + 17875) + 25920 * (D + 6939) := by
    rw [molad_cycle]; omega
  have hq : (r + 17875) / 25920 = (if r < 8045 then 0 else 1) := by
    split <;> omega
  rw [e, Nat.add_mul_div_left _ _ (by decide : 0 < 25920), hq, Nat.add_mul_mod_self_left]
  constructor
  · exact Nat.add_comm _ _
  · rfl

/-- **Metonic drift.** 235 mean lunations fall 1565 parts short of 6939 days
18 hours, the mean length of 19 Julian years (`19 × 365.25` days); 1565
parts are about 1 h 27 m. -/
theorem metonic_drift : 235 * 765433 + 1565 = 6939 * 25920 + 19440 := by decide

end Scripture.Judaic.Cycle