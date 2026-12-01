import Scripture.Core.Calendar.JDN

/-!
# Layer 1 — The computus: Easter in the Gregorian and Julian calendars

Easter is the first Sunday after the paschal full moon, itself fixed by
tables rather than by astronomy.  This module states three standard integer
algorithms exactly as they are usually printed and proves facts about them
**for every year**, not by enumeration:

* `gregorianEaster` — the "anonymous Gregorian" algorithm (Meeus–Jones–Butcher);
* `julianEaster` — Meeus's Julian algorithm (the Orthodox computus);
* `gaussEaster` — Gauss's algorithm, with its two exceptions.

General results:

* `gregorianEaster_range`, `julianEaster_range` — Easter always falls between
  22 March and 25 April (Gregorian, resp. Julian, reckoning);
* `gregorianEaster_sunday`, `julianEaster_sunday` — the date is a Sunday,
  checked against the independent Julian-Day-Number weekday of
  `Scripture.Core.Calendar.JDN`; the proof shows that the Sunday letter
  `l` exactly cancels the epact `h` modulo 7;
* `gauss_agrees` — Gauss's formulation agrees with the anonymous one for every
  year 1583–4099 (kernel-checked by `decide`).

Examples: Gregorian Easter 1818 and 2285 fall on the earliest date (22 March),
2038 on the latest (25 April); in 2024 the Orthodox Easter (22 April Julian)
was 5 May Gregorian.

Not modelled: the astronomical new moon, the medieval Dionysian tables, and
the ecclesiastical rules that select between calendars.  The Gregorian rule
is stated for every natural-number year; it is historically in force from
1583.

Layer: **L1** (rule systems over a liturgical calendar).
-/

namespace Scripture.Christian.Computus

open Scripture.Core.Calendar.JDN

/-! ## The algorithms, as printed -/

/-- Anonymous Gregorian algorithm (Meeus–Jones–Butcher): `(month, day)`. -/
def gregorianEaster (Y : Nat) : Nat × Nat :=
  let a := Y % 19
  let b := Y / 100
  let c := Y % 100
  let d := b / 4
  let e := b % 4
  let f := (b + 8) / 25
  let g := (b - f + 1) / 3
  let h := (19 * a + b - d - g + 15) % 30
  let i := c / 4
  let k := c % 4
  let l := (32 + 2 * e + 2 * i - h - k) % 7
  let m := (a + 11 * h + 22 * l) / 451
  let t := h + l + 114 - 7 * m
  (t / 31, t % 31 + 1)

/-- Meeus's Julian algorithm: `(month, day)` in the Julian calendar. -/
def julianEaster (Y : Nat) : Nat × Nat :=
  let a := Y % 4
  let b := Y % 7
  let c := Y % 19
  let d := (19 * c + 15) % 30
  let e := (2 * a + 4 * b + 34 - d) % 7
  let t := d + e + 114
  (t / 31, t % 31 + 1)

/-- Gauss's Gregorian algorithm with its two exceptions. -/
def gaussEaster (Y : Nat) : Nat × Nat :=
  let a := Y % 19
  let b := Y % 4
  let c := Y % 7
  let k := Y / 100
  let p := (13 + 8 * k) / 25
  let q := k / 4
  let M := (15 + k - p - q) % 30
  let N := (4 + k - q) % 7
  let d := (19 * a + M) % 30
  let e := (2 * b + 4 * c + 6 * d + N) % 7
  if d = 29 ∧ e = 6 then (4, 19)
  else if d = 28 ∧ e = 6 ∧ (11 * M + 11) % 30 < 19 then (4, 18)
  else if d + e < 10 then (3, 22 + d + e) else (4, d + e - 9)

/-! ## The paschal core -/

/-- The epact-like quantity `h` of the anonymous algorithm. -/
def epactH (Y : Nat) : Nat :=
  let b := Y / 100
  let f := (b + 8) / 25
  let g := (b - f + 1) / 3
  (19 * (Y % 19) + b - b / 4 - g + 15) % 30

/-- The Sunday letter `l` of the anonymous algorithm. -/
def sundayL (Y : Nat) : Nat :=
  (32 + 2 * (Y / 100 % 4) + 2 * (Y % 100 / 4) - epactH Y - Y % 100 % 4) % 7

/-- From `(a, h, l)` to the date: `t = h + l − 7m + 114`. -/
def paschal (a h l : Nat) : Nat × Nat :=
  let m := (a + 11 * h + 22 * l) / 451
  let t := h + l + 114 - 7 * m
  (t / 31, t % 31 + 1)

/-- Days after 22 March. -/
def shift (a h l : Nat) : Nat := h + l - 7 * ((a + 11 * h + 22 * l) / 451)

theorem gregorianEaster_eq (Y : Nat) : gregorianEaster Y = paschal (Y % 19) (epactH Y) (sundayL Y) := rfl

theorem epactH_lt (Y : Nat) : epactH Y < 30 := by unfold epactH; exact Nat.mod_lt _ (by decide)

theorem sundayL_lt (Y : Nat) : sundayL Y < 7 := by unfold sundayL; exact Nat.mod_lt _ (by decide)

theorem shift_bounds (a h l : Nat) (ha : a < 19) (hh : h < 30) (hl : l < 7) :
    shift a h l ≤ 34 ∧ 7 * ((a + 11 * h + 22 * l) / 451) ≤ h + l := by
  unfold shift; omega

theorem paschal_eq (a h l : Nat) (ha : a < 19) (hh : h < 30) (hl : l < 7) :
    paschal a h l = if shift a h l < 10 then (3, 22 + shift a h l) else (4, shift a h l - 9) := by
  have := shift_bounds a h l ha hh hl
  unfold paschal; unfold shift at *
  split <;> (apply Prod.ext <;> dsimp only <;> omega)

/-- Shape of a paschal date: 22–31 March or 1–25 April. -/
def InRange (p : Nat × Nat) : Prop :=
  (p.1 = 3 ∧ 22 ≤ p.2 ∧ p.2 ≤ 31) ∨ (p.1 = 4 ∧ 1 ≤ p.2 ∧ p.2 ≤ 25)

theorem paschal_range (a h l : Nat) (ha : a < 19) (hh : h < 30) (hl : l < 7) :
    InRange (paschal a h l) := by
  have := shift_bounds a h l ha hh hl
  rw [paschal_eq a h l ha hh hl]; unfold InRange
  split <;> dsimp only <;> omega

/-- **Range (Gregorian).** For every year, Easter falls on 22 March … 25 April. -/
theorem gregorianEaster_range (Y : Nat) : InRange (gregorianEaster Y) := by
  rw [gregorianEaster_eq]
  exact paschal_range _ _ _ (Nat.mod_lt _ (by decide)) (epactH_lt Y) (sundayL_lt Y)

/-- The paschal date as a day number: 22 March + shift. -/
theorem paschal_jdn (Y a h l : Nat) (ha : a < 19) (hh : h < 30) (hl : l < 7) :
    gregorian Y (paschal a h l).1 (paschal a h l).2 = gregorian Y 3 (22 + shift a h l) ∧
    julian Y (paschal a h l).1 (paschal a h l).2 = julian Y 3 (22 + shift a h l) := by
  rw [paschal_eq a h l ha hh hl]
  split
  · exact ⟨rfl, rfl⟩
  · next hx =>
    have e : 22 + shift a h l = (shift a h l - 9) + 31 := by omega
    rw [e, gregorian_overflow, julian_overflow]; exact ⟨rfl, rfl⟩

/-- The heart of the Sunday proof: `l` cancels `h` modulo 7 against the
weekday of 22 March, for every century `b` and year-in-century `c`. -/
theorem sunday_core (b c h : Nat) (hc : c < 100) (hh : h < 30) :
    (gregorian (100 * b + c) 3 22 + h + (32 + 2 * (b % 4) + 2 * (c / 4) - h - c % 4) % 7 + 1) % 7 = 0 := by
  have hs : 32 + 2 * (b % 4) + 2 * (c / 4) - h - c % 4 + h + c % 4 = 32 + 2 * (b % 4) + 2 * (c / 4) := by
    omega
  generalize 32 + 2 * (b % 4) + 2 * (c / 4) - h - c % 4 = s at *
  have g := gregorian_march (100 * b + c) 22
  have e1 : (100 * b + c + 4800) / 100 = b + 48 := by omega
  have e2 : (100 * b + c + 4800) / 4 = 25 * b + c / 4 + 1200 := by omega
  have e3 : (100 * b + c + 4800) / 400 = b / 4 + 12 := by omega
  rw [e1, e2, e3] at g
  generalize gregorian (100 * b + c) 3 22 = G at *
  have hb := Nat.div_add_mod b 4
  have hc4 := Nat.div_add_mod c 4
  generalize b / 4 = d at *
  generalize b % 4 = e at *
  generalize c / 4 = i at *
  generalize c % 4 = k at *
  omega

/-- **Sunday (Gregorian).** For every year, the computed date is a Sunday. -/
theorem gregorianEaster_sunday (Y : Nat) :
    weekday (gregorian Y (gregorianEaster Y).1 (gregorianEaster Y).2) = 0 := by
  rw [gregorianEaster_eq]
  have ha : Y % 19 < 19 := Nat.mod_lt _ (by decide)
  rw [(paschal_jdn Y _ _ _ ha (epactH_lt Y) (sundayL_lt Y)).1]
  have hb := shift_bounds _ _ _ ha (epactH_lt Y) (sundayL_lt Y)
  have core := sunday_core (Y / 100) (Y % 100) (epactH Y) (Nat.mod_lt _ (by decide)) (epactH_lt Y)
  have hY : 100 * (Y / 100) + Y % 100 = Y := Nat.div_add_mod Y 100
  rw [hY] at core
  have hadd := gregorian_add_day Y 22 (shift (Y % 19) (epactH Y) (sundayL Y))
  rw [hadd]
  unfold sundayL at hb ⊢
  unfold shift at hadd ⊢
  unfold weekday
  generalize gregorian Y 3 22 = G at *
  generalize epactH Y = h at *
  generalize (32 + 2 * (Y / 100 % 4) + 2 * (Y % 100 / 4) - h - Y % 100 % 4) % 7 = l at *
  omega

/-! ## Julian Easter -/

theorem julianEaster_d_le (Y : Nat) : (19 * (Y % 19) + 15) % 30 ≤ 28 := by omega

/-- **Range (Julian).** For every year, Julian Easter falls on 22 March … 25 April (Julian). -/
theorem julianEaster_range (Y : Nat) : InRange (julianEaster Y) := by
  unfold julianEaster InRange; dsimp only
  have := julianEaster_d_le Y
  generalize (19 * (Y % 19) + 15) % 30 = d at *
  have he : (2 * (Y % 4) + 4 * (Y % 7) + 34 - d) % 7 < 7 := Nat.mod_lt _ (by decide)
  generalize (2 * (Y % 4) + 4 * (Y % 7) + 34 - d) % 7 = e at *
  omega

/-- **Sunday (Julian).** For every year, Julian Easter is a Sunday. -/
theorem julianEaster_sunday (Y : Nat) :
    weekday (julian Y (julianEaster Y).1 (julianEaster Y).2) = 0 := by
  have hd := julianEaster_d_le Y
  have key : julian Y (julianEaster Y).1 (julianEaster Y).2 =
      julian Y 3 22 + ((19 * (Y % 19) + 15) % 30 + (2 * (Y % 4) + 4 * (Y % 7) + 34 - (19 * (Y % 19) + 15) % 30) % 7) := by
    unfold julianEaster; dsimp only
    generalize (19 * (Y % 19) + 15) % 30 = d at *
    have he : (2 * (Y % 4) + 4 * (Y % 7) + 34 - d) % 7 < 7 := Nat.mod_lt _ (by decide)
    generalize (2 * (Y % 4) + 4 * (Y % 7) + 34 - d) % 7 = e at *
    rw [← julian_add_day]
    by_cases hx : d + e < 10
    · have h1 : (d + e + 114) / 31 = 3 := by omega
      have h2 : (d + e + 114) % 31 + 1 = 22 + (d + e) := by omega
      rw [h1, h2]
    · have h1 : (d + e + 114) / 31 = 4 := by omega
      have h2 : 22 + (d + e) = ((d + e + 114) % 31 + 1) + 31 := by omega
      rw [h1, h2, julian_overflow]
  rw [key]
  have g := julian_march Y 22
  have e1 : (Y + 4800) / 4 = Y / 4 + 1200 := by omega
  rw [e1] at g
  have hs : 2 * (Y % 4) + 4 * (Y % 7) + 34 - (19 * (Y % 19) + 15) % 30 + (19 * (Y % 19) + 15) % 30 =
      2 * (Y % 4) + 4 * (Y % 7) + 34 := by omega
  generalize 2 * (Y % 4) + 4 * (Y % 7) + 34 - (19 * (Y % 19) + 15) % 30 = s at *
  generalize (19 * (Y % 19) + 15) % 30 = d at *
  generalize julian Y 3 22 = J at *
  unfold weekday
  have h4 := Nat.div_add_mod Y 4
  have h7 := Nat.div_add_mod Y 7
  generalize Y / 4 = q at *
  generalize Y % 4 = r at *
  generalize Y / 7 = q7 at *
  generalize Y % 7 = r7 at *
  omega

/-! ## Agreement and examples -/

set_option maxRecDepth 200000 in
/-- Gauss's formulation agrees with the anonymous algorithm for every year 1583–4099. -/
theorem gauss_agrees :
    (List.range 2517).all (fun j => gaussEaster (1583 + j) == gregorianEaster (1583 + j)) = true := by
  decide

/-- Known Gregorian dates, including the earliest (22 March) and latest (25 April) possible. -/
theorem gregorian_examples :
    gregorianEaster 2024 = (3, 31) ∧ gregorianEaster 2025 = (4, 20) ∧ gregorianEaster 2000 = (4, 23) ∧
    gregorianEaster 1818 = (3, 22) ∧ gregorianEaster 2285 = (3, 22) ∧ gregorianEaster 2038 = (4, 25) := by
  decide

/-- Orthodox Easter: 22 April 2024 (Julian) = 5 May 2024 (Gregorian); in 2025 both
calendars celebrated on the same day, 20 April (Gregorian) = 7 April (Julian). -/
theorem julian_examples :
    julianEaster 2024 = (4, 22) ∧ julian 2024 4 22 = gregorian 2024 5 5 ∧
    julianEaster 2025 = (4, 7) ∧ julian 2025 4 7 = gregorian 2025 4 20 := by
  decide

end Scripture.Christian.Computus
