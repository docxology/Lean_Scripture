import Scripture.Core.Calendar.JDN
import Scripture.Islamic.Hijri

/-!
# Layer 1 — Wider tabular Hijri schemes and the observed/tabular divergence

`Scripture.Islamic.Hijri` certifies one tabular scheme: the stride-11 family
`(offset + 11y) mod 30 < 11`, whose members differ only in the leap-pattern
phase and the epoch, with the civil (Friday) member worked out in full.  This
module widens the family and separates the arithmetic calendar from
observation.

**What is formalized.**

* A tabular *variant* is any 30-year leap-residue set with an epoch on the day
  axis (`Variant`).  Its leap predicate depends only on the year modulo the
  cycle (`Variant.isLeap_mod`, `Variant.isLeap_periodic`); its day count is
  `354 j` plus one day per leap year so far (`Variant.daysBefore`), and thirty
  years add `10620` days plus one day per leap year of the window
  (`daysBefore_add_cycle`).
* Two moved-leap-year variants: `movedOne` moves one leap year (year 2 to year
  3 of the cycle) and `movedTwo` moves two (2 to 3 and 26 to 27).  Each keeps
  exactly eleven leap years per cycle (`movedOne_leapCount`,
  `movedTwo_leapCount`, with the full leap-year lists `movedOne_leapYears`,
  `movedTwo_leapYears`), eleven in *every* window of thirty consecutive years
  (`movedOne_leap_in_window`, `movedTwo_leap_in_window`), and the certified
  cycle length of `10631` days (`movedOne_cycle`, `movedTwo_cycle`).  The
  standard member of the family reproduces the certified Friday scheme's leap
  pattern year for year (`standard_leap_matches_friday`), while no phase of the
  stride-11 family reproduces a moved pattern (`movedOne_not_stride11`,
  `movedTwo_not_stride11`): the family strictly contains the certified one, and
  the moved variants share its civil epoch (`movedOne_epoch`, `movedTwo_epoch`).
* Observation is modelled *structurally*: an observation is a decision on the
  evening following a day number, and the observed month start is the first
  declared sighting in a band of `k` days on either side of the tabular start
  (clamped at the epoch), or the band's last evening if none is declared
  (`observedStart`).  `divergence_le` bounds the divergence of the observed
  start from the tabular start by `k` days and `divergence_band_two` is the
  standard one-or-two-day band; the bound is attained at both ends
  (`observedStart_first`, `observedStart_last`).  `observedMonthStart` applies
  the same bound to any certified scheme's month start, and
  `muharram_1447_anchor` reads off the numbers for Muḥarram 1447 AH.

**What is deliberately structural.**

No astronomy is modelled and no sighting criterion is claimed: the visibility
decision is an uninterpreted parameter, and the band is a bounded-offset
relation, not a predicted sighting.  The moved variants are structural members
of the 30-year family; historical attestation of a particular moved pattern
requires sourced parameters, as does any scheme whose *cycle length* differs
(the Persian 33-year cycle), which would change the closed-form inverse.  The
inverse `fromDays` of `Hijri` is certified for the offset-14 pattern only and is
not re-derived for the moved variants; only the forward day count and the cycle
arithmetic are given here.

Layer: **L1** (rule systems over a liturgical calendar).
-/

namespace Scripture.Islamic.HijriSchemes

open Scripture.Islamic.Hijri Scripture.Core.Calendar.JDN

/-- Pointwise-equal Bool predicates give equal filters. -/
theorem list_filter_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx)), h a List.mem_cons_self]

/-- A tabular variant: a 30-year leap-residue set and an epoch on the day axis.
The residues are read modulo 30, so the leap pattern repeats with the cycle. -/
structure Variant where
  residues : List Nat
  epochJDN : Nat

namespace Variant

/-- Leap years of a variant: `y` is leap when `y % 30` is one of the residues. -/
def IsLeap (v : Variant) (y : Nat) : Bool := v.residues.any (fun r => y % 30 == r)

/-- The leap predicate depends only on the year modulo the cycle. -/
theorem isLeap_mod (v : Variant) (y : Nat) : v.IsLeap y = v.IsLeap (y % 30) := by
  unfold IsLeap
  rw [Nat.mod_mod]

/-- The leap predicate is periodic with the 30-year cycle. -/
theorem isLeap_periodic (v : Variant) (y : Nat) : v.IsLeap (y + 30) = v.IsLeap y := by
  have h : (y + 30) % 30 = y % 30 := by omega
  rw [isLeap_mod, h, ← isLeap_mod]

/-- Days before year `j + 1`: 354 per year plus one day per leap year so far. -/
def daysBefore (v : Variant) (j : Nat) : Nat :=
  354 * j + ((List.range j).filter (fun y => v.IsLeap (y + 1))).length

/-- Days elapsed since 1 Muḥarram 1 AH of the variant.  The month offsets
`monthBefore` of the certified scheme are shared: the variants move leap years,
not month boundaries. -/
def toDays (v : Variant) (j i t : Nat) : Nat := daysBefore v j + monthBefore i + t

/-- 1-based interface of the variant: year `y`, month `m`, day `d`. -/
def toJDN (v : Variant) (y m d : Nat) : Nat := v.epochJDN + toDays v (y - 1) (m - 1) (d - 1)

/-- The leap count of a window depends only on the phase of its first year. -/
theorem window_phase (v : Variant) (j : Nat) :
    ((List.range 30).filter (fun i => v.IsLeap (j + i + 1))).length =
      ((List.range 30).filter (fun i => v.IsLeap ((j + 1) % 30 + i))).length := by
  apply congrArg List.length
  apply list_filter_congr
  intro i _
  unfold IsLeap
  rw [show (j + i + 1) % 30 = ((j + 1) % 30 + i) % 30 by omega]

end Variant

/-- Thirty years add `10620` days plus one day per leap year of the window; for
a variant with eleven leap years in every window this is the cycle `10631`. -/
theorem daysBefore_add_cycle (v : Variant) (j : Nat) :
    v.daysBefore (j + 30) =
      v.daysBefore j + 10620 + ((List.range 30).filter (fun i => v.IsLeap (j + i + 1))).length := by
  unfold Variant.daysBefore
  rw [List.range_add, List.filter_append, List.length_append]
  have hm : (((List.range 30).map (fun x => j + x)).filter (fun y => v.IsLeap (y + 1))).length =
      ((List.range 30).filter (fun i => v.IsLeap (j + i + 1))).length := by
    rw [List.filter_map, List.length_map]
    apply congrArg List.length
    apply list_filter_congr
    intro i _
    rfl
  rw [hm]
  omega

/-! ## Two moved-leap-year variants -/

/-- The standard leap-residue set: years 2, 5, 7, … of the cycle. -/
def standard : Variant := { residues := [2, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29], epochJDN := 1948440 }

/-- One leap year moved: from year 2 to year 3 of the cycle. -/
def movedOne : Variant := { residues := [3, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29], epochJDN := 1948440 }

/-- Two leap years moved: from 2 to 3 and from 26 to 27 of the cycle. -/
def movedTwo : Variant := { residues := [3, 5, 7, 10, 13, 16, 18, 21, 24, 27, 29], epochJDN := 1948440 }

/-- The leap years of one cycle, 1-based, as a computed list. -/
def leapYears (v : Variant) : List Nat :=
  ((List.range 30).map (fun i => i + 1)).filter v.IsLeap

theorem standard_leapYears : leapYears standard = [2, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29] := by decide
theorem movedOne_leapYears : leapYears movedOne = [3, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29] := by decide
theorem movedTwo_leapYears : leapYears movedTwo = [3, 5, 7, 10, 13, 16, 18, 21, 24, 27, 29] := by decide

/-- The moved variants keep exactly eleven leap years per cycle, matching their
specification. -/
theorem movedOne_leapCount : (leapYears movedOne).length = 11 := by decide
theorem movedTwo_leapCount : (leapYears movedTwo).length = 11 := by decide

theorem movedOne_phase : ∀ b < 30, ((List.range 30).filter (fun i => movedOne.IsLeap (b + i))).length = 11 := by decide
theorem movedTwo_phase : ∀ b < 30, ((List.range 30).filter (fun i => movedTwo.IsLeap (b + i))).length = 11 := by decide

/-- Eleven leap years in *every* window of thirty consecutive years. -/
theorem movedOne_leap_in_window (j : Nat) :
    ((List.range 30).filter (fun i => movedOne.IsLeap (j + i + 1))).length = 11 := by
  rw [Variant.window_phase movedOne j]
  exact movedOne_phase ((j + 1) % 30) (Nat.mod_lt _ (by decide))

theorem movedTwo_leap_in_window (j : Nat) :
    ((List.range 30).filter (fun i => movedTwo.IsLeap (j + i + 1))).length = 11 := by
  rw [Variant.window_phase movedTwo j]
  exact movedTwo_phase ((j + 1) % 30) (Nat.mod_lt _ (by decide))

/-- Thirty years of a moved variant add exactly `10631` days, as for the
certified scheme. -/
theorem movedOne_cycle (j : Nat) :
    movedOne.daysBefore (j + 30) = movedOne.daysBefore j + 10631 := by
  rw [daysBefore_add_cycle, movedOne_leap_in_window]

theorem movedTwo_cycle (j : Nat) :
    movedTwo.daysBefore (j + 30) = movedTwo.daysBefore j + 10631 := by
  rw [daysBefore_add_cycle, movedTwo_leap_in_window]

/-- The standard member reproduces the certified Friday scheme's leap pattern. -/
theorem standard_phase : ∀ r < 30, standard.IsLeap r = decide (friday.IsLeap r) := by decide

theorem standard_leap_matches_friday (y : Nat) :
    standard.IsLeap y = decide (friday.IsLeap y) := by
  have h1 : standard.IsLeap y = standard.IsLeap (y % 30) := Variant.isLeap_mod standard y
  have h2 : decide (friday.IsLeap y) = decide (friday.IsLeap (y % 30)) := by
    show decide ((14 + 11 * y) % 30 < 11) = decide ((14 + 11 * (y % 30)) % 30 < 11)
    rw [show (14 + 11 * y) % 30 = (14 + 11 * (y % 30)) % 30 by omega]
  rw [h1, h2]
  exact standard_phase (y % 30) (Nat.mod_lt _ (by decide))

/-- No phase of the stride-11 family reproduces a moved pattern: the new family
is strictly wider than the certified one. -/
theorem movedOne_not_stride11 :
    ∀ b < 30, ∃ y < 30, movedOne.IsLeap y ≠ decide ((b + 11 * y) % 30 < 11) := by decide
theorem movedTwo_not_stride11 :
    ∀ b < 30, ∃ y < 30, movedTwo.IsLeap y ≠ decide ((b + 11 * y) % 30 < 11) := by decide

/-- The moved variants share the civil epoch on the day axis: 1 Muḥarram 1 AH
is Friday 16 July 622 (Julian), JDN 1948440, as for the certified scheme. -/
theorem movedOne_epoch : movedOne.toJDN 1 1 1 = julian 622 7 16 := by decide
theorem movedTwo_epoch : movedTwo.toJDN 1 1 1 = julian 622 7 16 := by decide

/-! ## Observed against tabular: a bounded divergence -/

/-- Search a window of `n` evenings from `lo` for the first declared sighting;
if the window closes with none, the result is its last evening. -/
def searchFrom (vis : Nat → Bool) (lo : Nat) : Nat → Nat
  | 0 => lo
  | n + 1 => if vis lo then lo else searchFrom vis (lo + 1) n

/-- The result of the band search lies inside the searched window. -/
theorem searchFrom_bounded (vis : Nat → Bool) (lo n : Nat) :
    lo ≤ searchFrom vis lo n ∧ searchFrom vis lo n ≤ lo + n := by
  induction n generalizing lo with
  | zero => simp [searchFrom]
  | succ n ih =>
    simp only [searchFrom]
    split
    · omega
    · have := ih (lo + 1); omega

/-- A sighting on the window's first evening returns that evening. -/
theorem searchFrom_all (lo n : Nat) : searchFrom (fun _ => true) lo n = lo := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih =>
    simp only [searchFrom]
    split
    · rfl
    · next h => exact absurd h (by simp)

/-- A window that closes with no sighting returns its last evening. -/
theorem searchFrom_none (lo n : Nat) : searchFrom (fun _ => false) lo n = lo + n := by
  induction n generalizing lo with
  | zero => simp [searchFrom]
  | succ n ih =>
    simp only [searchFrom]
    split
    · next h => exact absurd h (by simp)
    · rw [ih]; omega

/-- The observed month start: the first declared sighting in the band
`[tab - k, tab + k]` (clamped at the epoch), or the band's last evening if the
band closes with no sighting.  The decision `vis` is a parameter; no criterion
for it is modelled. -/
def observedStart (vis : Nat → Bool) (tab k : Nat) : Nat :=
  searchFrom vis (tab - k) (tab + k - (tab - k))

/-- The observed start lies within `k` days of the tabular start. -/
theorem observedStart_bounded (vis : Nat → Bool) (tab k : Nat) :
    tab - k ≤ observedStart vis tab k ∧ observedStart vis tab k ≤ tab + k := by
  unfold observedStart
  have h := searchFrom_bounded vis (tab - k) (tab + k - (tab - k))
  have hle : tab - k ≤ tab + k := by omega
  exact ⟨h.1, by omega⟩

/-- `Diverges obs tab k`: the observed start differs from the tabular start by
at most `k` days, on either side. -/
def Diverges (obs tab k : Nat) : Prop := obs ≤ tab + k ∧ tab ≤ obs + k

/-- **The divergence bound.** The observed start differs from the tabular start
by at most `k` days, for every visibility decision. -/
theorem divergence_le (vis : Nat → Bool) (tab k : Nat) :
    Diverges (observedStart vis tab k) tab k := by
  have h := observedStart_bounded vis tab k
  refine ⟨h.2, ?_⟩
  omega

/-- The standard one-or-two-day band: at most two days of divergence. -/
theorem divergence_band_two (vis : Nat → Bool) (tab : Nat) :
    Diverges (observedStart vis tab 2) tab 2 := divergence_le vis tab 2

/-- A sighting on the band's first evening places the observed start at the
band's lower end: the bound is attained. -/
theorem observedStart_first (tab k : Nat) : observedStart (fun _ => true) tab k = tab - k := by
  unfold observedStart
  exact searchFrom_all _ _

/-- A band that closes with no sighting places the observed start at the band's
last evening: the bound is attained on the other side. -/
theorem observedStart_last (tab k : Nat) : observedStart (fun _ => false) tab k = tab + k := by
  unfold observedStart
  rw [searchFrom_none]
  omega

/-- The observed start of the month beginning at the tabular month start of a
certified scheme. -/
def observedMonthStart (vis : Nat → Bool) (s : Scheme) (y m k : Nat) : Nat :=
  observedStart vis (s.toJDN y m 1) k

/-- The observed month start of any certified scheme is within `k` days of the
tabular month start. -/
theorem observedMonthStart_divergence (vis : Nat → Bool) (s : Scheme) (y m k : Nat) :
    Diverges (observedMonthStart vis s y m k) (s.toJDN y m 1) k :=
  divergence_le vis (s.toJDN y m 1) k

/-- Anchor: under the certified Friday scheme, 1 Muḥarram 1447 AH is JDN
2460854; in the two-day band the observed start runs from 2460852 (first
evening sighted) to 2460856 (band closed). -/
theorem muharram_1447_anchor :
    friday.toJDN 1447 1 1 = 2460854 ∧
      observedMonthStart (fun _ => true) friday 1447 1 2 = 2460852 ∧
      observedMonthStart (fun _ => false) friday 1447 1 2 = 2460856 ∧
      Diverges (observedMonthStart (fun _ => false) friday 1447 1 2) (friday.toJDN 1447 1 1) 2 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact observedMonthStart_divergence (fun _ => false) friday 1447 1 2

end Scripture.Islamic.HijriSchemes
