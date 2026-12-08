/- gate4
id: hijri-stride11-leap-invariant-r2
tradition: islamic
debate: Eleven leap years per thirty-year window in every stride-11 tabular Hijri scheme — rotating the leap pattern or sliding the window changes which years are leap but never the count (round-2 resubmission after the round-1 verdict)
claimed_layer: 1
proposer: language-model subagent (iterated round — sees the gate verdicts between rounds)
expected: none
anchors:
- shard: quran
  ref: Q 9:36
  quote: >-
    عدة الشهور عند الله اثنا عشر شهرا
-/
import Scripture.Islamic.Hijri
import Scripture.Core.Calendar.JDN

/-!
# Round-2 proposal (revised) — eleven leap years in every window, every phase

Revision of `hijri-stride11-leap-invariant-r1` in light of its observed
rejection: `List.mem_cons_self` is now used with implicit arguments, the
scheme predicate is qualified as `Scheme.IsLeap` (a bare `IsLeap` resolved to
the module-level `Nat` predicate), and `Scripture.Core.Calendar.JDN` is
imported and opened so that `weekday` is in scope.
-/

namespace Gate4.Iter1

open Scripture.Islamic.Hijri Scripture.Core.Calendar.JDN

/-- Pointwise-equal Bool predicates give equal filters. -/
theorem list_filter_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem a hx)), h a List.mem_cons_self]

/-- One phase over the years `1 … 30`: exactly eleven leap years, for every
phase residue `b < 30`. -/
theorem leap_table_phase :
    ∀ b < 30, ((List.range 30).filter (fun i => decide ((b + 11 * i) % 30 < 11))).length = 11 := by
  decide

/-- Only the phase matters: leap status is unchanged when the offset is reduced
modulo the 30-year cycle. -/
theorem isLeap_offset_mod (s : Scheme) (y : Nat) :
    Scheme.IsLeap s y ↔ Scheme.IsLeap ({ offset := s.offset % 30, epochJDN := s.epochJDN } : Scheme) y := by
  show (s.offset + 11 * y) % 30 < 11 ↔ (s.offset % 30 + 11 * y) % 30 < 11
  omega

/-- **Eleven leap years in every window.** In every scheme of the stride-11
family, and over every stretch of thirty consecutive years, exactly eleven
years are leap: rotating the leap pattern or sliding the window changes which
years are leap but never the count. -/
theorem leap_in_window (s : Scheme) (j : Nat) :
    ((List.range 30).filter (fun i => decide (Scheme.IsLeap s (j + i + 1)))).length = 11 := by
  have key : ∀ i ∈ List.range 30,
      decide (Scheme.IsLeap s (j + i + 1)) =
        decide ((((s.offset + 11 * (j + 1)) % 30) + 11 * i) % 30 < 11) := by
    intro i hi
    show decide ((s.offset + 11 * (j + i + 1)) % 30 < 11) =
      decide ((((s.offset + 11 * (j + 1)) % 30) + 11 * i) % 30 < 11)
    have e : (s.offset + 11 * (j + i + 1)) % 30 =
        (((s.offset + 11 * (j + 1)) % 30) + 11 * i) % 30 := by omega
    rw [e]
  rw [list_filter_congr _ _ (List.range 30) key]
  exact leap_table_phase ((s.offset + 11 * (j + 1)) % 30) (Nat.mod_lt _ (by decide))

/-- Anchor: under the Friday scheme, 1 Muḥarram 1446 AH falls on JDN 2460500,
a Monday (weekday index 1, Sunday = 0). -/
theorem muharram_1446_anchor :
    friday.toJDN 1446 1 1 = 2460500 ∧ weekday (friday.toJDN 1446 1 1) = 1 := by decide

end Gate4.Iter1