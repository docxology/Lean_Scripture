import Scripture.Islamic.Hijri
import Scripture.Judaic.Gematria
import Scripture.Islamic.Abjad
import Scripture.Core.Calendar.JDN

/-!
# Gate 4 — iterated proposer round (logged in `data/gate4/llm2/`)

Two proposals against domains the repository already covers, each checked with
the kernel gate (`scripts/check_candidate.py`) and revised in light of the
observed verdict:

1. **Tabular Hijri invariant** (`Scripture.Islamic.Hijri`): in every scheme of
   the stride-11 family, exactly eleven of any thirty consecutive years are
   leap; only the phase `offset mod 30` matters.  Corpus anchor: Q 9:36.
2. **Shared-root gematria** (`Scripture.Judaic.Gematria`, `Scripture.Islamic.Abjad`):
   the Semitic root ḥ-d ("one") evaluates to thirteen in both scripts —
   Hebrew אחד and Arabic أحد.  Corpus anchors: Zech 14:9, Q 2:102.

Round history (verdicts observed with `scripts/check_candidate.py`):

* round 1 — both proposals submitted together: **rejected**, "candidate does
  not elaborate": `List.mem_cons_self` takes implicit arguments in this
  toolchain, bare `IsLeap` resolved to the module-level `Nat` predicate rather
  than `Scheme.IsLeap`, and `weekday` needed `Scripture.Core.Calendar.JDN`
  opened.  Every gematria theorem already elaborated cleanly.
* round 2 — proposal 1 repaired as above: **accepted**; each declared theorem
  depends only on Lean's standard axioms.  Per-round snapshots live in
  `data/gate4/llm2/candidates/`.
-/

namespace Scripture.Generated.Gate4Iter1

open Scripture.Islamic.Hijri Scripture.Judaic.Gematria Scripture.Islamic.Abjad Scripture.Core.Calendar.JDN

/-! ## Proposal 1 — eleven leap years in every window, every phase -/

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

/-! ## Proposal 2 — the shared root ḥ-d is thirteen in both scripts -/

/-- אחד (Hebrew) and أحد (Arabic) — the shared Semitic root ḥ-d read "one" —
both evaluate to thirteen: mispar hechrachi and abjad agree. -/
theorem ehad_thirteen :
    hechrachi ['א', 'ח', 'ד'] = 13 ∧ abjadValue ['ا', 'ح', 'د'] = 13 := by
  constructor <;> decide

/-- Both systems split the root the same way: the first letter carries one,
the last two carry twelve. -/
theorem ehad_decomposition :
    hechrachi ['א'] + hechrachi ['ח', 'ד'] = 13 ∧
    abjadValue ['ا'] + abjadValue ['ح', 'د'] = 13 ∧
    hechrachi ['ח', 'ד'] = 12 ∧ abjadValue ['ح', 'د'] = 12 := by
  repeat' constructor <;> decide

/-- Additivity ties each decomposition to its whole word, in both modules. -/
theorem ehad_additive :
    hechrachi ['א', 'ח', 'ד'] = hechrachi ['א'] + hechrachi ['ח', 'ד'] ∧
    abjadValue ['ا', 'ح', 'د'] = abjadValue ['ا'] + abjadValue ['ح', 'د'] := by
  constructor
  · exact hechrachi_append ['א'] ['ח', 'ד']
  · exact abjadValue_append ['ا'] ['ح', 'د']

/-- The three root letters sit at the same alphabet positions (ʾālep/alif 0,
ḥēt/ḥāʾ 7, dālet/dāl 3) and take the same values in both tables. -/
theorem root_letters_agree :
    abjadValues.getD 0 0 = value 0 ∧ abjadValues.getD 7 0 = value 7 ∧
    abjadValues.getD 3 0 = value 3 := by decide

/-- Scope limit: the identity concerns a shared common root, not the divine
names — יהוה is 26 in the Hebrew table and الله is 66 in the Arabic one. -/
theorem names_are_not_interchangeable :
    hechrachi ['י', 'ה', 'ו', 'ה'] = 26 ∧ abjadValue ['ا', 'ل', 'ل', 'ه'] = 66 := by
  constructor <;> decide

end Scripture.Generated.Gate4Iter1