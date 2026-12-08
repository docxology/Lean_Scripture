/- gate4
id: gematria-ehad-hebrew-arabic
tradition: judaic
debate: The shared Semitic root ḥ-d read "one" is thirteen in both scripts — Hebrew אחד and Arabic أحد agree letter for letter through the aligned abjad/hebrew tables, while the divine names do not correspond numerically
claimed_layer: 1
proposer: language-model subagent (iterated round — sees the gate verdicts between rounds)
expected: none
anchors:
- shard: oshb
  ref: Zech.14.9
  quote: יהוה אחד
- shard: quran
  ref: Q 2:102
  quote: وما يعلمان من احد
-/
import Scripture.Judaic.Gematria
import Scripture.Islamic.Abjad

/-!
# Shared-root gematria — the root ḥ-d is thirteen in both scripts

Proposed in round 1 alongside the Hijri invariant and accepted there — all
five declarations there elaborated with only Lean's standard axioms even while
the sibling proposal failed; recorded here as the accepted member of this
proposal family.  Zechariah 14:9 supplies the Hebrew side ("the LORD … one")
and Q 2:102 the Arabic token أحد; the identity proved is numerical — mispar
hechrachi and abjad value of the shared root — not a claim about either
verse's meaning.
-/

namespace Gate4.Iter1

open Scripture.Judaic.Gematria Scripture.Islamic.Abjad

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

end Gate4.Iter1