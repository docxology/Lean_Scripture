/-!
# Layer 1 — Tajwīd: the rules of *nūn sākinah* and *tanwīn*

When an unvowelled *nūn* (or *tanwīn*) is followed by a letter, classical
tajwīd assigns exactly one of four treatments, determined by the following
letter's articulation class:

| rule | letters | count |
|---|---|---|
| *iẓhār* (clear) | the throat letters ء ه ع ح غ خ | 6 |
| *idghām* (assimilation) | ي ر م ل و ن (*yarmalūn*); with *ghunnah* for ي ن م و, without for ل ر | 6 |
| *iqlāb* (conversion to *mīm*) | ب | 1 |
| *ikhfāʾ* (concealment) | ت ث ج د ذ ز س ش ص ض ط ظ ف ق ك | 15 |

The partition is decidable over Arabic code points; the kernel checks that the
four classes are pairwise disjoint and exhaust the 28 consonants (with *hamzah*
in place of *alif*, which never follows *nūn sākinah*).

The exceptions within a single word (e.g. *dunyā*, *bunyān*, where *iẓhār
muṭlaq* applies) and *qalqalah*, *madd* lengths, and *makhārij* beyond the
throat are out of scope for this module.

Layer: **L1**.
-/

namespace Scripture.Islamic.Tajwid

/-- The 28 consonants (hamzah standing for the alif position). -/
def consonants : List Char :=
  ['ء', 'ب', 'ت', 'ث', 'ج', 'ح', 'خ', 'د', 'ذ', 'ر', 'ز', 'س', 'ش', 'ص',
   'ض', 'ط', 'ظ', 'ع', 'غ', 'ف', 'ق', 'ك', 'ل', 'م', 'ن', 'ه', 'و', 'ي']

def throat : List Char := ['ء', 'ه', 'ع', 'ح', 'غ', 'خ']
def yarmalun : List Char := ['ي', 'ر', 'م', 'ل', 'و', 'ن']
def withGhunnah : List Char := ['ي', 'ن', 'م', 'و']
def iqlabLetters : List Char := ['ب']
def ikhfaLetters : List Char :=
  ['ت', 'ث', 'ج', 'د', 'ذ', 'ز', 'س', 'ش', 'ص', 'ض', 'ط', 'ظ', 'ف', 'ق', 'ك']

/-- The four treatments (assimilation split by nasalization). -/
inductive Rule
  | izhar | idghamGhunnah | idghamNoGhunnah | iqlab | ikhfa
  deriving DecidableEq, Repr

/-- Rule for *nūn sākinah*/*tanwīn* before letter `c` (none for non-consonants). -/
def classify (c : Char) : Option Rule :=
  if c ∈ throat then some .izhar
  else if c ∈ withGhunnah then some .idghamGhunnah
  else if c ∈ yarmalun then some .idghamNoGhunnah
  else if c ∈ iqlabLetters then some .iqlab
  else if c ∈ ikhfaLetters then some .ikhfa
  else none

theorem consonant_count : consonants.length = 28 := by decide
theorem consonants_nodup : consonants.Nodup := by decide

/-- The classical counts: 6 + 6 + 1 + 15 = 28. -/
theorem class_sizes :
    throat.length = 6 ∧ yarmalun.length = 6 ∧ iqlabLetters.length = 1 ∧
    ikhfaLetters.length = 15 := by decide

/-- **Totality.** Every consonant receives a treatment. -/
theorem classify_total : consonants.all (fun c => (classify c).isSome) = true := by decide

/-- **Exhaustiveness.** The four classes together are exactly the consonants
(as a permutation: same members, no repetition). -/
theorem partition_exact :
    (throat ++ yarmalun ++ iqlabLetters ++ ikhfaLetters).Perm consonants := by decide

/-- **Disjointness.** No letter is in two classes. -/
theorem classes_disjoint : (throat ++ yarmalun ++ iqlabLetters ++ ikhfaLetters).Nodup := by
  decide

/-- *Idghām* with *ghunnah* is a sub-case of *yarmalūn*; the remainder is ل ر. -/
theorem idgham_split :
    withGhunnah.all (· ∈ yarmalun) = true ∧
    (yarmalun.filter (· ∉ withGhunnah)) = ['ر', 'ل'] := by decide

/-- Non-letters (e.g. a vowel sign) receive no rule: classification is partial
on code points and total exactly on the consonants. -/
theorem classify_none_on_fatha : classify 'َ' = none := by decide

/-! ## Rule application to a two-letter junction in a Unicode stream -/

def nun : Char := 'ن'
def sukun : Char := 'ْ'

/-- Scan a code-point stream for `ن + sukūn + next letter` and report the rule. -/
def junctions : List Char → List Rule
  | a :: b :: c :: rest =>
    if a = nun ∧ b = sukun then
      match classify c with
      | some r => r :: junctions (c :: rest)
      | none => junctions (b :: c :: rest)
    else junctions (b :: c :: rest)
  | _ => []

/-- مِنْ رَبِّهِمْ (*min rabbihim*): idghām without ghunnah. -/
example : junctions ['م', 'ِ', 'ن', 'ْ', 'ر'] = [.idghamNoGhunnah] := by decide

/-- مِنْ بَعْدِ (*min baʿdi*): iqlāb. -/
example : junctions ['م', 'ِ', 'ن', 'ْ', 'ب'] = [.iqlab] := by decide

/-- أَنْعَمْتَ (*anʿamta*, Q 1:7): iẓhār before ʿayn. -/
example : junctions ['أ', 'َ', 'ن', 'ْ', 'ع'] = [.izhar] := by decide

end Scripture.Islamic.Tajwid
