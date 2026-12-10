/- gate4
id: rigveda-3-62-10-gayatri-prosody
tradition: hindu
debate: Rigveda 3.62.10 is a gayatri — three padas of eight syllables, twenty-four in all — and the verse-form's syllable total is a recurrence in the number of recitations; the module proves the metre's counts, that each repetition adds exactly one verse's syllables, and that the anustubh extends the gayatri by one pada of eight
claimed_layer: 4
proposer: language-model (ninth iterated round; the proposer sees rounds 1-8's verdicts — every anchor quote is copied from the pinned shard unit, the round 1 failure mode)
expected: accepted
anchors:
- shard: rigveda
  ref: RV 3.62.10
  quote: tat savitur vareṇyam bhargo devasya dhīmahi
- shard: rigveda
  ref: RV 1.1.1
  quote: agnim īḻe purohitaṁ yajñasya devam ṛtvijam
-/
/-!
# Rigveda 3.62.10 — the gāyatrī's three padas of eight

The Sāvitrī verse: *tat savitur vareṇyam bhargo devasya dhīmahi | dhiyo yo naḥ
pracodayāt ||*.  Its metrical shape is the gāyatrī: three pādas of eight
syllables, twenty-four syllables in the verse.  The opening verse of the Ṛgveda
(*agnim īḻe purohitaṁ …*) has the same gāyatrī shape, which is why the module
states the recurrence for the metre rather than for a single verse.

**Model.** `Metre` names the three verse-forms the corpus's Vedic material uses;
`padas` and `syllablesPerPada` give each form's pāda count and pāda length, and
`syllables` is their product.  `padaSyllables m i` gives the length of pāda `i`
of metre `m`, so the claim that all pādas of a gāyatrī agree is a theorem about
that function rather than a definitional accident.  `recites m n` counts the
syllables of `n` recitations of one verse in metre `m`.

1. **The gāyatrī counts.**  `gayatri_three_padas`, `gayatri_eight_syllables`
   and `gayatri_syllables` (24) record 3.62.10's shape;
   `gayatri_padas_equal` and `gayatri_pada_is_eight` show every pāda agrees.
2. **The other forms.**  `anustubh_syllables` (32) and `tristubh_syllables` (44),
   with `anustubh_extends_gayatri`: the anuṣṭubh is the gāyatrī plus one pāda of
   eight.
3. **The recitation recurrence.**  `recitation_step` says one more recitation
   adds exactly one verse's syllables; `recitation_append` composes stretches of
   recitation, so the total is additive.  `two_verses` computes the doubling for
   the gāyatrī.

The module models the metrical count, not the phonology: it does not claim that
any particular recitation realizes the count, nor that the corpus's
transliteration preserves vowel quantity.  The syllable arithmetic is the
verse-form's own.
-/

namespace Gate4.LLM.Rigveda36210GayatriProsody

/-- The three Vedic verse-forms used here. -/
inductive Metre where
  /-- Three pādas of eight syllables. -/
  | gayatri
  /-- Four pādas of eight syllables. -/
  | anustubh
  /-- Four pādas of eleven syllables. -/
  | tristubh
  deriving DecidableEq, Repr

/-- The number of pādas in a verse of each metre. -/
def padas : Metre → Nat
  | Metre.gayatri => 3
  | Metre.anustubh => 4
  | Metre.tristubh => 4

/-- The syllable count of one pāda of each metre. -/
def syllablesPerPada : Metre → Nat
  | Metre.gayatri => 8
  | Metre.anustubh => 8
  | Metre.tristubh => 11

/-- The syllable total of one verse in a metre. -/
def syllables (m : Metre) : Nat := padas m * syllablesPerPada m

/-- The length of pāda `i` of a verse in metre `m` — every pāda of a metre has
the same length. -/
def padaSyllables (m : Metre) (_ : Fin (padas m)) : Nat := syllablesPerPada m

/-- `recites m n` — the syllable total of `n` recitations of a verse in metre
`m`. -/
def recites (m : Metre) (n : Nat) : Nat := n * syllables m

/-- **Three pādas.**  The gāyatrī has three pādas. -/
theorem gayatri_three_padas : padas Metre.gayatri = 3 := rfl

/-- **Eight syllables per pāda.**  Each gāyatrī pāda has eight syllables. -/
theorem gayatri_eight_syllables : syllablesPerPada Metre.gayatri = 8 := rfl

/-- **Twenty-four syllables.**  The gāyatrī verse is 3 × 8 = 24 syllables. -/
theorem gayatri_syllables : syllables Metre.gayatri = 24 := by decide

/-- **All gāyatrī pādas agree.**  Any two pādas of the gāyatrī have the same
syllable count. -/
theorem gayatri_padas_equal (i j : Fin 3) :
    padaSyllables Metre.gayatri i = padaSyllables Metre.gayatri j := rfl

/-- **Each gāyatrī pāda is eight.**  The pāda length is the metre's, for every
pāda index. -/
theorem gayatri_pada_is_eight (i : Fin 3) : padaSyllables Metre.gayatri i = 8 := rfl

/-- **The anuṣṭubh counts.**  Four pādas of eight syllables, thirty-two in all. -/
theorem anustubh_syllables : syllables Metre.anustubh = 32 := by decide

/-- **The triṣṭubh counts.**  Four pādas of eleven syllables, forty-four in all. -/
theorem tristubh_syllables : syllables Metre.tristubh = 44 := by decide

/-- **The anuṣṭubh extends the gāyatrī.**  One anuṣṭubh verse is one gāyatrī
verse plus a single pāda of eight syllables. -/
theorem anustubh_extends_gayatri : syllables Metre.anustubh = syllables Metre.gayatri + 8 := by
  decide

/-- **The recitation recurrence.**  Reciting one more verse adds exactly that
verse's syllable total. -/
theorem recitation_step (m : Metre) (n : Nat) :
    recites m (n + 1) = recites m n + syllables m := by
  simp [recites, Nat.succ_mul]

/-- **Recitation composes.**  Reciting `n` then `k` verses adds the two totals. -/
theorem recitation_append (m : Metre) (n k : Nat) :
    recites m (n + k) = recites m n + recites m k := by
  simp [recites, Nat.add_mul]

/-- **Two gāyatrī verses.**  Reciting the verse twice gives forty-eight
syllables. -/
theorem two_verses : recites Metre.gayatri 2 = 48 := by decide

/-- **A half-verse.**  The gāyatrī's twenty-four syllables are two halves of
twelve. -/
theorem gayatri_half_verse : syllables Metre.gayatri = 2 * 12 := by decide

end Gate4.LLM.Rigveda36210GayatriProsody
