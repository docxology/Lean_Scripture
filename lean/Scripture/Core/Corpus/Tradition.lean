/-!
# Layer 0 — Traditions and canons

Canon-parametric phantom indices.  Every corpus locus, transmission graph and
legal engine is indexed by a `Tradition`, so a Protestant 66-book locus and a
Tanakh locus are different types even when their unit paths coincide.

Layer: **L0** (zero `sorry`, zero custom axiom).
-/

namespace Scripture.Core.Corpus

/-- Biblical canons whose book lists differ. -/
inductive BiblicalCanon
  | protestant66 | catholic73 | orthodox81 | tanakh
  deriving DecidableEq, Repr, Inhabited

/-- Rabbinic corpora. -/
inductive TalmudEdition
  | bavli | yerushalmi | mishnah
  deriving DecidableEq, Repr, Inhabited

/-- Canonical Qur'anic reading transmissions (*qirāʾāt*, by *rāwī*). -/
inductive Qiraat
  | hafs | warsh | qalun | duri
  deriving DecidableEq, Repr, Inhabited

/-- Ḥadīth collections. -/
inductive HadithCollection
  | bukhari | muslim | abuDawud | tirmidhi
  deriving DecidableEq, Repr, Inhabited

/-- Vedic *saṃhitā*s, and the Upaniṣads as a corpus of their own. -/
inductive VedaShakha
  | rig | yajur | sama | atharva
  | upanisad
  deriving DecidableEq, Repr, Inhabited

/-- Buddhist canons. -/
inductive BuddhistCanon
  | paliTipitaka | taisho | kangyur
  | sanskrit  -- Sanskrit Buddhist śāstra (e.g. the Mūlamadhyamakakārikā)
  deriving DecidableEq, Repr, Inhabited

/-- Jain canons. -/
inductive JainCanon
  | svetambara | digambara
  deriving DecidableEq, Repr, Inhabited

/-- Chinese classics in scope. -/
inductive ChineseClassic
  | mozi | yijing | lunyu | daodejing
  | mengzi | daxue | zhongyong | shijing
  deriving DecidableEq, Repr, Inhabited

/-- Brahmanical philosophical systems (*darśana*) with their root sūtras. -/
inductive Darsana
  | yoga | nyaya | vaisesika | samkhya | mimamsa | vedanta
  deriving DecidableEq, Repr, Inhabited

/-- Sikh scripture. -/
inductive SikhCanon
  | guruGranthSahib | dasamGranth
  deriving DecidableEq, Repr, Inhabited

/-- Latter-day Saint (Restoration) scripture. -/
inductive RestorationCanon
  | bookOfMormon | doctrineAndCovenants | pearlOfGreatPrice
  deriving DecidableEq, Repr, Inhabited

/-- Oral-combinatorial corpora. -/
inductive OralCorpus
  | ifa
  deriving DecidableEq, Repr, Inhabited

/-- Elements I, indexed by section (definitions, postulates, common notions) and item. -/
inductive GreekWork
  | elements
  deriving DecidableEq, Repr, Inhabited

/-- Avestan texts, indexed by chapter and section. -/
inductive AvestanWork
  | yasna
  deriving DecidableEq, Repr, Inhabited

/-- Mesopotamian texts with numbered paragraphs. -/
inductive MesopotamianWork
  | hammurabi
  deriving DecidableEq, Repr, Inhabited

/-- A tradition together with the canon or edition that fixes its unit system. -/
inductive Tradition
  | biblical (c : BiblicalCanon)
  | talmudic (t : TalmudEdition)
  | quranic  (q : Qiraat)
  | hadith   (h : HadithCollection)
  | vedic    (v : VedaShakha)
  | buddhist (b : BuddhistCanon)
  | jain     (j : JainCanon)
  | chinese  (c : ChineseClassic)
  | darsana  (d : Darsana)
  | sikh     (s : SikhCanon)
  | restoration (r : RestorationCanon)
  | oral     (o : OralCorpus)
  | greek    (g : GreekWork)
  | avestan  (a : AvestanWork)
  | mesopotamian (m : MesopotamianWork)
  deriving DecidableEq, Repr, Inhabited

/-- Number of components in a fully specified locus for each tradition
(`[book, chapter, verse]`, `[tractate, daf, amud]`, `[maṇḍala, sūkta, ṛc]`, …). -/
def Tradition.unitDepth : Tradition → Nat
  | .biblical _ => 3   -- book, chapter, verse
  | .talmudic .mishnah => 3 -- tractate, chapter, mishnah
  | .talmudic _ => 3   -- tractate, daf, amud (side)
  | .quranic _ => 2    -- sūra, āya
  | .hadith _ => 2     -- book (kitāb), number
  | .vedic .rig => 3   -- maṇḍala, sūkta, ṛc
  | .vedic .upanisad => 2 -- section (vallī/khaṇḍa), mantra
  | .vedic _ => 3
  | .buddhist .sanskrit => 2 -- chapter, kārikā
  | .buddhist _ => 3   -- piṭaka/nikāya, sutta, section
  | .jain _ => 3
  | .chinese .yijing => 1 -- hexagram number
  | .chinese _ => 2    -- chapter, passage
  | .darsana _ => 2    -- pāda (book), sūtra
  | .sikh _ => 3       -- bani, pauri, tuk
  | .restoration _ => 3 -- book, chapter, verse
  | .greek .elements => 2
  | .avestan .yasna => 2
  | .mesopotamian .hammurabi => 1  -- numbered section, retaining gaps
  | .oral .ifa => 1    -- odù index

/-- Every tradition has a non-empty unit path. -/
theorem Tradition.unitDepth_pos (t : Tradition) : 0 < t.unitDepth := by
  cases t <;> rename_i c <;> cases c <;> decide

/-- Book counts for the four biblical canons. -/
def BiblicalCanon.bookCount : BiblicalCanon → Nat
  | .protestant66 => 66
  | .catholic73 => 73
  | .orthodox81 => 81
  | .tanakh => 24  -- traditional Jewish count (Twelve Prophets = one book)

/-- The Protestant canon is strictly contained, by count, in the Catholic one,
which is strictly contained in the Ethiopian Orthodox broader canon. -/
theorem canon_counts_strict :
    BiblicalCanon.protestant66.bookCount < BiblicalCanon.catholic73.bookCount ∧
    BiblicalCanon.catholic73.bookCount < BiblicalCanon.orthodox81.bookCount := by
  decide

end Scripture.Core.Corpus
