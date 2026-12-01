import Scripture.Core.Corpus.Tradition

/-!
# Layer 0 — Loci

A `Locus T` is a phantom-indexed address inside tradition `T`, carrying a
deterministic 64-bit content identifier.  The identifier is the first eight
bytes (big-endian) of the SHA-256 digest of the NFC-normalized unit text; it is
assigned offline by `scripts/ingest.py` and re-checked in Lean by
`Scripture.Core.Corpus.SHA256`.

Layer: **L0**.
-/

namespace Scripture.Core.Corpus

/-- An address inside tradition `T`. -/
structure Locus (T : Tradition) where
  /-- `[book, chap, verse]`, `[tractate, daf, amud]`, `[maṇḍala, sūkta, ṛc]`, … -/
  unitPath : List Nat
  /-- Deterministic SHA-256 prefix of the unit text (0 when not yet ingested). -/
  uid : UInt64
  deriving DecidableEq, Repr, Ord

namespace Locus

variable {T : Tradition}

/-- A locus is well formed when it has exactly the tradition's depth and every
component is positive (all traditional numberings start at 1 or later). -/
def WellFormed (l : Locus T) : Prop :=
  l.unitPath.length = T.unitDepth ∧ l.unitPath.all (· > 0) = true

instance (l : Locus T) : Decidable l.WellFormed := by
  unfold WellFormed; exact inferInstance

/-- Smart constructor: returns a locus only when it is well formed. -/
def mk? (T : Tradition) (path : List Nat) (uid : UInt64 := 0) : Option (Locus T) :=
  let l : Locus T := ⟨path, uid⟩
  if l.WellFormed then some l else none

theorem mk?_wellFormed {T : Tradition} {path : List Nat} {uid : UInt64} {l : Locus T}
    (h : mk? T path uid = some l) : l.WellFormed := by
  unfold mk? at h
  dsimp only at h
  split at h
  · cases h; assumption
  · cases h

/-- Lexicographic comparison of unit paths, ignoring the content id. -/
def pathLe (a b : Locus T) : Bool :=
  compare a.unitPath b.unitPath != .gt

end Locus

/-- Genesis 1:1 in the Protestant canon. -/
def gen_1_1 : Locus (.biblical .protestant66) := ⟨[1, 1, 1], 0⟩

/-- Bavli Berakhot 2a (tractate 1 in the Vilna order, daf 2, amud 1). -/
def berakhot_2a : Locus (.talmudic .bavli) := ⟨[1, 2, 1], 0⟩

/-- Ṛgveda 1.1.1 (*agním īḷe puróhitam*). -/
def rv_1_1_1 : Locus (.vedic .rig) := ⟨[1, 1, 1], 0⟩

/-- Qurʾān 1:1 (Ḥafṣ). -/
def q_1_1 : Locus (.quranic .hafs) := ⟨[1, 1], 0⟩

example : gen_1_1.WellFormed := by decide
example : berakhot_2a.WellFormed := by decide
example : rv_1_1_1.WellFormed := by decide
example : q_1_1.WellFormed := by decide

/-- The same unit path in two traditions yields loci of *different types*:
the phantom index prevents silent cross-canon conflation.  (Stated as the
inequality of the index types' defining traditions.) -/
theorem phantom_index_distinguishes :
    (Tradition.biblical .protestant66) ≠ (Tradition.biblical .tanakh) := by decide

/-- A malformed Bible reference (two components) is rejected. -/
example : Locus.mk? (.biblical .protestant66) [1, 1] = none := by decide

end Scripture.Core.Corpus
