import Scripture.Core.Corpus.PartialIso

/-!
# Layer 0 — Certified versification alignments

Three classical numbering divergences, each certified as a `PartialIso`:

* **Psalms, Masoretic (Hebrew) ↔ Septuagint (Greek/Vulgate) numbering.**
  MT 1–8 = LXX 1–8; MT 9–10 merge into LXX 9; MT 11–113 = LXX 10–112;
  MT 114–115 merge into LXX 113; MT 116 splits into LXX 114–115;
  MT 117–146 = LXX 116–145; MT 147 splits into LXX 146–147; MT 148–150 = LXX 148–150.
  Merges and splits are *not* bijective, so the certified alignment is defined
  exactly on the one-to-one ranges and returns `none` elsewhere.
* **Malachi, English (4 chapters) ↔ Hebrew (3 chapters).** English 4:1–6 = Hebrew 3:19–24.
* **Joel, English (3 chapters) ↔ Hebrew (4 chapters).** English 2:28–32 = Hebrew 3:1–5;
  English 3:1–21 = Hebrew 4:1–21.

Layer: **L0**.
-/

namespace Scripture.Biblical.Versification

open Scripture.Core.Corpus

/-! ## Psalms -/

/-- MT psalm number → LXX psalm number, on the one-to-one ranges only. -/
def psalmMTtoLXX (n : Nat) : Option Nat :=
  if 1 ≤ n ∧ n ≤ 8 then some n
  else if 11 ≤ n ∧ n ≤ 113 then some (n - 1)
  else if 117 ≤ n ∧ n ≤ 146 then some (n - 1)
  else if 148 ≤ n ∧ n ≤ 150 then some n
  else none

/-- LXX psalm number → MT psalm number, on the one-to-one ranges only. -/
def psalmLXXtoMT (m : Nat) : Option Nat :=
  if 1 ≤ m ∧ m ≤ 8 then some m
  else if 10 ≤ m ∧ m ≤ 112 then some (m + 1)
  else if 116 ≤ m ∧ m ≤ 145 then some (m + 1)
  else if 148 ≤ m ∧ m ≤ 150 then some m
  else none

/-- The certified Psalms alignment. -/
def psalms : PartialIso Nat Nat where
  toFun := psalmMTtoLXX
  invFun := psalmLXXtoMT
  left_inv := by
    intro a b h
    unfold psalmMTtoLXX at h
    unfold psalmLXXtoMT
    alignment_tac h
  right_inv := by
    intro a b h
    unfold psalmLXXtoMT at h
    unfold psalmMTtoLXX
    alignment_tac h

/-- Psalm 23 (MT, "The LORD is my shepherd") is Psalm 22 in the LXX/Vulgate. -/
theorem psalm23_is_lxx22 : psalms.toFun 23 = some 22 := by decide

/-- Psalm 51 (MT, *Miserere*) is Psalm 50 in the LXX/Vulgate. -/
theorem psalm51_is_lxx50 : psalms.toFun 51 = some 50 := by decide

/-- MT Psalms 9 and 10 merge in the LXX: the certified alignment refuses both. -/
theorem psalm9_10_merge_refused : psalms.toFun 9 = none ∧ psalms.toFun 10 = none := by
  decide

/-- MT Psalm 116 splits into LXX 114–115: refused. -/
theorem psalm116_split_refused : psalms.toFun 116 = none := by decide

/-- MT Psalm 147 splits into LXX 146–147: refused (and LXX 146/147 have no MT preimage). -/
theorem psalm147_split_refused :
    psalms.toFun 147 = none ∧ psalms.invFun 146 = none ∧ psalms.invFun 147 = none := by
  decide

/-- Exactly 144 of the 150 MT psalms align one-to-one (9, 10, 114, 115, 116, 147 do not). -/
theorem psalms_bijective_count :
    ((List.range 151).filter (fun n => (psalmMTtoLXX n).isSome)).length = 144 := by
  rfl

/-! ## Malachi -/

/-- English (KJV) Malachi (chapter, verse) → Hebrew (BHS) (chapter, verse). -/
def malachiEnToHe (p : Nat × Nat) : Option (Nat × Nat) :=
  let c := p.1
  let v := p.2
    if c = 1 ∧ 1 ≤ v ∧ v ≤ 14 then some (1, v)
    else if c = 2 ∧ 1 ≤ v ∧ v ≤ 17 then some (2, v)
    else if c = 3 ∧ 1 ≤ v ∧ v ≤ 18 then some (3, v)
    else if c = 4 ∧ 1 ≤ v ∧ v ≤ 6 then some (3, v + 18)
    else none

/-- Hebrew Malachi → English Malachi. -/
def malachiHeToEn (p : Nat × Nat) : Option (Nat × Nat) :=
  let c := p.1
  let v := p.2
    if c = 1 ∧ 1 ≤ v ∧ v ≤ 14 then some (1, v)
    else if c = 2 ∧ 1 ≤ v ∧ v ≤ 17 then some (2, v)
    else if c = 3 ∧ 1 ≤ v ∧ v ≤ 18 then some (3, v)
    else if c = 3 ∧ 19 ≤ v ∧ v ≤ 24 then some (4, v - 18)
    else none

/-- The certified Malachi alignment. -/
def malachi : PartialIso (Nat × Nat) (Nat × Nat) where
  toFun := malachiEnToHe
  invFun := malachiHeToEn
  left_inv := by
    rintro ⟨c, v⟩ ⟨c', v'⟩ h
    unfold malachiEnToHe at h
    unfold malachiHeToEn
    alignment_tac h
  right_inv := by
    rintro ⟨c, v⟩ ⟨c', v'⟩ h
    unfold malachiHeToEn at h
    unfold malachiEnToHe
    alignment_tac h

/-- "Behold, I will send you Elijah the prophet" — English Mal 4:5 = Hebrew Mal 3:23. -/
theorem elijah_verse : malachi.toFun (4, 5) = some (3, 23) := by decide

/-! ## Joel -/

/-- English Joel (chapter, verse) → Hebrew Joel (chapter, verse). -/
def joelEnToHe (p : Nat × Nat) : Option (Nat × Nat) :=
  let c := p.1
  let v := p.2
    if c = 1 ∧ 1 ≤ v ∧ v ≤ 20 then some (1, v)
    else if c = 2 ∧ 1 ≤ v ∧ v ≤ 27 then some (2, v)
    else if c = 2 ∧ 28 ≤ v ∧ v ≤ 32 then some (3, v - 27)
    else if c = 3 ∧ 1 ≤ v ∧ v ≤ 21 then some (4, v)
    else none

/-- Hebrew Joel → English Joel. -/
def joelHeToEn (p : Nat × Nat) : Option (Nat × Nat) :=
  let c := p.1
  let v := p.2
    if c = 1 ∧ 1 ≤ v ∧ v ≤ 20 then some (1, v)
    else if c = 2 ∧ 1 ≤ v ∧ v ≤ 27 then some (2, v)
    else if c = 3 ∧ 1 ≤ v ∧ v ≤ 5 then some (2, v + 27)
    else if c = 4 ∧ 1 ≤ v ∧ v ≤ 21 then some (3, v)
    else none

/-- The certified Joel alignment. -/
def joel : PartialIso (Nat × Nat) (Nat × Nat) where
  toFun := joelEnToHe
  invFun := joelHeToEn
  left_inv := by
    rintro ⟨c, v⟩ ⟨c', v'⟩ h
    unfold joelEnToHe at h
    unfold joelHeToEn
    alignment_tac h
  right_inv := by
    rintro ⟨c, v⟩ ⟨c', v'⟩ h
    unfold joelHeToEn at h
    unfold joelEnToHe
    alignment_tac h

/-- "I will pour out my spirit on all flesh" — English Joel 2:28 = Hebrew Joel 3:1. -/
theorem spirit_poured : joel.toFun (2, 28) = some (3, 1) := by decide

/-- Composition is certified too: English → Hebrew → English is the identity on Mal 4:5. -/
theorem malachi_roundtrip : (malachi.trans malachi.symm).toFun (4, 5) = some (4, 5) := by
  decide

end Scripture.Biblical.Versification
