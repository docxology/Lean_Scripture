import Scripture.Core.Corpus.Locus
import Scripture.Core.Corpus.SHA256

/-!
# Layer 0 — Packed binary corpus contract

Elaborating every verse of a multi-million-word corpus as a top-level `def`
exhausts the elaborator.  The corpus contract therefore splits the data:

* **Text** lives in a flat binary blob (`data/corpus/*.bin`) written by
  `scripts/ingest.py` and read at run time.
* **Metadata** (tradition, unit path, 64-bit content id, hex digest, byte
  length) is emitted as a small generated Lean module whose structural
  invariants — cardinality, strict uid ordering, locus well-formedness — are
  checked by the kernel.

Blob format (all integers big-endian):

```
magic   "SCRB"            4 bytes
version u16 = 1           2 bytes
count   u32               4 bytes
index   count × (uid u64, offset u32, length u32)   sorted by uid, strictly
payload UTF-8 unit texts, NFC-normalized
```

`lookup` has a linear-scan specification body (what the kernel sees) and an
`@[implemented_by]` binary-search body (what compiled code runs).  The pragma is
a trusted compiler hint, so equivalence on the shipped sample is re-checked at
run time by `scripture-lookup verify`.

Layer: **L0**.
-/

namespace Scripture.Core.Corpus.Blob

open Scripture.Core.Corpus

/-- One metadata row of a generated corpus stub. -/
structure Entry where
  tradition : Tradition
  path : List Nat
  uid : UInt64
  digest : String
  bytes : Nat
  deriving Repr

/-- The locus an entry denotes. -/
def Entry.locus (e : Entry) : Locus e.tradition := ⟨e.path, e.uid⟩

/-- Boolean strict-sortedness, used for kernel-decidable invariants. -/
def strictlySorted : List UInt64 → Bool
  | a :: b :: rest => decide (a.toNat < b.toNat) && strictlySorted (b :: rest)
  | _ => true

/-- Strict sortedness implies the uids are pairwise distinct (no collisions). -/
theorem strictlySorted_head_lt {a b : UInt64} {rest : List UInt64}
    (h : strictlySorted (a :: b :: rest) = true) : a.toNat < b.toNat := by
  simp only [strictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem strictlySorted_tail {a : UInt64} {rest : List UInt64}
    (h : strictlySorted (a :: rest) = true) : strictlySorted rest = true := by
  cases rest with
  | nil => rfl
  | cons b rest =>
    simp only [strictlySorted, Bool.and_eq_true] at h
    exact h.2

/-- Every element after the head is strictly larger than the head. -/
theorem strictlySorted_head_lt_mem {a : UInt64} {rest : List UInt64}
    (h : strictlySorted (a :: rest) = true) : ∀ x ∈ rest, a.toNat < x.toNat := by
  induction rest generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    intro x hx
    have hab := strictlySorted_head_lt h
    cases hx with
    | head => exact hab
    | tail _ hx' =>
      have hb := strictlySorted_tail h
      exact Nat.lt_trans hab (ih hb x hx')

/-- Strictly sorted lists of content ids have no duplicates. -/
theorem strictlySorted_nodup : ∀ {l : List UInt64}, strictlySorted l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: rest, h => by
    refine List.nodup_cons.mpr ⟨?_, strictlySorted_nodup (strictlySorted_tail h)⟩
    intro hmem
    have := strictlySorted_head_lt_mem h a hmem
    exact Nat.lt_irrefl _ this

/-! ## Byte-level reader -/

def u16 (b : ByteArray) (i : Nat) : Nat :=
  (b.get! i).toNat * 256 + (b.get! (i+1)).toNat

def u32 (b : ByteArray) (i : Nat) : Nat :=
  ((b.get! i).toNat <<< 24) + ((b.get! (i+1)).toNat <<< 16) +
  ((b.get! (i+2)).toNat <<< 8) + (b.get! (i+3)).toNat

def u64 (b : ByteArray) (i : Nat) : UInt64 :=
  ((u32 b i).toUInt64 <<< 32) ||| (u32 b (i+4)).toUInt64

def magic : ByteArray := "SCRB".toUTF8

/-- Header check; returns the unit count. -/
def header? (b : ByteArray) : Option Nat :=
  if b.size ≥ 10 && b.extract 0 4 == magic && u16 b 4 == 1 then some (u32 b 6) else none

def indexBase : Nat := 10
def entryWidth : Nat := 16

/-- The `i`-th index row: `(uid, offset, length)`. -/
def row (b : ByteArray) (i : Nat) : UInt64 × Nat × Nat :=
  let o := indexBase + entryWidth * i
  (u64 b o, u32 b (o + 8), u32 b (o + 12))

/-- Payload text of the `i`-th unit. -/
def text? (b : ByteArray) (i : Nat) : Option String :=
  let (_, off, len) := row b i
  String.fromUTF8? (b.extract off (off + len))

/-- Binary-search implementation (compiled code path). -/
def lookupBinary (b : ByteArray) (uid : UInt64) : Option String := Id.run do
  let some n := header? b | return none
  let mut lo := 0
  let mut hi := n
  for _ in [0:64] do
    if lo < hi then
      let mid := (lo + hi) / 2
      let (k, _, _) := row b mid
      if k == uid then return text? b mid
      else if k < uid then lo := mid + 1
      else hi := mid
  return none

/-- Linear-scan specification (kernel-visible body). -/
@[implemented_by lookupBinary]
def lookup (b : ByteArray) (uid : UInt64) : Option String :=
  match header? b with
  | none => none
  | some n =>
    match (List.range n).find? (fun i => (row b i).1 == uid) with
    | some i => text? b i
    | none => none

/-- Full verification: header, strict uid order, and every payload re-hashes
(SHA-256, first 8 bytes) to its index uid. -/
def verify (b : ByteArray) : Bool :=
  match header? b with
  | none => false
  | some n =>
    let uids := (List.range n).map (fun i => (row b i).1)
    strictlySorted uids &&
    (List.range n).all (fun i =>
      match text? b i with
      | some t => SHA256.uid64 t == (row b i).1
      | none => false)

/-- **Checker soundness.** If `verify` accepts a blob, its index uids are pairwise
distinct (strictly sorted) and every payload re-hashes to its own uid.  Large
shards rely on this theorem: the kernel proves the checker correct once, and the
compiled checker runs over the data (`scripture-lookup verify`). -/
theorem verify_sound (b : ByteArray) (h : verify b = true) :
    ∃ n, header? b = some n ∧ ((List.range n).map fun i => (row b i).1).Nodup ∧
      ∀ i ∈ List.range n, ∃ t, text? b i = some t ∧ SHA256.uid64 t = (row b i).1 := by
  unfold verify at h
  split at h
  · cases h
  · next n hn =>
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    refine ⟨n, hn, strictlySorted_nodup h.1, fun i hi => ?_⟩
    have := h.2 i hi
    split at this
    · next t ht => exact ⟨t, ht, by simpa using this⟩
    · cases this

end Scripture.Core.Corpus.Blob
