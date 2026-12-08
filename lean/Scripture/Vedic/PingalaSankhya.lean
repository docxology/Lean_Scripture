import Scripture.Vedic.Pingala

/-!
# Layer 1 — Piṅgala's saṅkhyā and adhvan

`Vedic/Pingala.lean` enumerates the metres of `n` syllables (the *prastāra*),
counts the patterns with a given number of heavy syllables (the *meru*), and
counts the metres of a given total length in morae (Hemacandra's Fibonacci
recurrence).  It leaves two of Piṅgala's procedures unmodelled: *saṅkhyā*, the
counting of the metres, and *adhvan*, the reckoning of recitation time.  This
module encodes both over the representations already available.

*Saṅkhyā.*  `sankhya n k` counts the `n`-syllable metres with exactly `k` heavy
(*guru*) syllables, as a `countP` over the complete enumeration `words n`.  It
is proved to be the meru entry (`sankhya_eq_meru`), so the counting procedure
agrees with the meru recurrence, and its row sums to the number of `n`-syllable
metres, `2^n` (`sankhya_total`), which is also the length of the prastāra
(`sankhya_prastara`).

*Adhvan.*  Recitation time is measured in mātrā units, one light syllable
taking one mātrā and one heavy syllable two, so the recitation time of a metre
is its mātrā count.  `adhvan` is this reckoning; it is additive over a
sequence of metres (`adhvan_append`, via `matra_append`), and every metre of
the `m`-mora enumeration takes exactly `m` mātrās to recite (`adhvan_mora`).

Not modelled: the names of the eight *gaṇa*s; the encoding here follows the
counting and recitation-time readings of the two procedures, pending the
corresponding passages of the *Chandaḥśāstra* read against a critical edition.

Layer: **L1** (grammars, recitation and combinatorial indices).
-/

namespace Scripture.Vedic.PingalaSankhya

open Scripture.Vedic.Pingala

/-! ## Saṅkhyā: counting the metres -/

/-- Saṅkhyā: the number of `n`-syllable metres with exactly `k` heavy (*guru*)
syllables, counted over the complete enumeration `words n` of `n`-syllable
patterns. -/
def sankhya (n k : Nat) : Nat := (words n).countP (fun s => gurus s == k)

/-- **Correctness.** The saṅkhyā count is the meru entry: counting the patterns
with `k` heavy syllables reproduces the meru recurrence. -/
theorem sankhya_eq_meru (n k : Nat) : sankhya n k = meru n k := meru_count n k

/-- Partial sums agree when the summands agree pointwise. -/
theorem sumTo_congr (f g : Nat → Nat) (m : Nat) (h : ∀ k, f k = g k) :
    sumTo f m = sumTo g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumTo, ih, h]

/-- **Total.** The saṅkhyā row sums to the number of `n`-syllable metres. -/
theorem sankhya_total (n : Nat) : sumTo (sankhya n) (n + 1) = 2 ^ n := by
  rw [sumTo_congr (sankhya n) (meru n) (n + 1) (fun k => sankhya_eq_meru n k)]
  exact meru_row_sum n

/-- The prastāra enumerates the same metres: its length is the saṅkhyā total. -/
theorem sankhya_prastara (n : Nat) : (prastara n).length = sumTo (sankhya n) (n + 1) := by
  rw [prastara_length, ← sankhya_total]

/-! ## Adhvan: reckoning recitation time -/

/-- The recitation time (*adhvan*) of a metre, in mātrā units: a light
(*laghu*) syllable takes one mātrā and a heavy (*guru*) syllable two, so the
recitation time is the mātrā count. -/
def adhvan (s : List Syl) : Nat := matra s

/-- The mātrā count is additive over concatenation. -/
theorem matra_append (s t : List Syl) : matra (s ++ t) = matra s + matra t := by
  induction s with
  | nil => simp [matra]
  | cons x s ih => cases x <;> simp [matra, ih] <;> omega

/-- **Recitation time is additive.** Reciting two metres in succession takes the
sum of their recitation times. -/
theorem adhvan_append (s t : List Syl) : adhvan (s ++ t) = adhvan s + adhvan t := by
  simp [adhvan, matra_append]

/-- **Correctness.** Every metre of the `m`-mora enumeration takes exactly `m`
mātrās to recite. -/
theorem adhvan_mora (m : Nat) : ∀ s ∈ matraWords m, adhvan s = m := by
  intro s hs
  simp only [adhvan]
  exact matra_sound m s hs

end Scripture.Vedic.PingalaSankhya
