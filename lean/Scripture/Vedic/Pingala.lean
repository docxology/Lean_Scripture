/-!
# Layer 1 — Piṅgala's prosody: binary enumeration, the meru, and mātrā counts

Piṅgala's *Chandaḥśāstra* (chapter 8) enumerates the metres of `n` syllables,
each heavy (*guru*, G) or light (*laghu*, L), in a fixed order, the
*prastāra*, and gives two procedures: *naṣṭa* recovers the pattern in a given
row, and *uddiṣṭa* the row of a given pattern.  Read with G = 0 and L = 1,
least significant syllable first, the prastāra is binary counting.  Later
commentators arranged the number of patterns with a given number of heavy
syllables in a triangle (*meru-prastāra*), and Hemacandra counted the metres of
a given total length in morae (*mātrā*, L = 1, G = 2) by the recurrence now
named after Fibonacci.

Proved for every `n` (not by enumeration):

* `uddista_nasta`, `nasta_uddista` — naṣṭa and uddiṣṭa are mutually inverse;
  with `mem_prastara` and `prastara_nodup`, the prastāra lists every pattern of
  length `n` exactly once: a bijection onto `Fin (2^n)` (`prastara_length`);
* `meru_count` — the number of `n`-syllable patterns with `k` heavy syllables is
  the meru entry `meru n k` (Pascal's recurrence), and `meru_row_sum` — each
  row of the meru sums to `2^n`;
* `matra_sound`, `matra_complete`, `matra_count` — the metres of `m` morae are
  listed completely and correctly, and there are `fib (m + 1)` of them.
* `rowNo_nasta`, `rowNo_uddista` — the traditional 1-based row numbering, as an
  interface over `uddiṣṭa`: mutual inverse with *naṣṭa* under the text's numbering.

Not modelled: the names of the eight *gaṇa*s and the procedures *saṅkhyā* and
*adhvan*, which would require the corresponding passages of the *Chandaḥśāstra*
to be read against a critical edition before being encoded.

Layer: **L1** (grammars, recitation and combinatorial indices).
-/

namespace Scripture.Vedic.Pingala

/-- A syllable: heavy (*guru*) or light (*laghu*). -/
inductive Syl | guru | laghu
  deriving DecidableEq, Repr

open Syl

/-! ## Prastāra: naṣṭa and uddiṣṭa -/

/-- *Naṣṭa*: the pattern in row `k` (0-based) of the `n`-syllable prastāra. -/
def nasta : Nat → Nat → List Syl
  | 0, _ => []
  | n + 1, k => (if k % 2 = 0 then guru else laghu) :: nasta n (k / 2)

/-- *Uddiṣṭa*: the row of a pattern. -/
def uddista : List Syl → Nat
  | [] => 0
  | guru :: s => 2 * uddista s
  | laghu :: s => 2 * uddista s + 1

theorem nasta_length (n k : Nat) : (nasta n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [nasta, ih]

theorem uddista_lt (s : List Syl) : uddista s < 2 ^ s.length := by
  induction s with
  | nil => decide
  | cons x s ih => cases x <;> simp only [uddista, List.length_cons, Nat.pow_succ] <;> omega

theorem uddista_nasta (n k : Nat) (h : k < 2 ^ n) : uddista (nasta n k) = k := by
  induction n generalizing k with
  | zero => simp only [Nat.pow_zero] at h; simp [nasta, uddista]; omega
  | succ n ih =>
    have hk : k / 2 < 2 ^ n := by rw [Nat.pow_succ] at h; omega
    simp only [nasta]
    split
    · simp only [uddista, ih _ hk]; omega
    · simp only [uddista, ih _ hk]; omega

theorem nasta_uddista (s : List Syl) : nasta s.length (uddista s) = s := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    cases x
    · simp only [uddista, List.length_cons, nasta]
      have h1 : 2 * uddista s % 2 = 0 := by omega
      have h2 : 2 * uddista s / 2 = uddista s := by omega
      simp [h1, h2, ih]
    · simp only [uddista, List.length_cons, nasta]
      have h1 : (2 * uddista s + 1) % 2 = 1 := by omega
      have h2 : (2 * uddista s + 1) / 2 = uddista s := by omega
      simp [h1, h2, ih]

/-- The prastāra of `n`-syllable metres. -/
def prastara (n : Nat) : List (List Syl) := (List.range (2 ^ n)).map (nasta n)

theorem prastara_length (n : Nat) : (prastara n).length = 2 ^ n := by simp [prastara]

/-- Every `n`-syllable pattern occurs in the prastāra, and nothing else does. -/
theorem mem_prastara (n : Nat) (s : List Syl) : s ∈ prastara n ↔ s.length = n := by
  unfold prastara
  constructor
  · intro h
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp h
    exact nasta_length n k
  · intro h
    subst h
    exact List.mem_map.mpr ⟨uddista s, List.mem_range.mpr (uddista_lt s), nasta_uddista s⟩

/-- No pattern occurs twice: uddiṣṭa reads the row numbers back in order. -/
theorem prastara_uddista (n : Nat) : (prastara n).map uddista = List.range (2 ^ n) := by
  unfold prastara
  rw [List.map_map]
  conv => rhs; rw [← List.map_id (List.range (2 ^ n))]
  apply List.map_congr_left
  intro k hk
  exact uddista_nasta n k (List.mem_range.mp hk)

theorem prastara_nodup (n : Nat) : (prastara n).Nodup := by
  have h : ((prastara n).map uddista).Nodup := by rw [prastara_uddista]; exact List.nodup_range
  exact List.Pairwise.of_map uddista (fun a b hne hab => hne (congrArg uddista hab)) h

/-- The prastāra of three syllables: GGG, LGG, GLG, LLG, GGL, LGL, GLL, LLL. -/
theorem prastara_three :
    prastara 3 = [[guru, guru, guru], [laghu, guru, guru], [guru, laghu, guru], [laghu, laghu, guru],
      [guru, guru, laghu], [laghu, guru, laghu], [guru, laghu, laghu], [laghu, laghu, laghu]] := by
  decide

/-! ## Meru-prastāra -/

/-- Number of heavy syllables. -/
def gurus : List Syl → Nat
  | [] => 0
  | guru :: s => gurus s + 1
  | laghu :: s => gurus s

/-- All patterns of `n` syllables. -/
def words : Nat → List (List Syl)
  | 0 => [[]]
  | n + 1 => (words n).map (guru :: ·) ++ (words n).map (laghu :: ·)

/-- The meru-prastāra, by Pascal's recurrence. -/
def meru : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => meru n k + meru n (k + 1)

theorem words_length (n : Nat) : (words n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ]; omega

/-- **Meru.** The number of `n`-syllable patterns with `k` heavy syllables is `meru n k`. -/
theorem meru_count (n k : Nat) : (words n).countP (fun s => gurus s == k) = meru n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    simp only [words, List.countP_append, List.countP_map]
    cases k with
    | zero =>
      have h1 : (words n).countP ((fun s => gurus s == 0) ∘ (guru :: ·)) = 0 := by
        rw [List.countP_eq_zero]; intro s _; simp [gurus]
      have h2 : (words n).countP ((fun s => gurus s == 0) ∘ (laghu :: ·)) =
          (words n).countP (fun s => gurus s == 0) := by
        apply List.countP_congr; intro s _; simp [gurus]
      rw [h1, h2, ih]; simp [meru]
    | succ k =>
      have h1 : (words n).countP ((fun s => gurus s == k + 1) ∘ (guru :: ·)) =
          (words n).countP (fun s => gurus s == k) := by
        apply List.countP_congr; intro s _; simp [gurus]
      have h2 : (words n).countP ((fun s => gurus s == k + 1) ∘ (laghu :: ·)) =
          (words n).countP (fun s => gurus s == k + 1) := by
        apply List.countP_congr; intro s _; simp [gurus]
      rw [h1, h2, ih, ih]; rfl

/-- Partial sums `Σ_{k < m} f k`. -/
def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumTo f m + f m

theorem sumTo_shift (f : Nat → Nat) (m : Nat) : sumTo (fun k => f (k + 1)) m + f 0 = sumTo f (m + 1) := by
  induction m with
  | zero => simp [sumTo]
  | succ m ih => simp only [sumTo] at *; omega

theorem sumTo_add (f g : Nat → Nat) (m : Nat) : sumTo (fun k => f k + g k) m = sumTo f m + sumTo g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumTo, ih]; omega

theorem meru_zero (n : Nat) : meru n 0 = 1 := by cases n <;> rfl

theorem meru_above (n k : Nat) (h : n < k) : meru n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => cases k with
    | zero => omega
    | succ k => simp only [meru, ih k (by omega), ih (k + 1) (by omega)]

/-- **Boundary case.** The entry just beyond the diagonal is zero: this is the
instantiation of `meru_above` at `k = n + 1`, used implicitly in the row-sum proof. -/
theorem meru_beyond_diagonal (n : Nat) : meru n (n + 1) = 0 := meru_above n (n + 1) (by omega)


/-- **Row sums.** Each row of the meru sums to `2^n`. -/
theorem meru_row_sum (n : Nat) : sumTo (meru n) (n + 1) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 := sumTo_shift (meru (n + 1)) (n + 1)
    have h2 : sumTo (fun k => meru (n + 1) (k + 1)) (n + 1) =
        sumTo (meru n) (n + 1) + sumTo (fun k => meru n (k + 1)) (n + 1) := by
      rw [← sumTo_add]; rfl
    have h3 := sumTo_shift (meru n) (n + 1)
    have h4 : sumTo (meru n) (n + 1 + 1) = sumTo (meru n) (n + 1) + meru n (n + 1) := rfl
    rw [meru_above n (n + 1) (by omega)] at h4
    rw [meru_zero] at h1 h3
    rw [Nat.pow_succ]
    omega

/-- The fifth row of the meru: 1, 5, 10, 10, 5, 1. -/
theorem meru_five : (List.range 6).map (meru 5) = [1, 5, 10, 10, 5, 1] := by decide

/-! ## Mātrā metres (Hemacandra) -/

/-- Length in morae: L = 1, G = 2. -/
def matra : List Syl → Nat
  | [] => 0
  | guru :: s => matra s + 2
  | laghu :: s => matra s + 1

/-- All metres of `m` morae, by the last-syllable recurrence. -/
def matraWords : Nat → List (List Syl)
  | 0 => [[]]
  | 1 => [[laghu]]
  | m + 2 => (matraWords (m + 1)).map (laghu :: ·) ++ (matraWords m).map (guru :: ·)

/-- **Base cases.** The zero-metre list contains exactly the empty pattern; the
one-metre list contains exactly the single light syllable. -/
theorem matraWords_zero : matraWords 0 = [[]] := by decide
theorem matraWords_one : matraWords 1 = [[laghu]] := by decide


/-- The Fibonacci numbers. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- **Fibonacci at small arguments.** Values verified by computation. -/
theorem fib_small : fib 0 = 0 ∧ fib 1 = 1 ∧ fib 2 = 1 ∧ fib 3 = 2 ∧ fib 4 = 3 := by decide

/-- **Hemacandra's count at small arguments.** Verified by computation against
the Fibonacci values above. -/
theorem matra_count_small :
    (matraWords 0).length = 1 ∧ (matraWords 1).length = 1 ∧
    (matraWords 2).length = 2 ∧ (matraWords 3).length = 3 ∧
    (matraWords 4).length = 5 := by decide

theorem matra_sound (m : Nat) : ∀ s ∈ matraWords m, matra s = m := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m, ih with
    | 0, _ => intro s hs; simp [matraWords] at hs; subst hs; rfl
    | 1, _ => intro s hs; simp [matraWords] at hs; subst hs; rfl
    | m + 2, ih =>
      intro s hs
      simp only [matraWords, List.mem_append, List.mem_map] at hs
      rcases hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · simp [matra, ih (m + 1) (by omega) t ht]
      · simp [matra, ih m (by omega) t ht]

theorem matra_complete (s : List Syl) : s ∈ matraWords (matra s) := by
  induction s with
  | nil => simp [matra, matraWords]
  | cons x s ih =>
    cases x
    · show guru :: s ∈ matraWords (matra s + 2)
      simp only [matraWords, List.mem_append, List.mem_map]
      exact Or.inr ⟨s, ih, rfl⟩
    · show laghu :: s ∈ matraWords (matra s + 1)
      cases h : matra s with
      | zero =>
        have : s = [] := by
          cases s with
          | nil => rfl
          | cons y t => cases y <;> simp [matra] at h
        subst this; simp [matraWords]
      | succ m =>
        rw [h] at ih
        simp only [matraWords, List.mem_append, List.mem_map]
        exact Or.inl ⟨s, ih, rfl⟩

/-- **Hemacandra.** There are `fib (m + 1)` metres of `m` morae. -/
theorem matra_count (m : Nat) : (matraWords m).length = fib (m + 1) := by
  induction m using Nat.strongRecOn with
  | _ m ih =>
    match m, ih with
    | 0, _ => rfl
    | 1, _ => rfl
    | m + 2, ih =>
      simp only [matraWords, List.length_append, List.length_map, ih (m + 1) (by omega), ih m (by omega)]
      simp only [fib]; omega

/-- The first counts: 1, 2, 3, 5, 8, 13, 21, 34 metres of 1–8 morae. -/
theorem matra_counts : (List.range 8).map (fun m => (matraWords (m + 1)).length) = [1, 2, 3, 5, 8, 13, 21, 34] := by
  decide

/-! ## Row numbering as in the text -/

/-- The traditional 1-based row number of a pattern: its *uddiṣṭa* value plus one. -/
def rowNo (s : List Syl) : Nat := uddista s + 1

/-- The row numbered `k` (1-based) is `nasta n (k - 1)`. -/
theorem rowNo_nasta (n k : Nat) (h1 : 1 ≤ k) (h2 : k ≤ 2 ^ n) :
    rowNo (nasta n (k - 1)) = k := by
  have hb : k - 1 < 2 ^ n := by omega
  simp only [rowNo, uddista_nasta n (k - 1) hb]
  omega

/-- Reading the row number back with *naṣṭa* returns the pattern. -/
theorem rowNo_uddista (s : List Syl) : nasta s.length (rowNo s - 1) = s := by
  have hge : 1 ≤ rowNo s := by simp only [rowNo]; omega
  simp only [rowNo, Nat.add_sub_cancel] at *
  exact nasta_uddista s

end Scripture.Vedic.Pingala
