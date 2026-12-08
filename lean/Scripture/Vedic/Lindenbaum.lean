import Scripture.Vedic.LKu

/-!
# Layer 3 — Lindenbaum's lemma for LKu⁺ (Issue #12, step 1 of 4)

The completeness half of Thm. 3 (and Thm. 2) needs a **Lindenbaum's lemma**:
every consistent set of formulas extends to a maximally consistent one.  The
paper's Appendix A runs the argument over a *countable* enumeration of the
language, so the first mechanized step is an explicit surjection
`enumF : Nat → Formula` built in core Lean (no Mathlib `Set`, no Zorn):

* `pairNat a b = 2^a * (2b+1)` is an injection `Nat × Nat → Nat` (unique
  factorisation into a power of two times an odd number);
* `code : Formula → Nat` is the induced Gödel numbering, injective because the
  seven constructor tags `0,…,6` are distinct and `pairNat` is injective;
* the least-number principle on `Nat` selects the `k`-th valid code, giving
  `kthCode : Nat → Nat`, strictly increasing and onto the valid codes;
* `enumF k` is a formula whose code is `kthCode k`; it is surjective.

With the enumeration in hand, `Scripture.Vedic.LKuLindenbaum` extends a
consistent set to a maximal one by deciding `enumF 0, enumF 1, …` in turn.

Layer: **L3**.
-/

namespace Scripture.Vedic.Lindenbaum

open Scripture.Vedic.LKu

/-! ## An injective pairing on `Nat` -/

/-- `pairNat a b = 2^a * (2b + 1)`.  Injective: the power of two recovers `a`
(the 2-adic valuation) and the odd cofactor recovers `b`. -/
def pairNat (a b : Nat) : Nat := 2 ^ a * (2 * b + 1)

private theorem two_pow_pos (a : Nat) : 0 < 2 ^ a := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih (by decide)

theorem pairNat_inj_of_le {a b c d : Nat} (hle : a ≤ c)
    (h : pairNat a b = pairNat c d) : a = c ∧ b = d := by
  simp only [pairNat] at h
  have hpow : 2 ^ c = 2 ^ a * 2 ^ (c - a) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hle]
  rw [hpow] at h
  have hpos : 0 < 2 ^ a := two_pow_pos a
  have h2 : 2 * b + 1 = 2 ^ (c - a) * (2 * d + 1) :=
    Nat.eq_of_mul_eq_mul_left hpos <| by
      calc 2 ^ a * (2 * b + 1)
          = 2 ^ a * 2 ^ (c - a) * (2 * d + 1) := h
        _ = 2 ^ a * (2 ^ (c - a) * (2 * d + 1)) := by rw [Nat.mul_assoc]
  by_cases hca : c - a = 0
  · have hac : a = c := Nat.le_antisymm hle (Nat.le_of_sub_eq_zero hca)
    have hbd : b = d := by
      have hpow0 : 2 ^ (c - a) = 1 := by simp [hca]
      rw [hpow0, Nat.one_mul] at h2
      omega
    exact ⟨hac, hbd⟩
  · exfalso
    have h1 : c - a = (c - a - 1) + 1 := by omega
    have hp : 2 ^ (c - a) = 2 ^ (c - a - 1) * 2 := by
      rw [h1]
      simp [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [hp] at h2
    have h2' : 2 * b + 1 = 2 * (2 ^ (c - a - 1) * (2 * d + 1)) := by
      calc 2 * b + 1
          = 2 ^ (c - a - 1) * 2 * (2 * d + 1) := h2
        _ = 2 ^ (c - a - 1) * (2 * (2 * d + 1)) := by rw [Nat.mul_assoc]
        _ = 2 * (2 ^ (c - a - 1) * (2 * d + 1)) := by rw [Nat.mul_left_comm]
    omega

theorem pairNat_inj {a b c d : Nat} (h : pairNat a b = pairNat c d) : a = c ∧ b = d := by
  rcases Nat.le_total a c with hle | hle
  · exact pairNat_inj_of_le hle h
  · obtain ⟨hca, hdb⟩ := pairNat_inj_of_le hle h.symm
    exact ⟨hca.symm, hdb.symm⟩

theorem pairNat_tag_ne {t1 t2 x y : Nat} (ht : t1 ≠ t2)
    (h : pairNat t1 x = pairNat t2 y) : False :=
  ht (pairNat_inj h).1

/-! ## Gödel numbering of the language -/

/-- The Gödel number of a formula.  The seven constructors get distinct tags
`0,…,6`; binary constructors pair their two subformulas' codes. -/
def code : Formula → Nat
  | .atom n => pairNat 0 n
  | .bot => pairNat 1 0
  | .imp a b => pairNat 2 (pairNat (code a) (code b))
  | .univ a => pairNat 3 (code a)
  | .ob a b => pairNat 4 (pairNat (code a) (code b))
  | .forb a b => pairNat 5 (pairNat (code a) (code b))
  | .en a b => pairNat 6 (pairNat (code a) (code b))

/-- `code` is injective: distinct constructors give distinct tags, and equal
tags give equal (paired) sub-codes, so the induction goes through. -/
theorem code_inj : ∀ φ ψ : Formula, code φ = code ψ → φ = ψ := by
  intro φ
  induction φ with
  | atom n =>
    intro ψ h
    cases ψ with
    | atom m =>
      simp [code] at h
      exact congrArg Formula.atom (pairNat_inj h).2
    | bot => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | imp a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | univ a => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | ob a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | forb a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | en a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
  | bot =>
    intro ψ h
    cases ψ with
    | atom n => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | bot => simp [code] at h; exact rfl
    | imp a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | univ a => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | ob a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | forb a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | en a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
  | imp a b ih_a ih_b =>
    intro ψ h
    cases ψ with
    | imp a' b' =>
      simp [code] at h
      have h1 := (pairNat_inj h).2
      have h2 := pairNat_inj h1
      rw [ih_a a' h2.1, ih_b b' h2.2]
    | atom n => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | bot => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | univ a => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | ob a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | forb a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | en a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
  | univ a ih_a =>
    intro ψ h
    cases ψ with
    | atom n => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | bot => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | imp a' b' => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | univ a' =>
      simp [code] at h
      rw [ih_a a' (pairNat_inj h).2]
    | ob a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | forb a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | en a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
  | ob a b ih_a ih_b =>
    intro ψ h
    cases ψ with
    | atom n => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | bot => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | imp a' b' => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | univ a' => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | ob a' b' =>
      simp [code] at h
      have h1 := (pairNat_inj h).2
      have h2 := pairNat_inj h1
      rw [ih_a a' h2.1, ih_b b' h2.2]
    | forb a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | en a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
  | forb a b ih_a ih_b =>
    intro ψ h
    cases ψ with
    | atom n => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | bot => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | imp a' b' => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | univ a' => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | ob a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | forb a' b' =>
      simp [code] at h
      have h1 := (pairNat_inj h).2
      have h2 := pairNat_inj h1
      rw [ih_a a' h2.1, ih_b b' h2.2]
    | en a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
  | en a b ih_a ih_b =>
    intro ψ h
    cases ψ with
    | atom n => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | bot => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | imp a' b' => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | univ a' => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | ob a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | forb a b => simp [code] at h; exact absurd h (pairNat_tag_ne (by decide))
    | en a' b' =>
      simp [code] at h
      have h1 := (pairNat_inj h).2
      have h2 := pairNat_inj h1
      rw [ih_a a' h2.1, ih_b b' h2.2]

/-! ## The least-number principle and the enumeration -/

/-- A code is *valid* if some formula has it. -/
def isCode (n : Nat) : Prop := ∃ φ, code φ = n

theorem exists_isCode : ∃ n, isCode n := ⟨code Formula.bot, Formula.bot, rfl⟩

theorem existsCodeAbove (c : Nat) : ∃ n, isCode n ∧ c < n :=
  ⟨pairNat 0 (c + 1), ⟨Formula.atom (c + 1), by simp [code]⟩, by
    have : pairNat 0 (c + 1) = 2 * (c + 1) + 1 := by simp [pairNat]
    omega⟩

/-- Bounded least-number principle: a nonempty `{m ≤ n | P m}` has a least
element. -/
theorem nat_least_le (P : Nat → Prop) :
    ∀ n, (∃ m, m ≤ n ∧ P m) → ∃ m, m ≤ n ∧ P m ∧ ∀ k, k < m → ¬ P k := by
  intro n
  induction n with
  | zero =>
    rintro ⟨m, hm, hP⟩
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    exact ⟨0, Nat.zero_le 0, hP, fun k hk hPk => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    rintro ⟨m, hm, hP⟩
    by_cases hne : ∃ k, k ≤ n ∧ P k
    · obtain ⟨k, hk, hPk⟩ := hne
      obtain ⟨l, hl, hPl, hleast⟩ := ih ⟨k, hk, hPk⟩
      exact ⟨l, by omega, hPl, hleast⟩
    · have hm' : m = n + 1 :=
        Classical.byContradiction fun hne' => hne ⟨m, by omega, hP⟩
      subst hm'
      exact ⟨n + 1, by omega, hP, fun k hk hPk => hne ⟨k, by omega, hPk⟩⟩

/-- Least-number principle on `Nat`. -/
theorem nat_least (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, m < n → ¬ P m := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨m, _, hP, hmin⟩ := nat_least_le P n ⟨n, Nat.le_refl n, hn⟩
  exact ⟨m, hP, hmin⟩

/-- `kthCode k` is the `k`-th valid code in increasing order. -/
noncomputable def kthCode : Nat → Nat
  | 0 => Classical.choose (nat_least isCode exists_isCode)
  | k + 1 =>
    Classical.choose
      (nat_least (fun n => isCode n ∧ kthCode k < n) (existsCodeAbove (kthCode k)))

theorem kthCode_zero_spec_raw :
    isCode (kthCode 0) ∧ ∀ m, m < kthCode 0 → ¬ isCode m :=
  Classical.choose_spec (nat_least isCode exists_isCode)

theorem kthCode_zero_spec : isCode (kthCode 0) ∧ ∀ m, isCode m → kthCode 0 ≤ m := by
  obtain ⟨hcode, hmin⟩ := kthCode_zero_spec_raw
  refine ⟨hcode, ?_⟩
  intro m hm
  exact Classical.byContradiction fun hnot => hmin m (by omega) hm

theorem kthCode_succ_spec_raw (k : Nat) :
    (isCode (kthCode (k + 1)) ∧ kthCode k < kthCode (k + 1)) ∧
      ∀ m, m < kthCode (k + 1) → ¬ (isCode m ∧ kthCode k < m) :=
  Classical.choose_spec
    (nat_least (fun n => isCode n ∧ kthCode k < n) (existsCodeAbove (kthCode k)))

theorem kthCode_succ_spec (k : Nat) :
    isCode (kthCode (k + 1)) ∧ kthCode k < kthCode (k + 1) ∧
      ∀ m, kthCode k < m → isCode m → kthCode (k + 1) ≤ m := by
  obtain ⟨⟨hcode, hlt⟩, hmin⟩ := kthCode_succ_spec_raw k
  refine ⟨hcode, hlt, ?_⟩
  intro m hm hcode_m
  exact Classical.byContradiction fun hnot => hmin m (by omega) ⟨hcode_m, hm⟩

theorem kthCode_isCode : ∀ k, isCode (kthCode k)
  | 0 => kthCode_zero_spec.1
  | k + 1 => (kthCode_succ_spec k).1

/-- `kthCode` is at least the identity (it is strictly increasing from ≥ 0). -/
theorem kthCode_ge_id : ∀ k, k ≤ kthCode k := by
  intro k
  induction k with
  | zero => omega
  | succ k ih =>
    have h := (kthCode_succ_spec k).2.1
    omega

/-- Every valid code `≤ kthCode k` is one of `kthCode 0, …, kthCode k`. -/
theorem kthCode_cov : ∀ k, ∀ c, isCode c → c ≤ kthCode k → ∃ j ≤ k, kthCode j = c := by
  intro k
  induction k with
  | zero =>
    intro c hc hle
    have h0 := kthCode_zero_spec.2 c hc
    have : c = kthCode 0 := by omega
    exact ⟨0, by omega, this.symm⟩
  | succ k ih =>
    intro c hc hle
    by_cases hck : c ≤ kthCode k
    · obtain ⟨j, hjk, hj⟩ := ih c hc hck
      exact ⟨j, by omega, hj⟩
    · have hgt : kthCode k < c := Nat.gt_of_not_le hck
      have hge : kthCode (k + 1) ≤ c := (kthCode_succ_spec k).2.2 c hgt hc
      have : c = kthCode (k + 1) := by omega
      exact ⟨k + 1, by omega, this.symm⟩

/-- `kthCode` is onto the valid codes. -/
theorem kthCode_surj : ∀ c, isCode c → ∃ k, kthCode k = c := by
  intro c hc
  obtain ⟨j, _, hj⟩ := kthCode_cov c c hc (kthCode_ge_id c)
  exact ⟨j, hj⟩

/-- **The enumeration.** `enumF k` is a formula with Gödel number `kthCode k`;
it is surjective, so every formula is decided at some finite stage. -/
noncomputable def enumF (k : Nat) : Formula := Classical.choose (kthCode_isCode k)

theorem enumF_spec (k : Nat) : code (enumF k) = kthCode k :=
  Classical.choose_spec (kthCode_isCode k)

theorem enumF_surj : ∀ φ : Formula, ∃ k, enumF k = φ := by
  intro φ
  obtain ⟨j, hj⟩ := kthCode_surj (code φ) ⟨φ, rfl⟩
  exact ⟨j, code_inj (enumF j) φ (by rw [enumF_spec, hj])⟩


/-- `extend S φ` is the set `S ∪ {φ}`, as a predicate. -/
def extend (S : Formula → Prop) (φ : Formula) : Formula → Prop :=
  fun ψ => S ψ ∨ ψ = φ

/-- Derivability from a set of hypotheses `Γ`: the Hilbert axioms (inherited
from `Deriv`) together with modus ponens, with `Γ` available as hypotheses.
Necessitation is *not* a hypothesis rule — it is already inside `Deriv` — so
`Proves {}` coincides with `Deriv` and the deduction theorem goes through. -/
inductive Proves (Γ : Formula → Prop) : Formula → Prop
  | hyp {φ} : Γ φ → Proves Γ φ
  | ax {φ} : Deriv φ → Proves Γ φ
  | mp {φ ψ} : Proves Γ (.imp φ ψ) → Proves Γ φ → Proves Γ ψ

/-- `Γ` is consistent when it does not prove `⊥`. -/
def Consistent (Γ : Formula → Prop) : Prop := ¬ Proves Γ Formula.bot

/-- Derivability is monotone in the hypotheses. -/
theorem Proves.mono {Γ Δ : Formula → Prop} (h : ∀ φ, Γ φ → Δ φ) :
    ∀ {ψ : Formula}, Proves Γ ψ → Proves Δ ψ := by
  intro ψ p
  refine Proves.rec (motive := fun a _ => Proves Δ a) ?_ ?_ ?_ p
  · intro hφ hΓ; exact .hyp (h hφ hΓ)
  · intro hd hD; exact .ax hD
  · intro _ _ _ _ ih1 ih2; exact .mp ih1 ih2

private theorem bool_cases (b : Bool) : b = true ∨ b = false := by
  cases b <;> simp

/-- `ψ → (φ → ψ)`. -/
private theorem taut_imp_imp {φ ψ : Formula} : Taut (.imp ψ (.imp φ ψ)) := by
  intro f
  simp only [propEval]
  rcases bool_cases (propEval f ψ) with hψ | hψ <;>
    rcases bool_cases (propEval f φ) with hφ | hφ <;>
    simp [hψ, hφ]

/-- `φ → φ`. -/
private theorem taut_imp_self {φ : Formula} : Taut (.imp φ φ) := by
  intro f
  simp only [propEval]
  rcases bool_cases (propEval f φ) with hφ | hφ <;> simp [hφ]

/-- The `K`-shape `((φ → (χ → ψ)) → ((φ → χ) → (φ → ψ)))`. -/
private theorem taut_K {φ χ ψ : Formula} :
    Taut (.imp (.imp φ (.imp χ ψ)) (.imp (.imp φ χ) (.imp φ ψ))) := by
  intro f
  simp only [propEval]
  rcases bool_cases (propEval f φ) with hφ | hφ <;>
    rcases bool_cases (propEval f χ) with hχ | hχ <;>
    rcases bool_cases (propEval f ψ) with hψ | hψ <;>
    simp [hφ, hχ, hψ]
/-- Deduction theorem: if `ψ` is derivable from `Γ ∪ {φ}`, then `φ → ψ` is
derivable from `Γ`. -/
theorem Proves.deduction {Γ : Formula → Prop} {φ ψ : Formula}
    (h : Proves (extend Γ φ) ψ) : Proves Γ (.imp φ ψ) := by
  refine Proves.rec (motive := fun a _ => Proves Γ (.imp φ a)) ?_ ?_ ?_ h
  · intro χ a
    rcases a with hΓ | hEq
    · exact .mp (.ax (Deriv.taut taut_imp_imp)) (.hyp hΓ)
    · rw [hEq]; exact .ax (Deriv.taut taut_imp_self)
  · intro χ hd
    exact .ax (Deriv.mp (Deriv.taut taut_imp_imp) hd)
  · intro _ _ _ _ ih1 ih2
    exact .mp (.mp (.ax (Deriv.taut taut_K)) ih1) ih2

/-- Finite support (compactness of derivation trees): if the family `Γ n` is
monotone in `n` and `φ` is provable from the union `fun ψ => ∃ n, Γ n ψ`, then
`φ` is already provable from a single `Γ N`. -/
theorem Proves.bounded {Γ : Nat → (Formula → Prop)}
    (hmono : ∀ {n m : Nat}, n ≤ m → ∀ ψ, Γ n ψ → Γ m ψ)
    {φ : Formula} (h : Proves (fun ψ => ∃ n, Γ n ψ) φ) :
    ∃ N, Proves (Γ N) φ := by
  refine Proves.rec (motive := fun a _ => ∃ N, Proves (Γ N) a) ?_ ?_ ?_ h
  · intro ψ hmem
    obtain ⟨n, hn⟩ := hmem
    exact ⟨n, .hyp hn⟩
  · intro ψ hd
    exact ⟨0, .ax hd⟩
  · intro _ _ _ _ ih1 ih2
    obtain ⟨N1, h1⟩ := ih1
    obtain ⟨N2, h2⟩ := ih2
    refine ⟨max N1 N2, ?_⟩
    exact .mp
      (Proves.mono (fun χ hχ => hmono (Nat.le_max_left N1 N2) χ hχ) h1)
      (Proves.mono (fun χ hχ => hmono (Nat.le_max_right N1 N2) χ hχ) h2)

/-- The Lindenbaum construction: `lindStep T φ` adjoins `φ` to `T` when that
preserves consistency, and otherwise adjoins `¬φ`.  The decision is classical
(excluded middle on a `Prop`-valued condition). -/
noncomputable def lindStep (T : Formula → Prop) (φ : Formula) : Formula → Prop :=
  @dite (Formula → Prop) (Consistent (extend T φ)) (Classical.propDecidable _)
    (fun _ => extend T φ)
    (fun _ => extend T (Formula.neg φ))

/-- The Lindenbaum sequence over a countable enumeration: `lindSeq S 0 = S` and
`lindSeq S (n+1)` decides `enumF n` against `lindSeq S n`. -/
noncomputable def lindSeq (S : Formula → Prop) : Nat → (Formula → Prop)
  | 0 => S
  | n + 1 => lindStep (lindSeq S n) (enumF n)

/-- `lindStep` is the "yes" branch when the adjunction is consistent. -/
theorem lindStep_pos {T : Formula → Prop} {φ : Formula}
    (h : Consistent (extend T φ)) : lindStep T φ = extend T φ := by
  simp [lindStep, dif_pos h]

/-- `lindStep` is the "no" branch when the adjunction is inconsistent. -/
theorem lindStep_neg {T : Formula → Prop} {φ : Formula}
    (h : ¬ Consistent (extend T φ)) : lindStep T φ = extend T (Formula.neg φ) := by
  simp [lindStep, dif_neg h]

/-- The sequence starts at `S`. -/
@[simp] theorem lindSeq_zero (S : Formula → Prop) : lindSeq S 0 = S := rfl

/-- The successor step, "yes" branch. -/
theorem lindSeq_succ_pos (S : Formula → Prop) (n : Nat)
    (h : Consistent (extend (lindSeq S n) (enumF n))) :
    lindSeq S (n + 1) = extend (lindSeq S n) (enumF n) := by
  simp [lindSeq, lindStep_pos h]

/-- The successor step, "no" branch. -/
theorem lindSeq_succ_neg (S : Formula → Prop) (n : Nat)
    (h : ¬ Consistent (extend (lindSeq S n) (enumF n))) :
    lindSeq S (n + 1) = extend (lindSeq S n) (Formula.neg (enumF n)) := by
  simp [lindSeq, lindStep_neg h]

/-- Each step extends the previous set. -/
theorem lindSeq_step (S : Formula → Prop) (n : Nat) :
    ∀ φ, (lindSeq S n) φ → (lindSeq S (n + 1)) φ := by
  intro φ hφ
  by_cases h : Consistent (extend (lindSeq S n) (enumF n))
  · rw [lindSeq_succ_pos S n h]; exact Or.inl hφ
  · rw [lindSeq_succ_neg S n h]; exact Or.inl hφ

/-- Iterated extension: `lindSeq S n ⊆ lindSeq S (n + k)`. -/
theorem lindSeq_step_iter (S : Formula → Prop) (n : Nat) :
    ∀ k φ, (lindSeq S n) φ → (lindSeq S (n + k)) φ := by
  intro k
  induction k with
  | zero => intro φ hφ; exact hφ
  | succ k ih =>
    intro φ hφ
    rw [Nat.add_succ]
    exact lindSeq_step S (n + k) φ (ih φ hφ)

/-- The Lindenbaum sequence is monotone in the index. -/
theorem lindSeq_mono (S : Formula → Prop) :
    ∀ {n m : Nat}, n ≤ m → ∀ φ, (lindSeq S n) φ → (lindSeq S m) φ := by
  intro n m hle φ hφ
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  rw [hk]
  exact lindSeq_step_iter S n k φ hφ

/-- Each Lindenbaum step is consistent: `lindSeq S n` is consistent for every
`n`, given `S` consistent. -/
theorem lindSeq_consistent (S : Formula → Prop) (hS : Consistent S) :
    ∀ n, Consistent (lindSeq S n) := by
  intro n
  induction n with
  | zero => simpa using hS
  | succ n ih =>
    by_cases h : Consistent (extend (lindSeq S n) (enumF n))
    · rw [lindSeq_succ_pos S n h]; exact h
    · rw [lindSeq_succ_neg S n h]
      intro hneg
      have hP : Proves (extend (lindSeq S n) (enumF n)) Formula.bot :=
        Classical.byContradiction h
      have hD : Proves (lindSeq S n) (Formula.neg (enumF n)) :=
        Proves.deduction hP
      have hD2 : Proves (lindSeq S n) (Formula.neg (Formula.neg (enumF n))) :=
        Proves.deduction hneg
      exact ih (Proves.mp hD2 hD)

/-- The Lindenbaum extension: the union of the Lindenbaum sequence. -/
def lindUnion (S : Formula → Prop) : Formula → Prop :=
  fun φ => ∃ n, (lindSeq S n) φ

/-- The Lindenbaum extension contains `S`. -/
theorem lindUnion_sub (S : Formula → Prop) : ∀ φ, S φ → lindUnion S φ :=
  fun φ hφ => ⟨0, hφ⟩

/-- The Lindenbaum extension is consistent. -/
theorem lindUnion_consistent (S : Formula → Prop) (hS : Consistent S) :
    Consistent (lindUnion S) := by
  intro hbot
  obtain ⟨N, hN⟩ := Proves.bounded (hmono := lindSeq_mono S) hbot
  exact lindSeq_consistent S hS N hN

/-- Every formula is decided at the next Lindenbaum step: it or its negation
enters the sequence. -/
theorem lindSeq_decides (S : Formula → Prop) (n : Nat) :
    (lindSeq S (n + 1)) (enumF n) ∨ (lindSeq S (n + 1)) (Formula.neg (enumF n)) := by
  by_cases h : Consistent (extend (lindSeq S n) (enumF n))
  · left
    rw [lindSeq_succ_pos S n h]
    exact Or.inr rfl
  · right
    rw [lindSeq_succ_neg S n h]
    exact Or.inr rfl

/-- The Lindenbaum extension is complete: every formula or its negation lies in
it. -/
theorem lindUnion_complete (S : Formula → Prop) :
    ∀ φ, lindUnion S φ ∨ lindUnion S (Formula.neg φ) := by
  intro φ
  obtain ⟨n, hn⟩ := enumF_surj φ
  cases lindSeq_decides S n with
  | inl hpos =>
    left
    rw [hn] at hpos
    exact ⟨n + 1, hpos⟩
  | inr hneg =>
    right
    rw [hn] at hneg
    exact ⟨n + 1, hneg⟩

/-- **Lindenbaum's lemma**: every consistent set of formulas is contained in a
consistent, complete set. -/
theorem lindenbaum (S : Formula → Prop) (hS : Consistent S) :
    ∃ T : Formula → Prop, (∀ φ, S φ → T φ) ∧ Consistent T ∧
      ∀ φ, T φ ∨ T (Formula.neg φ) :=
  ⟨lindUnion S, lindUnion_sub S, lindUnion_consistent S hS, lindUnion_complete S⟩

end Scripture.Vedic.Lindenbaum