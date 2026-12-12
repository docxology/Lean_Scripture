import Scripture.Vedic.GbMDLBranchGeneral

/-!
# Layer 3 — GbMDL: the branch recursion at rank zero, and why the subformula
alphabet closure cannot decide it

`GbMDLBranchGeneral` characterized the general branch at every rank by the
closed form `BranchClosed (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)`:
one constructor per rule, canonical tails `keepNot U`, and a rank-bounded `cut`
constructor whose premises carry the alphabet grown by `sub a`.  It recorded
the exact criterion's decidability as open, because the cut constructor admits
cuts on unboundedly many atoms; the proposed route was the **subformula
property**, in the form of the alphabet closure

`BranchClosed U k Γ Δ → BranchClosed (U ++ sub Γ ++ sub Δ) k Γ Δ`.

This module decides that route, negatively, and settles the fragment where
decidability does follow.

## What is proved

### §0. The subformula universe of a context

`subAll Γ = Γ.flatMap sub` collects the subformulas of a context;
`alphabet U Γ Δ = U ++ subAll Γ ++ subAll Δ` is the widened alphabet of the
proposed closure.  `keepNot_eq_nil_of_subset` records the operative fact: a
canonical tail is empty as soon as every context formula is forbidden.

### §1. Rank monotonicity

`branchClosed_mono_rank` — the closed form is monotone in the cut-rank budget.

### §2. The rank-zero atomic fragment

* `not_branchClosed_zero_atom` — at rank zero the `cut` constructor is
  degenerate (the cut formula has rank zero, hence is an atom or `⊥`), so over
  atom/`⊥` contexts no derivation exists as soon as `⊥` is absent from the left
  context and no atom is shared.
* `not_branchClosed_zero_nil` — its empty-left-context instance.
* `not_branchClosed_zero_shape` — the inert-implication invariant: a left
  context built from atoms, `⊥` and the distinguished implication
  `keyImp = atom 0 → atom 1` is also impossible when every context formula is
  forbidden, the right context is atom/`⊥`-only, `⊥` is absent and no atom is
  shared.  The distinguished implication is inert because its `→L` premise has
  the empty canonical tail, which the atomic lemma rejects.

### §3. The alphabet-closure rewriting is false

The concrete branch-shaped instance is `S = []`, `a = ⊥`, `c = atom 2`,
`x = atom 0`, `y = atom 1`, `Γ = [atom 0 → atom 1]`, `Δ = []`, i.e.
`cexΓ = [atom 0, atom 0 → atom 1]`, `cexΔ = [atom 1, atom 2]`, with alphabet
`cexU = sub (atom 2) ++ sub ⊥`.

* `cex_holds` — the closed form holds at `cexU` (one `→L`, two initial
  sequents); `cex_leftBranch` — the branch obligation itself holds at the
  instance.
* `cex_refuted` — it fails at `alphabet cexU cexΓ cexΔ`.
* `alphabet_closure_false` — the conjunction, stated in the literal branch
  shape `branchForbidden [] ⊥ (atom 2)`.
* `not_alphabet_closure` — hence the proposed implication is not a theorem for
  arbitrary alphabets.

The failure is not about cut formulas: `cex_holds` has **no cut node**.  The
alphabet is the *forbidden* set, so growing it shrinks the canonical tails
`keepNot U Γ`; at the widened alphabet the `→L` premise becomes the empty
context `[] ⊢ atom 0, atom 1, atom 2`, which rank-zero atomic reasoning
refutes.  The widening changes the recursion instead of preserving it, so the
"minimal derivation" proof of the subformula property cannot be repaired by
replacing `U` with `U ++ sub Γ ++ sub Δ`; the correct parameter for bounding
cuts is a finite **cut-candidate list**, not the forbidden alphabet.

### §4. Decidability at rank zero over the atomic fragment

* `branchClosed_zero_atom_iff` — over atom/`⊥` contexts the exact rank-zero
  closed form is equivalent to `⊥ ∈ Γ` or a shared atom.
* `branchClosed_zero_atom_iff_bounded` — the same with the atomic quantifier
  bounded by `atomsOf Γ`.
* `branchClosed_zero_atom_decidable` — the decision procedure.
* `leftBranch_zero_atom_iff` / `rightBranch_zero_atom_iff` — the exact branch
  obligations at rank zero over the fragment: `⊥` on the left or a shared atom.
* `leftBranch_zero_atom_decidable` / `rightBranch_zero_atom_decidable` — the
  branch obligations themselves are decidable over the fragment, by composing
  `leftBranch_iff_branchClosed` / `rightBranch_iff_branchClosed` with the
  procedure.

## What remains, exactly

1. **The general criterion is not decided.**  `BranchClosed U k Γ Δ` still
   contains the unrestricted rank-bounded `cut` constructor; `not_alphabet_closure`
   shows that the subformula-closure route as stated cannot bound it, because
   the alphabet is contravariant in the canonical tails.  A decidability proof
   must bound the cut formulas by a finite candidate list `A` and prove the
   normalization `BranchClosed U k Γ Δ → BranchClosed[A] U k Γ Δ`; no such
   normalization is claimed or proved here.
2. **The rank-zero fragment outside atom/`⊥` contexts is open.**  The
   decidability theorem covers `AtomicList` contexts only.  The `NoBoxOb`
   fragment at rank zero still admits `→L`/`→R` roots whose canonical tails can
   retain an implication and re-fire it; the atomic lemma does not extend to
   that recursion, and no counterexample to its decidability is known.
3. **The fold's coverage.**  The decidable branch criterion composes with
   `leftBranch_iff_branchClosed`/`rightBranch_iff_branchClosed`, hence with
   `GbMDLBranchGeneral.cutFold_of_branchClosed` on the atomic rank-zero
   fragment; outside that fragment the fold's branch hypothesis remains
   undecided.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLBranchDecide

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLBranchGeneral
open Scripture.Vedic.GbMDLLeafSeq4
open Scripture.Vedic.GbMDLEssentialRoot

/-! ## 0. The subformula closure of a context -/

/-- All subformulas of a list of formulas. -/
def subAll (Γ : List Formula) : List Formula := Γ.flatMap sub

theorem mem_subAll {Γ : List Formula} {x : Formula} :
    x ∈ subAll Γ ↔ ∃ γ ∈ Γ, x ∈ sub γ :=
  List.mem_flatMap

theorem self_mem_subAll {Γ : List Formula} {γ : Formula} (h : γ ∈ Γ) :
    γ ∈ subAll Γ :=
  List.mem_flatMap.mpr ⟨γ, h, self_mem_sub γ⟩

theorem subAll_append (Γ Δ : List Formula) :
    subAll (Γ ++ Δ) = subAll Γ ++ subAll Δ :=
  List.flatMap_append

theorem subAll_mono {Γ Γ' : List Formula} (h : ∀ z ∈ Γ, z ∈ Γ') :
    ∀ z ∈ subAll Γ, z ∈ subAll Γ' := by
  intro z hz
  obtain ⟨γ, hγ, hzγ⟩ := List.mem_flatMap.mp hz
  exact List.mem_flatMap.mpr ⟨γ, h γ hγ, hzγ⟩

theorem subAll_cons (a : Formula) (Γ : List Formula) :
    subAll (a :: Γ) = sub a ++ subAll Γ := rfl

/-- The widened alphabet proposed by the naive "alphabet closure" of the
branch recursion: the forbidden alphabet plus the sequent's subformula
universe. -/
def alphabet (U Γ Δ : List Formula) : List Formula :=
  U ++ subAll Γ ++ subAll Δ

theorem mem_alphabet_left {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ U) :
    z ∈ alphabet U Γ Δ :=
  List.mem_append_left _ (List.mem_append_left _ hz)

theorem mem_alphabet_Γ {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ subAll Γ) :
    z ∈ alphabet U Γ Δ :=
  List.mem_append_left _ (List.mem_append_right _ hz)

theorem mem_alphabet_Δ {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ subAll Δ) :
    z ∈ alphabet U Γ Δ :=
  List.mem_append_right _ hz

theorem mem_alphabet_self_Γ {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ Γ) :
    z ∈ alphabet U Γ Δ :=
  mem_alphabet_Γ (self_mem_subAll hz)

theorem mem_alphabet_self_Δ {U Γ Δ : List Formula} {z : Formula} (hz : z ∈ Δ) :
    z ∈ alphabet U Γ Δ :=
  mem_alphabet_Δ (self_mem_subAll hz)

/-- A canonical tail is empty as soon as every context formula is forbidden. -/
theorem keepNot_eq_nil_of_subset {U Γ : List Formula} (h : ∀ z ∈ Γ, z ∈ U) :
    keepNot U Γ = [] := by
  rw [keepNot, List.filter_eq_nil_iff]
  intro z hz hp
  have hzU : z ∈ U := h z hz
  simp [hzU] at hp

/-! ## 1. Monotonicity in the rank budget -/

/-- The branch closed form is monotone in the cut-rank budget. -/
theorem branchClosed_mono_rank {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosed U k Γ Δ) :
    ∀ {k' : Nat}, k ≤ k' → BranchClosed U k' Γ Δ := by
  induction h with
  | bot hb => intro k' _; exact .bot hb
  | ax hp hq => intro k' _; exact .ax hp hq
  | impL hm h1 h2 ih1 ih2 => intro k' hk; exact .impL hm (ih1 hk) (ih2 hk)
  | impR hm h0 ih0 => intro k' hk; exact .impR hm (ih0 hk)
  | four hm h0 ih0 => intro k' hk; exact .four hm (ih0 hk)
  | t hm h0 ih0 => intro k' hk; exact .t hm (ih0 hk)
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      intro k' hk; exact .mon h1 h2 (ih1 hk) (ih2 hk) (ih3 hk)
  | d1 h1 h0 ih0 => intro k' hk; exact .d1 h1 (ih0 hk)
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      intro k' hk; exact .d2 h1 h2 (ih0 hk) (ih1 hk) (ih2 hk)
  | cut hrank h1 h2 ih1 ih2 =>
      intro k' hk
      exact .cut (by omega) (ih1 hk) (ih2 hk)

/-- Successor form of the rank monotonicity. -/
theorem branchClosed_succ {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosed U k Γ Δ) : BranchClosed U (k + 1) Γ Δ :=
  branchClosed_mono_rank h (Nat.le_succ k)

/-- A formula is an atom or `⊥`. -/
def AtomOrBot (z : Formula) : Prop := z = Formula.bot ∨ ∃ p, z = Formula.atom p

/-- A context all of whose members are atoms or `⊥`. -/
def AtomicList (Γ : List Formula) : Prop := ∀ z ∈ Γ, AtomOrBot z

/-- The distinguished implication of the branch counterexample,
`atom 0 → atom 1`. -/
def keyImp : Formula := Formula.imp (Formula.atom 0) (Formula.atom 1)

/-- A formula is an atom, `⊥`, or the distinguished implication `keyImp`. -/
def AtomBotImp (z : Formula) : Prop := AtomOrBot z ∨ z = keyImp

theorem not_atomOrBot_imp (x y : Formula) : ¬ AtomOrBot (Formula.imp x y) := by
  intro h
  rcases h with h | ⟨p, hp⟩
  · cases h
  · cases hp

theorem not_atomOrBot_box (b : Formula) : ¬ AtomOrBot (Formula.box b) := by
  intro h
  rcases h with h | ⟨p, hp⟩
  · cases h
  · cases hp

theorem not_atomOrBot_ob (x y : Formula) : ¬ AtomOrBot (Formula.ob x y) := by
  intro h
  rcases h with h | ⟨p, hp⟩
  · cases h
  · cases hp

theorem not_atomBotImp_box (b : Formula) : ¬ AtomBotImp (Formula.box b) := by
  intro h
  rcases h with (h | ⟨p, hp⟩) | h
  · cases h
  · cases hp
  · cases h

theorem not_atomBotImp_ob (x y : Formula) : ¬ AtomBotImp (Formula.ob x y) := by
  intro h
  rcases h with (h | ⟨p, hp⟩) | h
  · cases h
  · cases hp
  · cases h

theorem atomBotImp_imp_iff {x y : Formula} :
    AtomBotImp (Formula.imp x y) ↔ x = Formula.atom 0 ∧ y = Formula.atom 1 := by
  constructor
  · intro h
    rcases h with (h | ⟨p, hp⟩) | h
    · cases h
    · cases hp
    · injection h with h1 h2
      exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    exact Or.inr rfl

/-- **No rank-zero derivation of an atomic, bot-free, non-initial sequent.**
At rank zero the cut constructor is degenerate (the cut formula is an atom or
`⊥`), so over atom/`⊥` contexts the recursion is exactly the initial-sequent
test. -/
theorem not_branchClosed_zero_atom {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosed U k Γ Δ) (hk : k = 0) (hΓ : AtomicList Γ) (hΔ : AtomicList Δ)
    (hbot : Formula.bot ∉ Γ)
    (hshare : ∀ p, Formula.atom p ∈ Γ → Formula.atom p ∉ Δ) : False := by
  induction h with
  | bot hb => exact hbot hb
  | ax hp hq => exact hshare _ hp hq
  | impL hm _ _ ih1 ih2 => exact not_atomOrBot_imp _ _ (hΓ _ hm)
  | impR hm _ ih => exact not_atomOrBot_imp _ _ (hΔ _ hm)
  | four hm _ ih => exact not_atomOrBot_box _ (hΔ _ hm)
  | t hm _ ih => exact not_atomOrBot_box _ (hΓ _ hm)
  | mon h1 h2 _ _ _ ih1 ih2 ih3 => exact not_atomOrBot_ob _ _ (hΔ _ h2)
  | d1 h1 _ ih => exact not_atomOrBot_ob _ _ (hΓ _ h1)
  | d2 h1 h2 _ _ _ ih0 ih1 ih2 => exact not_atomOrBot_ob _ _ (hΓ _ h1)
  | cut hrank h1 h2 ih1 ih2 =>
      rename_i Uc Gc Dc ac
      subst hk
      have hrank0 : rank ac = 0 := by omega
      rcases (rank_eq_zero_iff ac).mp hrank0 with rfl | ⟨q, rfl⟩
      · refine ih1 rfl hΓ ?_ hbot ?_
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl rfl
          · exact hΔ z hz
        · intro p hp hmem
          rcases List.mem_cons.mp hmem with h | h
          · cases h
          · exact hshare p hp h
      · by_cases hq : Formula.atom q ∈ Gc
        · refine ih2 rfl ?_ hΔ ?_ ?_
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inr ⟨q, rfl⟩
            · exact hΓ z hz
          · intro hb
            apply hbot
            rcases List.mem_cons.mp hb with h | h
            · cases h
            · exact h
          · intro p hp hqΔ
            rcases List.mem_cons.mp hp with hp' | hp'
            · have hpq : p = q := by injection hp'
              subst hpq
              exact hshare p hq hqΔ
            · exact hshare p hp' hqΔ
        · refine ih1 rfl hΓ ?_ hbot ?_
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inr ⟨q, rfl⟩
            · exact hΔ z hz
          · intro p hp hpq
            rcases List.mem_cons.mp hpq with h | h
            · have hpq' : p = q := by injection h
              exact hq (hpq' ▸ hp)
            · exact hshare p hp h

/-- **The empty-context instance**: no rank-zero derivation of an atom/`⊥`
right context from the empty left context. -/
theorem not_branchClosed_zero_nil {U : List Formula} {Δ : List Formula}
    (h : BranchClosed U 0 [] Δ) (hΔ : AtomicList Δ) : False :=
  not_branchClosed_zero_atom h rfl (by intro z hz; simp at hz) hΔ (by simp)
    (by intro p hp; simp at hp)

/-- **The inert-implication invariant at rank zero.**  If the left context is
built from atoms, `⊥` and the distinguished implication `keyImp`, all of its
members are forbidden, and the right context is atom/`⊥` only, then no
rank-zero derivation exists as soon as `⊥` is absent from the left and no atom
is shared.  The distinguished implication is inert: its `→L` premise has the
empty canonical tail, which the atomic lemma refutes. -/
theorem not_branchClosed_zero_shape {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosed U k Γ Δ) (hk : k = 0)
    (hΓ : ∀ z ∈ Γ, AtomBotImp z) (hΔ : AtomicList Δ)
    (hΓU : ∀ z ∈ Γ, z ∈ U) (hΔU : ∀ z ∈ Δ, z ∈ U)
    (hbot : Formula.bot ∉ Γ)
    (hshare : ∀ p, Formula.atom p ∈ Γ → Formula.atom p ∉ Δ) : False := by
  induction h with
  | bot hb => exact hbot hb
  | ax hp hq => exact hshare _ hp hq
  | impL hm h1 h2 ih1 ih2 =>
      rename_i U' k' G' D' xx yy
      subst hk
      obtain ⟨hx, hy⟩ := atomBotImp_imp_iff.mp (hΓ _ hm)
      subst hx
      subst hy
      have hnil : keepNot U' G' = [] := keepNot_eq_nil_of_subset hΓU
      have hΔ' : AtomicList (Formula.atom 0 :: D') := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr ⟨0, rfl⟩
        · exact hΔ z hz
      exact not_branchClosed_zero_nil (by rwa [hnil] at h1) hΔ'
  | impR hm _ ih => exact not_atomOrBot_imp _ _ (hΔ _ hm)
  | four hm _ ih => exact not_atomOrBot_box _ (hΔ _ hm)
  | t hm _ ih => exact not_atomBotImp_box _ (hΓ _ hm)
  | mon h1 h2 _ _ _ ih1 ih2 ih3 => exact not_atomOrBot_ob _ _ (hΔ _ h2)
  | d1 h1 _ ih => exact not_atomBotImp_ob _ _ (hΓ _ h1)
  | d2 h1 h2 _ _ _ ih0 ih1 ih2 => exact not_atomBotImp_ob _ _ (hΓ _ h1)
  | cut hrank h1 h2 ih1 ih2 =>
      rename_i Uc Gc Dc ac
      subst hk
      have hrank0 : rank ac = 0 := by omega
      rcases (rank_eq_zero_iff ac).mp hrank0 with rfl | ⟨q, rfl⟩
      · refine ih1 rfl hΓ ?_ ?_ ?_ hbot ?_
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact Or.inl rfl
          · exact hΔ z hz
        · intro z hz
          exact List.mem_append_left _ (hΓU z hz)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_append_right _ (self_mem_sub Formula.bot)
          · exact List.mem_append_left _ (hΔU z hz)
        · intro p hp hmem
          rcases List.mem_cons.mp hmem with h | h
          · cases h
          · exact hshare p hp h
      · by_cases hq : Formula.atom q ∈ Gc
        · refine ih2 rfl ?_ hΔ ?_ ?_ ?_ ?_
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inl (Or.inr ⟨q, rfl⟩)
            · exact hΓ z hz
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_append_right _ (self_mem_sub (Formula.atom q))
            · exact List.mem_append_left _ (hΓU z hz)
          · intro z hz
            exact List.mem_append_left _ (hΔU z hz)
          · intro hb
            apply hbot
            rcases List.mem_cons.mp hb with h | h
            · cases h
            · exact h
          · intro p hp hqΔ
            rcases List.mem_cons.mp hp with hp' | hp'
            · have hpq : p = q := by injection hp'
              exact hshare p (hpq ▸ hq) hqΔ
            · exact hshare p hp' hqΔ
        · refine ih1 rfl hΓ ?_ ?_ ?_ hbot ?_
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact Or.inr ⟨q, rfl⟩
            · exact hΔ z hz
          · intro z hz
            exact List.mem_append_left _ (hΓU z hz)
          · intro z hz
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_append_right _ (self_mem_sub (Formula.atom q))
            · exact List.mem_append_left _ (hΔU z hz)
          · intro p hp hpq
            rcases List.mem_cons.mp hpq with h | h
            · have hpq' : p = q := by injection h
              exact hq (hpq' ▸ hp)
            · exact hshare p hp h


/-! ## 3. The alphabet-closure rewriting is refuted -/

/-- The left context of the counterexample. -/
def cexΓ : List Formula := [Formula.atom 0, keyImp]

/-- The right context of the counterexample. -/
def cexΔ : List Formula := [Formula.atom 1, Formula.atom 2]

/-- The branch alphabet of the instance: `sub (atom 2) ++ sub ⊥`. -/
def cexU : List Formula := branchForbidden [] Formula.bot (Formula.atom 2)

theorem cexU_eq : cexU = [Formula.atom 2, Formula.bot] := by decide

theorem cex_keep : keepNot cexU cexΓ = cexΓ := by decide

/-- The counterexample branch closed form **holds** at its own alphabet: the
`→L` root is closed by the two initial sequents. -/
theorem cex_holds : BranchClosed cexU 0 cexΓ cexΔ := by
  refine BranchClosed.impL (U := cexU) (k := 0) (Γ := cexΓ) (Δ := cexΔ)
    (x := Formula.atom 0) (y := Formula.atom 1) (by decide) ?_ ?_
  · rw [cex_keep]
    exact BranchClosed.ax (p := 0) (by decide) (by decide)
  · rw [cex_keep]
    exact BranchClosed.ax (p := 1) (by decide) (by decide)

/-- The branch obligation itself holds at the counterexample instance, by the
closed-form characterization. -/
theorem cex_leftBranch :
    LeftBranch [] 0 [keyImp] [] Formula.bot (Formula.atom 2)
      (Formula.atom 0) (Formula.atom 1) :=
  leftBranch_of_branchClosed cex_holds

/-- The canonical left tail of a context is empty once the alphabet contains
the context's subformula closure.  This is exactly the mechanism that breaks
the proposed alphabet closure. -/
theorem keepNot_alphabet_self_eq_nil (U Γ Δ : List Formula) :
    keepNot (alphabet U Γ Δ) Γ = [] :=
  keepNot_eq_nil_of_subset (fun _ hz => mem_alphabet_self_Γ hz)

/-- **The counterexample is refuted at the widened alphabet.**  After the
alphabet closure the `→L` premise is `[] ⊢ atom 0, atom 1, atom 2`, which the
rank-zero atomic lemma rejects. -/
theorem cex_refuted :
    ¬ BranchClosed (alphabet cexU cexΓ cexΔ) 0 cexΓ cexΔ := by
  intro h
  refine not_branchClosed_zero_shape h rfl ?_ ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl (Or.inr ⟨0, rfl⟩)
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr rfl
    · simp [cexΓ] at hz
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr ⟨1, rfl⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inr ⟨2, rfl⟩
    · simp [cexΔ] at hz
  · intro z hz
    exact mem_alphabet_self_Γ hz
  · intro z hz
    exact mem_alphabet_self_Δ hz
  · intro hb
    rcases List.mem_cons.mp hb with h | hb
    · cases h
    rcases List.mem_cons.mp hb with h | hb
    · cases h
    · simp [cexΓ] at hb
  · intro p hp hq
    rcases List.mem_cons.mp hp with hp0 | hp
    · have hp0' : p = 0 := by injection hp0
      subst hp0'
      rcases List.mem_cons.mp hq with h | hq
      · cases h
      rcases List.mem_cons.mp hq with h | hq
      · cases h
      · simp [cexΔ] at hq
    rcases List.mem_cons.mp hp with hpImp | hp
    · cases hpImp
    · simp [cexΓ] at hp

/-- **The proposed alphabet closure is false**, already for a branch-shaped
instance (`S = []`, `a = ⊥`, `c = atom 2`, `x = atom 0`, `y = atom 1`,
`Γ = [atom 0 → atom 1]`, `Δ = []`). -/
theorem alphabet_closure_false :
    BranchClosed (branchForbidden [] Formula.bot (Formula.atom 2)) 0
        (Formula.atom 0 :: [keyImp]) (Formula.atom 1 :: Formula.atom 2 :: []) ∧
      ¬ BranchClosed (alphabet (branchForbidden [] Formula.bot (Formula.atom 2))
        (Formula.atom 0 :: [keyImp]) (Formula.atom 1 :: Formula.atom 2 :: [])) 0
        (Formula.atom 0 :: [keyImp]) (Formula.atom 1 :: Formula.atom 2 :: []) :=
  ⟨cex_holds, cex_refuted⟩

/-- **No alphabet closure in the forbidden parameter**: the rewriting
`BranchClosed U k Γ Δ → BranchClosed (U ++ sub Γ ++ sub Δ) k Γ Δ` is not a
theorem. -/
theorem not_alphabet_closure :
    ¬ (∀ (U : List Formula) (k : Nat) (Γ Δ : List Formula),
        BranchClosed U k Γ Δ → BranchClosed (alphabet U Γ Δ) k Γ Δ) := by
  intro h
  exact cex_refuted (h cexU 0 cexΓ cexΔ cex_holds)

/-! ## 4. Decidability at rank zero over the atomic fragment -/

/-- **The exact rank-zero criterion over atom/`⊥` contexts.**  At rank zero
the cut formula is an atom or `⊥`, so the recursion coincides with the
initial-sequent test. -/
theorem branchClosed_zero_atom_iff {U : List Formula} {Γ Δ : List Formula}
    (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    BranchClosed U 0 Γ Δ ↔
      (Formula.bot ∈ Γ ∨ ∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ) := by
  constructor
  · intro h
    by_cases hb : Formula.bot ∈ Γ
    · exact Or.inl hb
    · by_cases hs : ∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ
      · exact Or.inr hs
      · exfalso
        exact not_branchClosed_zero_atom h rfl hΓ hΔ hb
          (fun p hp hq => hs ⟨p, hp, hq⟩)
  · rintro (hb | ⟨p, hp, hq⟩)
    · exact BranchClosed.bot hb
    · exact BranchClosed.ax hp hq

/-- The criterion with the atomic quantifier bounded by the context. -/
theorem branchClosed_zero_atom_iff_bounded {U : List Formula} {Γ Δ : List Formula}
    (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    BranchClosed U 0 Γ Δ ↔
      (Formula.bot ∈ Γ ∨ ∃ p, p ∈ atomsOf Γ ∧ Formula.atom p ∈ Δ) := by
  rw [branchClosed_zero_atom_iff hΓ hΔ]
  constructor
  · rintro (hb | ⟨p, hp, hq⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨p, mem_atomsOf.mpr hp, hq⟩
  · rintro (hb | ⟨p, hp, hq⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨p, mem_atomsOf.mp hp, hq⟩

/-- **The left branch obligation at rank zero over the atomic fragment.**
Composing the closed-form characterization with the atomic criterion, the
branch holds exactly when the branch sequent has `⊥` on the left or a shared
atom. -/
theorem leftBranch_zero_atom_iff {S : List Formula} {a c x y : Formula}
    {Γ Δ : List Formula} (hL : AtomicList (x :: Γ)) (hR : AtomicList (y :: c :: Δ)) :
    LeftBranch S 0 Γ Δ a c x y ↔
      (Formula.bot ∈ x :: Γ ∨
        ∃ p, Formula.atom p ∈ x :: Γ ∧ Formula.atom p ∈ y :: c :: Δ) := by
  rw [leftBranch_iff_branchClosed, branchClosed_zero_atom_iff hL hR]

/-- **The right branch obligation at rank zero over the atomic fragment.** -/
theorem rightBranch_zero_atom_iff {S : List Formula} {a c x y : Formula}
    {Γ Δ : List Formula} (hL : AtomicList (x :: c :: Γ)) (hR : AtomicList (y :: Δ)) :
    RightBranch S 0 Γ Δ a c x y ↔
      (Formula.bot ∈ x :: c :: Γ ∨
        ∃ p, Formula.atom p ∈ x :: c :: Γ ∧ Formula.atom p ∈ y :: Δ) := by
  rw [rightBranch_iff_branchClosed, branchClosed_zero_atom_iff hL hR]

/-- **Decidability of the branch recursion at rank zero over atom/`⊥`
contexts.** -/
def branchClosed_zero_atom_decidable (U Γ Δ : List Formula)
    (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) : Decidable (BranchClosed U 0 Γ Δ) := by
  haveI : Decidable (∃ p, p ∈ atomsOf Γ ∧ Formula.atom p ∈ Δ) :=
    decidableExistsMem (atomsOf Γ) (fun p => Formula.atom p ∈ Δ) (fun p => inferInstance)
  exact decidable_of_iff _ (branchClosed_zero_atom_iff_bounded hΓ hΔ).symm

/-- **The branch obligation itself is decidable over the atomic fragment at
rank zero**, by composing the closed-form characterization
`leftBranch_iff_branchClosed` with the decision procedure above. -/
def leftBranch_zero_atom_decidable {S : List Formula} {a c x y : Formula}
    {Γ Δ : List Formula} (hL : AtomicList (x :: Γ)) (hR : AtomicList (y :: c :: Δ)) :
    Decidable (LeftBranch S 0 Γ Δ a c x y) :=
  haveI := branchClosed_zero_atom_decidable (branchForbidden S a c)
    (x :: Γ) (y :: c :: Δ) hL hR
  decidable_of_iff _ (leftBranch_iff_branchClosed).symm

/-- The dual branch obligation is decidable over the atomic fragment at rank
zero. -/
def rightBranch_zero_atom_decidable {S : List Formula} {a c x y : Formula}
    {Γ Δ : List Formula} (hL : AtomicList (x :: c :: Γ)) (hR : AtomicList (y :: Δ)) :
    Decidable (RightBranch S 0 Γ Δ a c x y) :=
  haveI := branchClosed_zero_atom_decidable (branchForbidden S a c)
    (x :: c :: Γ) (y :: Δ) hL hR
  decidable_of_iff _ (rightBranch_iff_branchClosed).symm

end Scripture.Vedic.GbMDLBranchDecide
