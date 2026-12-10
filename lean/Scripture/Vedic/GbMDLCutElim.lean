import Scripture.Vedic.GbMDLSatVariant

/-!
# Layer 3 — GbMDL: the saturated-variant rank step

`Scripture.Vedic.GbMDLSatVariant` builds the Lellmann–Pattinson saturated
calculus `SDer` (membership-parametric conclusions, explicit tails, and
non-cumulative `→L`/`→R`/`T`/`4` premises), proves it derivability-equivalent to
GbMDL (`deriv_iff`) and sound (`SDer.sound`), and closes — at cut rank `k + 1` —
the obligation principal clashes (`smon_mon_clash`, `smon_d1_clash`, the three
`D₂` configurations) and the `4`/`T` clash (`sfour_st_clash`).  Its tail
docstring leaves three build-ordered pieces: the full heterogeneous rank step,
`NoCopy`-preservation, and the iteration/transport endgame.

This module delivers the first piece in full, the rank-zero base for the reified
variant, and the endgame up to — and precisely identifying — the one remaining
syntactic link.

## What is proved

### The membership helpers

* `mem_append_cons` — `A ++ c :: B` and `c :: (A ++ B)` have the same members
  (the list-order permutation every merged conclusion needs).
* `boxes_subset_drop` — saturation drops a non-boxed head from a boxed tail:
  from `T ⊆ (a :: Γ)^□` and `a ∉ T` obtain `T ⊆ Γ^□`.  This is the step that
  lets the boxed tails of `Mon`/`D₁`/`D₂`/`4` pass to the merged context.
* `subset_append_fst` — the right-context widening `Δ₂ ⊆ Δ₁ ++ Δ₂`.

### The commutation lemmas

Each lemma eliminates a cut on `a` between two saturated premises of cut rank at
most `k` into the merged conclusion at cut rank at most `k`, when the cut is not
principal in the re-fired rule.  The left-premise family re-fires the left rule
at the merged conclusion (cutting its explicit premiss against the right premise
when it carries the cut formula):

`permuteL_sImpL`, `permuteL_sT`, `permuteL_sMon`, `permuteL_sD1`,
`permuteL_sD2`, `permuteL_sImpR`, `permuteL_sFour`, `permuteL_sCut`.

The right-premise family re-fires the right rule, dropping the cut formula from
its tail by saturation (`mem_of_sub_cons_of_not_mem`, `boxes_subset_drop`):

`permuteR_sImpL`, `permuteR_sT`, `permuteR_sMon`, `permuteR_sD1`,
`permuteR_sD2`, `permuteR_sFour`, `permuteR_sImpR`, `permuteR_sCut`.

The principal reductions and the merged targets:

* `impImp_reduce` — the `→`/`→` principal clash.  The cut formula is `x → y`;
  the reduction cuts `x` (between the left premise and the right rule's first
  premiss) and then `y` (between the resulting derivation and the right rule's
  second premiss).  Both subformula cuts are *retained*: `rank x ≤ k` and
  `rank y ≤ k` whenever `rank (x → y) = k + 1`, and the merged contexts absorb
  the duplicated `T` and `Δ₂` by saturation (`S ⊆ Δ₁`, `T ⊆ Γ₂`).

* `axMerge`, `botMerge` — the merged-context initial and `⊥`-left targets.

### The rank step

* `InnerIH` — the inner (size) induction hypothesis at level `k`: every pair of
  saturated premises of total size at most `n`, cut on a formula of rank
  `k + 1`, merges at cut rank at most `k`.

* `CutElim` — the module's one-step statement: a cut on a formula of rank
  `k + 1` between saturated premises of cut rank at most `k` eliminates into the
  merged conclusion at cut rank at most `k`.  (Note this is the module's own
  `CutElim`; `GbMDLCutRank.CutElim` is the cumulative analogue.)

* `cutElim_size` — the full rule-pair case matrix, by induction on
  `ssize L + ssize R`:

  - `ax`/`botL` on either side: the merged target is initial (the cut formula
    has rank `k + 1`, hence is not an atom and not `⊥`, so the witness atom
    survives into the merged context);
  - `→`/`→`: `impImp_reduce`, with two retained subformula cuts;
  - `4`/`T`: `sfour_st_clash`, with one retained cut on the subformula `b`;
    `4`/`4` does **not** arise as a principal pair in the non-cumulative
    calculus (rule `4` introduces its principal on the right only, and the cut
    eliminates a *left* occurrence in the right premise), and `4` against
    `Mon`/`D₁`/`D₂` is impossible by constructor (a box is not an `ob`);
  - the obligation clashes: `Mon`/`Mon`, `Mon`/`D₁`, and the three `D₂`
    configurations use `smon_mon_clash`, `smon_d1_clash`,
    `smon_d2_clash_of_mem`, `smon_d2_clash_of_second_eq`,
    `smon_d2_clash_of_eq` — all exported by `GbMDLSatVariant` — at the merged
    boxed context `boxes Γ₁ ++ boxes Γ₂`;
  - every non-principal pair: the corresponding `permuteL_*`/`permuteR_*`
    lemma, with the inner cut handed to the size induction when it is on `a`
    and retained (rank at most `k`) when it is on a subformula;
  - a cut past a nested cut in either premise: `permuteL_sCut` /
    `permuteR_sCut`, cutting both nested premises against the other premise and
    retaining the inner cut on `b`, whose rank is at most `k`.

* `cutElim_all : ∀ k, CutElim k` — the rank step with no hypothesis beyond
  saturation.  No reified premise, no conditional, no additional axiom.

### The rank-zero base and the endgame

* `sder_crk_zero` — a derivation all of whose cut formulas have rank zero
  yields a cut-free `GDeriv`; the `SDer` analogue of
  `GbMDLCutRank.tder_crk_zero`, with the cut node discharged by
  `gderiv_rank_zero_cut`.

* `Sat` — derivational saturation: every cut node has `NoCopy` premises for its
  cut formula.  `SatStep k` states the missing preservation: every saturated
  derivation of cut rank at most `k + 1` has a *saturated* reduct of cut rank at
  most `k`.

* `SDer.liftTrue`, `sder_liftTrue_scrk`, `sder_liftTrue_sat` — a cut-free
  variant derivation is a saturated derivation of the calculus with cut, and
  the lift preserves the two invariants (`scrk = 0`, `Sat`).

* `gderiv_of_satStep` — the syntactic endgame from `∀ k, SatStep k`: iterate the
  preservation down to rank zero and apply `sder_crk_zero`.

* `gderiv_of_sder_false`, `sder_false_iff` — the `c = false` transport through
  `deriv_iff`: a cut-free saturated derivation is a cut-free `GbMDL` derivation.

* `satStep_semantic` — `SatStep k` itself, obtained *semantically*: the reduct is
  the cut-free variant derivation of the same sequent (via
  `GbMDL.cut_admissible`, i.e. completeness), lifted to `SDer true`.  This uses
  no unproved hypothesis, but it is **not** the syntactic preservation.

* `gderiv_of_saturated` — the discharged corollary: every saturated derivation
  is cut-free derivable, through `satStep_semantic` and `gderiv_of_satStep`.
  (It does not consume `cutElim_all`; the rank step is what `SatStep` would
  preserve, and the semantic instance supplies the preservation directly.)

* `gderiv_of_sder`, `gderiv_of_deriv` — the semantic endform: every saturated
  (resp. every `Der true`) derivation has a cut-free `GbMDL` derivation.  This
  is the route `GbMDL.cut_admissible` already takes.

* `gderiv_cut_elimination_of_cutElim_of_satStep` — the module's chain stated in
  the shape of `GbMDLCutRank.gderiv_of_cutElim`: from `∀ k, CutElim k` (proved)
  and `∀ k, SatStep k`, every saturated `SDer` derivation is cut-free derivable.

## What remains, and why

One link is not syntactic: **`SatStep`, the preservation of saturation by the
rank step.**  `cutElim_all` proves the elimination of a single top cut, but it
does not re-establish `Sat` for the reduct, so it cannot be iterated
syntactically.  The precise reason is the *retained subformula cuts*: the
principal clashes keep cuts on the immediate subformulas of the eliminated
formula (`θ`, `χ`, `b`, `x`, `y`), whose premises are arbitrary subderivations
of the input.  `NoCopy (ob θ χ) L` constrains only `ob θ χ`; it says nothing
about `θ`, so `NoCopy θ L1` may fail for the left premise
`L1 : φ :: boxes Γ₁ ⇒ [θ]` of `smon_mon_clash`, whose own rule instances
(e.g. the explicit tail of rule `T`) may contain `θ`.  The same applies to the `SDer.merge` cuts in
`smon_d1_clash`, the three `D₂` clashes and `sfour_st_clash`, and to the two
merges inside `impImp_reduce` (whose premises `P`, `Q1`, `Q2` are arbitrary
subderivations).  The reducts therefore need not re-enter `Sat`.

A faithful syntactic closure needs an invariant that constrains the retained
subformulas themselves — for instance a saturated cut rule with an explicit
side condition that survives the commutations, or a derivational saturation
condition strong enough to cover the subformulas of every cut formula.  Neither
is available from `NoCopy` alone, and this module does not assume one: the
missing link is stated exactly as `SatStep`, the semantic substitute is labelled
`satStep_semantic`, and the endform is reached semantically (`gderiv_of_sder`,
`gderiv_of_saturated`).  Build order for a full syntactic closure:

1. replace `Sat` by an invariant that is *closed under the commutations* and
   implies `NoCopy` for the retained cuts (`SatStep` then becomes provable);
2. iterate it with `gderiv_of_satStep`;
3. transport with `gderiv_of_sder_false` / `sder_false_iff` (already proved).

No `sorry`/`admit`/`axiom` is used; the axiom profile of every declaration is a
subset of `[propext, Classical.choice, Quot.sound]`.

Layer: **L3**.
-/
set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLCutElim

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant

/-! ## 1. Membership helpers -/

/-- `A ++ c :: B` and `c :: (A ++ B)` have the same members. -/
theorem mem_append_cons {A B : List Formula} {c x : Formula} :
    x ∈ A ++ c :: B ↔ x ∈ c :: (A ++ B) := by
  simp [List.mem_cons, List.mem_append, or_left_comm]

/-- Boxed tails drop a non-boxed head: from `T ⊆ (a :: Γ)^□` and `a ∉ T` obtain
`T ⊆ Γ^□`.  This is the saturation step that lets a boxed tail pass to the
merged context. -/
theorem boxes_subset_drop {a : Formula} {T Γ : List Formula}
    (hT : ∀ z ∈ T, z ∈ boxes (a :: Γ)) (hne : a ∉ T) :
    ∀ z ∈ T, z ∈ boxes Γ := by
  intro z hz
  have hz' := hT z hz
  rw [mem_boxes] at hz'
  obtain ⟨h1, h2⟩ := hz'
  rcases List.mem_cons.mp h1 with rfl | h1
  · exact absurd hz hne
  · exact mem_boxes.mpr ⟨h1, h2⟩

/-! ## 2. The size induction hypothesis -/

/-- The inner (size) induction hypothesis of the rank step at level `k`:
every pair of saturated premises of total size at most `n`, cut on a formula of
rank `k + 1`, merges into the distributed conclusion at cut rank at most `k`. -/
def InnerIH (n k : Nat) : Prop :=
  ∀ {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    (L : SDer true Γ₁ (a :: Δ₁)) (R : SDer true (a :: Γ₂) Δ₂),
    ssize L + ssize R ≤ n → rank a = k + 1 → scrk L ≤ k → scrk R ≤ k →
    NoCopy a L → NoCopy a R →
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k

/-! ## 3. Permuting the cut past the left premise

Each lemma below covers the commutation where the cut formula is *not* the
right principal of the left premise; the derivation of the left premise is
re-fired at the target conclusion, cutting its explicit premise or premises
against the right premise when they carry the cut formula. -/

/-- `→L` on the left: cut both premises against the right premise and re-fire
`→L` at the merged conclusion with tail `T ++ Γ₂`. -/
theorem permuteL_sImpL {k n : Nat} (K : InnerIH n k)
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ₁) (hsub : ∀ z ∈ T, z ∈ Γ₁)
    (P1 : SDer true T (x :: a :: Δ₁)) (P2 : SDer true (y :: T) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂)
    (hmeas : ssize P1 + ssize P2 + 1 + ssize R ≤ n + 1)
    (hk : rank a = k + 1) (hP1 : scrk P1 ≤ k) (hP2 : scrk P2 ≤ k) (hR : scrk R ≤ k)
    (hnP1 : NoCopy a P1) (hnP2 : NoCopy a P2) (hnR : NoCopy a R) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have h1 : ssize (SDer.congr P1 (fun _ => Iff.rfl) (fun z => mem_cons_swap x a Δ₁ z))
      + ssize R ≤ n := by
    rw [ssize_congr]; omega
  have h2 : ssize P2 + ssize R ≤ n := by omega
  obtain ⟨U1, hU1⟩ := K (SDer.congr P1 (fun _ => Iff.rfl) (fun z => mem_cons_swap x a Δ₁ z))
    R h1 hk (by simpa only [scrk_congr] using hP1) hR
    (NoCopy_congr P1 hnP1 (fun _ => Iff.rfl) (fun z => mem_cons_swap x a Δ₁ z)) hnR
  obtain ⟨U2, hU2⟩ := K P2 R h2 hk hP2 hR hnP2 hnR
  refine ⟨SDer.sImpL (List.mem_append_left _ hm) ?_ U1 U2, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ (hsub z hz)
    · exact List.mem_append_right _ hz
  · rw [scrk_sImpL]; omega

/-- `T` on the left: cut the premise against the right premise and re-fire `T`
at the merged conclusion with tail `T ++ Γ₂`. -/
theorem permuteL_sT {k n : Nat} (K : InnerIH n k)
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ₁) (hsub : ∀ z ∈ T, z ∈ Γ₁)
    (B : SDer true (b :: T) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂)
    (hmeas : ssize B + 1 + ssize R ≤ n + 1)
    (hk : rank a = k + 1) (hB : scrk B ≤ k) (hR : scrk R ≤ k)
    (hnB : NoCopy a B) (hnR : NoCopy a R) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have h1 : ssize B + ssize R ≤ n := by omega
  obtain ⟨U, hU⟩ := K B R h1 hk hB hR hnB hnR
  refine ⟨SDer.sT (List.mem_append_left _ hm) ?_ U, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ (hsub z hz)
    · exact List.mem_append_right _ hz
  · rw [scrk_sT]; exact hU

/-- `Mon` on the left with a non-principal cut formula: re-fire `Mon` at the
merged conclusion over the same boxed tail. -/
theorem permuteL_sMon {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (h2 : Formula.ob θ χ ∈ Δ₁)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ₁)
    (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ₂) Δ₂)
    (hP1 : scrk P1 ≤ k) (hP2 : scrk P2 ≤ k) (hP3 : scrk P3 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k :=
  ⟨SDer.sMon (List.mem_append_left _ h1) (List.mem_append_left _ h2)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_left _ (hsub z hz))
    P1 P2 P3,
   by rw [scrk_sMon]; omega⟩

/-- `D₁` on the left with a non-principal cut formula: re-fire `D₁`. -/
theorem permuteL_sD1 {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (hsub : ∀ z ∈ T, z ∈ boxes Γ₁)
    (P : SDer true (φ :: T) [])
    (R : SDer true (a :: Γ₂) Δ₂) (hP : scrk P ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k :=
  ⟨SDer.sD1 (List.mem_append_left _ h1)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_left _ (hsub z hz)) P,
   by rw [scrk_sD1]; exact hP⟩

/-- `D₂` on the left with a non-principal cut formula: re-fire `D₂`. -/
theorem permuteL_sD2 {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (h2 : Formula.ob θ χ ∈ Γ₁)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ₁)
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ₂) Δ₂)
    (hP1 : scrk P1 ≤ k) (hP2 : scrk P2 ≤ k) (hP3 : scrk P3 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k :=
  ⟨SDer.sD2 (List.mem_append_left _ h1) (List.mem_append_left _ h2)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_left _ (hsub z hz))
    P1 P2 P3,
   by rw [scrk_sD2]; omega⟩

/-- `→R` on the left with a non-principal cut formula: re-fire `→R` at the
merged conclusion over the same tail; the premise is weakened to the merged
left context. -/
theorem permuteL_sImpR {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ S : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ₁) (hsub : ∀ z ∈ S, z ∈ a :: Δ₁) (hne : a ∉ S)
    (P : SDer true (x :: Γ₁) (y :: S))
    (R : SDer true (a :: Γ₂) Δ₂) (hP : scrk P ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hS : ∀ z ∈ S, z ∈ Δ₁ := mem_of_sub_cons_of_not_mem hsub hne
  refine ⟨SDer.sImpR (List.mem_append_left _ hm)
    (fun z hz => List.mem_append_left _ (hS z hz)) ?_, ?_⟩
  · exact SDer.mono P (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)) (fun _ hx => hx)
  · rw [scrk_sImpR, scrk_mono]; exact hP

/-- `4` on the left with a non-principal cut formula: re-fire `4` at the merged
conclusion over the same boxed tail. -/
theorem permuteL_sFour {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Δ₁) (hsub : ∀ z ∈ T, z ∈ boxes Γ₁)
    (A : SDer true T [b])
    (R : SDer true (a :: Γ₂) Δ₂) (hA : scrk A ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k :=
  ⟨SDer.sFour (List.mem_append_left _ hm)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_left _ (hsub z hz)) A,
   by rw [scrk_sFour]; exact hA⟩

/-- The cut past a *nested* cut in the left premise: cut both nested premises
against the right premise and retain the inner cut, whose formula has rank at
most `k`. -/
theorem permuteL_sCut {k n : Nat} (K : InnerIH n k)
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₂) Δ₂)
    (hmeas : ssize u + ssize v + 1 + ssize R ≤ n + 1)
    (hb : rank b ≤ k)
    (hk : rank a = k + 1) (hu : scrk u ≤ k) (hv : scrk v ≤ k) (hR : scrk R ≤ k)
    (hnu : NoCopy a u) (hnv : NoCopy a v) (hnR : NoCopy a R) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have h1 : ssize (SDer.congr u (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ₁ z))
      + ssize R ≤ n := by
    rw [ssize_congr]; omega
  have h2 : ssize v + ssize R ≤ n := by omega
  obtain ⟨U, hU⟩ := K (SDer.congr u (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ₁ z))
    R h1 hk (by simpa only [scrk_congr] using hu) hR
    (NoCopy_congr u hnu (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ₁ z)) hnR
  obtain ⟨V, hV⟩ := K v R h2 hk hv hR hnv hnR
  exact ⟨SDer.sCut rfl U V, by rw [scrk_sCut]; omega⟩

/-! ## 4. Permuting the cut past the right premise

Each lemma below covers the commutation where the right premise's last rule
does *not* introduce the cut formula on the left; the rule is re-fired at the
merged conclusion, and the cut formula is dropped from its tail by saturation. -/

/-- `→L` on the right with a non-principal cut formula: re-fire `→L` at the
merged conclusion over the same tail. -/
theorem permuteR_sImpL {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ₂) (hsub : ∀ z ∈ T, z ∈ a :: Γ₂) (hne : a ∉ T)
    (Q1 : SDer true T (x :: Δ₂)) (Q2 : SDer true (y :: T) Δ₂)
    (hQ1 : scrk Q1 ≤ k) (hQ2 : scrk Q2 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hT : ∀ z ∈ T, z ∈ Γ₂ := mem_of_sub_cons_of_not_mem hsub hne
  refine ⟨SDer.sImpL (List.mem_append_right _ hm)
    (fun z hz => List.mem_append_right _ (hT z hz)) ?_ ?_, ?_⟩
  · exact SDer.mono Q1 (fun _ hx => hx) (fun z hz =>
      match List.mem_cons.mp hz with
      | Or.inl h => h ▸ List.mem_cons_self
      | Or.inr h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
  · exact SDer.mono Q2 (fun _ hx => hx) (fun z hz => List.mem_append_right _ hz)
  · rw [scrk_sImpL, scrk_mono, scrk_mono]; omega

/-- `T` on the right with a non-principal cut formula: re-fire `T` at the
merged conclusion over the same tail. -/
theorem permuteR_sT {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ₂) (hsub : ∀ z ∈ T, z ∈ a :: Γ₂) (hne : a ∉ T)
    (B : SDer true (b :: T) Δ₂)
    (hB : scrk B ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hT : ∀ z ∈ T, z ∈ Γ₂ := mem_of_sub_cons_of_not_mem hsub hne
  refine ⟨SDer.sT (List.mem_append_right _ hm)
    (fun z hz => List.mem_append_right _ (hT z hz)) ?_, ?_⟩
  · exact SDer.mono B (fun _ hx => hx) (fun z hz => List.mem_append_right _ hz)
  · rw [scrk_sT, scrk_mono]; exact hB

/-- `Mon` on the right with a non-principal cut formula: re-fire `Mon` over the
dropped boxed tail. -/
theorem permuteR_sMon {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₂) (h2 : Formula.ob θ χ ∈ Δ₂)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ₂)) (hne : a ∉ T)
    (R1 : SDer true (φ :: T) [θ]) (R2 : SDer true (ψ :: T) [χ])
    (R3 : SDer true (χ :: T) [ψ])
    (hR1 : scrk R1 ≤ k) (hR2 : scrk R2 ≤ k) (hR3 : scrk R3 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hT : ∀ z ∈ T, z ∈ boxes Γ₂ := boxes_subset_drop hsub hne
  refine ⟨SDer.sMon (List.mem_append_right _ h1) (List.mem_append_right _ h2)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_right _ (hT z hz))
    R1 R2 R3, ?_⟩
  rw [scrk_sMon]; omega

/-- `D₁` on the right with a non-principal cut formula: re-fire `D₁`. -/
theorem permuteR_sD1 {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₂)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ₂)) (hne : a ∉ T)
    (P : SDer true (φ :: T) [])
    (hP : scrk P ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hT : ∀ z ∈ T, z ∈ boxes Γ₂ := boxes_subset_drop hsub hne
  refine ⟨SDer.sD1 (List.mem_append_right _ h1)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_right _ (hT z hz)) P, ?_⟩
  rw [scrk_sD1]; exact hP

/-- `D₂` on the right with a non-principal cut formula: re-fire `D₂`. -/
theorem permuteR_sD2 {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₂) (h2 : Formula.ob θ χ ∈ Γ₂)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ₂)) (hne : a ∉ T)
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (hP1 : scrk P1 ≤ k) (hP2 : scrk P2 ≤ k) (hP3 : scrk P3 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hT : ∀ z ∈ T, z ∈ boxes Γ₂ := boxes_subset_drop hsub hne
  refine ⟨SDer.sD2 (List.mem_append_right _ h1) (List.mem_append_right _ h2)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_right _ (hT z hz))
    P1 P2 P3, ?_⟩
  rw [scrk_sD2]; omega

/-- `4` on the right with a non-principal cut formula: re-fire `4` over the
dropped boxed tail. -/
theorem permuteR_sFour {k : Nat}
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Δ₂)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ₂)) (hne : a ∉ T)
    (A : SDer true T [b]) (hA : scrk A ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hT : ∀ z ∈ T, z ∈ boxes Γ₂ := boxes_subset_drop hsub hne
  refine ⟨SDer.sFour (List.mem_append_right _ hm)
    (fun z hz => by rw [boxes_append]; exact List.mem_append_right _ (hT z hz)) A, ?_⟩
  rw [scrk_sFour]; exact hA

/-- `→R` on the right with a non-principal cut formula: cut the right premise
against the left premise (the cut formula at the head of the premise's left
context) and re-fire `→R` at the merged conclusion with tail `Δ₁ ++ S`. -/
theorem permuteR_sImpR {k n : Nat} (K : InnerIH n k)
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ S : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ₂) (hsub : ∀ z ∈ S, z ∈ Δ₂)
    (Q : SDer true (x :: a :: Γ₂) (y :: S))
    (L : SDer true Γ₁ (a :: Δ₁))
    (hmeas : ssize L + (ssize Q + 1) ≤ n + 1)
    (hk : rank a = k + 1) (hL : scrk L ≤ k) (hQ : scrk Q ≤ k)
    (hnL : NoCopy a L) (hnQ : NoCopy a Q) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have h1 : ssize L
      + ssize (SDer.congr Q (fun z => mem_cons_swap x a Γ₂ z) (fun _ => Iff.rfl)) ≤ n := by
    rw [ssize_congr]; omega
  obtain ⟨U, hU⟩ := K L (SDer.congr Q (fun z => mem_cons_swap x a Γ₂ z) (fun _ => Iff.rfl))
    h1 hk hL (by simpa only [scrk_congr] using hQ) hnL
    (NoCopy_congr Q hnQ (fun z => mem_cons_swap x a Γ₂ z) (fun _ => Iff.rfl))
  refine ⟨SDer.sImpR (Γ := Γ₁ ++ Γ₂) (Δ := Δ₁ ++ Δ₂) (Δ₁ := Δ₁ ++ S)
    (List.mem_append_right _ hm) ?_ ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ hz
    · exact List.mem_append_right _ (hsub z hz)
  · exact SDer.congr U (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := x))
      (fun z => mem_append_cons (A := Δ₁) (B := S) (c := y))
  · rw [scrk_sImpR, scrk_congr]; exact hU

/-- The cut past a *nested* cut in the right premise: cut both nested premises
against the left premise and retain the inner cut, whose formula has rank at
most `k`. -/
theorem permuteR_sCut {k n : Nat} (K : InnerIH n k)
    {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁))
    (hmeas : ssize L + (ssize u + ssize v + 1) ≤ n + 1)
    (hb : rank b ≤ k)
    (hk : rank a = k + 1) (hL : scrk L ≤ k) (hu : scrk u ≤ k) (hv : scrk v ≤ k)
    (hnL : NoCopy a L) (hnu : NoCopy a u) (hnv : NoCopy a v) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have h1 : ssize L + ssize u ≤ n := by omega
  have h2 : ssize L + ssize (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)) ≤ n := by
    rw [ssize_congr]; omega
  obtain ⟨U, hU⟩ := K L u h1 hk hL hu hnL hnu
  obtain ⟨V, hV⟩ := K L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl))
    h2 hk hL (by simpa only [scrk_congr] using hv) hnL
    (NoCopy_congr v hnv (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl))
  refine ⟨SDer.sCut rfl
    (SDer.congr U (fun _ => Iff.rfl) (fun z => mem_append_cons (A := Δ₁) (B := Δ₂) (c := b)))
    (SDer.congr V (fun z => mem_append_cons (A := Γ₁) (B := Γ₂) (c := b)) (fun _ => Iff.rfl)),
    ?_⟩
  rw [scrk_sCut, scrk_congr, scrk_congr]; omega

/-! ## 5. The `→`/`→` principal clash

The cut formula is `x → y`; both subformula cuts are *retained*: `rank x` and
`rank y` are at most `k` whenever `rank (x → y) = k + 1`.  The left premise
supplies `x Γ₁ ⇒ y S`, the right premise supplies `T ⇒ x Δ₂` and `y T ⇒ Δ₂`;
cutting `x` then `y` (with the two occurrences of `y` at the head) yields the
distributed conclusion, and the contexts are absorbed by saturation
(`S ⊆ Δ₁`, `T ⊆ Γ₂`). -/
theorem impImp_reduce {k : Nat}
    {x y : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ S T : List Formula}
    (P : SDer true (x :: Γ₁) (y :: S))
    (Q1 : SDer true T (x :: Δ₂)) (Q2 : SDer true (y :: T) Δ₂)
    (hS : ∀ z ∈ S, z ∈ Formula.imp x y :: Δ₁) (hnS : Formula.imp x y ∉ S)
    (hT : ∀ z ∈ T, z ∈ Formula.imp x y :: Γ₂) (hnT : Formula.imp x y ∉ T)
    (hk : rank (Formula.imp x y) = k + 1)
    (hP : scrk P ≤ k) (hQ1 : scrk Q1 ≤ k) (hQ2 : scrk Q2 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  have hx : rank x ≤ k := by rw [rank_imp] at hk; omega
  have hy : rank y ≤ k := by rw [rank_imp] at hk; omega
  have hS' : ∀ z ∈ S, z ∈ Δ₁ := mem_of_sub_cons_of_not_mem hS hnS
  have hT' : ∀ z ∈ T, z ∈ Γ₂ := mem_of_sub_cons_of_not_mem hT hnT
  refine ⟨SDer.mono
    (SDer.merge (SDer.congr (SDer.merge Q1 P) (fun _ => Iff.rfl)
        (fun z => mem_append_cons (A := Δ₂) (B := S) (c := y))) Q2) ?_ ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_right _ (hT' z hz)
      · exact List.mem_append_left _ hz
    · exact List.mem_append_right _ (hT' z hz)
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_append_right _ hz
      · exact List.mem_append_left _ (hS' z hz)
    · exact List.mem_append_right _ hz
  · simp only [scrk_mono, scrk_merge, scrk_congr]
    omega


/-! ## 6. The rank step -/

/-- Atomic target in the merged context. -/
def axMerge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {p : Nat}
    (hp : Formula.atom p ∈ Γ₂) (hq : Formula.atom p ∈ Δ₂) :
    SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) :=
  SDer.ax (List.mem_append_right _ hp) (List.mem_append_right _ hq)

/-- `⊥`-left target in the merged context. -/
def botMerge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} (hb : Formula.bot ∈ Γ₂) :
    SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) :=
  SDer.botL (List.mem_append_right _ hb)

/-- **The one-step rank elimination (saturated variant).**  A cut on a formula
of rank `k + 1` between saturated premises of cut rank at most `k` eliminates
into the merged conclusion at cut rank at most `k`. -/
def CutElim (k : Nat) : Prop :=
  ∀ {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    (L : SDer true Γ₁ (a :: Δ₁)) (R : SDer true (a :: Γ₂) Δ₂),
    rank a = k + 1 → scrk L ≤ k → scrk R ≤ k →
    NoCopy a L → NoCopy a R →
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k

/-- The right-context widening `Δ₂ ⊆ Δ₁ ++ Δ₂`, as a subset hypothesis. -/
theorem subset_append_fst {Δ₁ Δ₂ : List Formula} : ∀ z ∈ Δ₂, z ∈ Δ₁ ++ Δ₂ :=
  fun _ hz => List.mem_append_right _ hz

/-- Bounds extracted from a cut node: the two premises and the cut formula all
rank at most `k`. -/
theorem sCut_bounds {Γ Δ : List Formula} {b : Formula} {k : Nat}
    (hc : (true : Bool) = true) {u : SDer true Γ (b :: Δ)} {v : SDer true (b :: Γ) Δ}
    (h : scrk (SDer.sCut hc u v) ≤ k) :
    scrk u ≤ k ∧ scrk v ≤ k ∧ rank b ≤ k := by
  rw [scrk_sCut] at h
  omega

/-- **The saturated-variant rank step.**  By induction on the total size of the
two premises: a cut on a formula of rank `k + 1` between saturated derivations of
cut rank at most `k` eliminates into the merged conclusion at cut rank at most
`k`. -/
theorem cutElim_size (k : Nat) :
    ∀ n {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
      (L : SDer true Γ₁ (a :: Δ₁)) (R : SDer true (a :: Γ₂) Δ₂),
      ssize L + ssize R ≤ n → rank a = k + 1 → scrk L ≤ k → scrk R ≤ k →
      NoCopy a L → NoCopy a R →
      ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t ≤ k := by
  intro n
  induction n with
  | zero =>
      intro a Γ₁ Δ₁ Γ₂ Δ₂ L R hmeas _ _ _ _ _
      exact absurd hmeas (by have h1 := ssize_pos L; have h2 := ssize_pos R; omega)
  | succ n ih =>
      have K : InnerIH n k := ih
      intro a Γ₁ Δ₁ Γ₂ Δ₂ L R hmeas hk hL hR hnL hnR
      cases L with
      | ax hp hq =>
          rcases List.mem_cons.mp hq with h | h
          · exfalso
            rw [← h] at hk
            rw [rank_atom] at hk
            omega
          · exact ⟨SDer.ax (List.mem_append_left _ hp) (List.mem_append_left _ h),
              by rw [scrk_ax]; omega⟩
      | botL hb =>
          exact ⟨SDer.botL (List.mem_append_left _ hb), by rw [scrk_botL]; omega⟩
      | sImpL hm hsub P1 P2 =>
          simp only [scrk_sImpL] at hL
          obtain ⟨hP1, hP2⟩ : scrk P1 ≤ k ∧ scrk P2 ≤ k := by omega
          simp only [NoCopy] at hnL
          obtain ⟨-, hnP1, hnP2⟩ := hnL
          simp only [ssize_sImpL] at hmeas
          exact permuteL_sImpL K hm hsub P1 P2 R hmeas hk hP1 hP2 hR hnP1 hnP2 hnR
      | sImpR hm hsub P =>
          have hnL0 : NoCopy a (SDer.sImpR hm hsub P) := hnL
          simp only [scrk_sImpR] at hL
          simp only [ssize_sImpR] at hmeas
          simp only [NoCopy] at hnL
          obtain ⟨hneS, hnP⟩ := hnL
          rcases List.mem_cons.mp hm with hhead | hside
          · subst a
            cases R with
            | ax hp hq =>
                rcases List.mem_cons.mp hp with h | h
                · exfalso
                  rw [← h] at hk
                  rw [rank_atom] at hk
                  omega
                · exact ⟨axMerge h hq, by simp only [axMerge, scrk_ax]; omega⟩
            | botL hb =>
                rcases List.mem_cons.mp hb with h | h
                · exfalso
                  rw [← h] at hk
                  rw [rank_bot] at hk
                  omega
                · exact ⟨botMerge h, by simp only [botMerge, scrk_botL]; omega⟩
            | sImpL hmR hsubR Q1 Q2 =>
                simp only [scrk_sImpL] at hR
                obtain ⟨hQ1, hQ2⟩ : scrk Q1 ≤ k ∧ scrk Q2 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneT, hnQ1, hnQ2⟩ := hnR
                simp only [ssize_sImpL] at hmeas
                rcases List.mem_cons.mp hmR with hheadR | hsideR
                · cases hheadR
                  exact impImp_reduce P Q1 Q2 hsub hneS hsubR hneT hk hL hQ1 hQ2
                · exact permuteR_sImpL hsideR hsubR hneT Q1 Q2 hQ1 hQ2
            | sImpR hmR hsubR Q =>
                simp only [scrk_sImpR] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneT, hnQ⟩ := hnR
                simp only [ssize_sImpR] at hmeas
                exact permuteR_sImpR K hmR hsubR Q (SDer.sImpR hm hsub P) hmeas hk hL hR hnL0 hnQ
            | sFour hmR hsubR A =>
                simp only [scrk_sFour] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneT, hnA⟩ := hnR
                simp only [ssize_sFour] at hmeas
                exact permuteR_sFour hmR hsubR hneT A hR
            | sT hmR hsubR B =>
                simp only [scrk_sT] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneT, hnB⟩ := hnR
                simp only [ssize_sT] at hmeas
                rcases List.mem_cons.mp hmR with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sT hsideR hsubR hneT B hR
            | sMon hR1 hR2 hsubR R1 R2 R3 =>
                simp only [scrk_sMon] at hR
                obtain ⟨hR1k, hR2k, hR3k⟩ : scrk R1 ≤ k ∧ scrk R2 ≤ k ∧ scrk R3 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneT, hnR1, hnR2, hnR3⟩ := hnR
                simp only [ssize_sMon] at hmeas
                rcases List.mem_cons.mp hR1 with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sMon hsideR hR2 hsubR hneT R1 R2 R3 hR1k hR2k hR3k
            | sD1 hR1 hsubR B =>
                simp only [scrk_sD1] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneT, hnB⟩ := hnR
                simp only [ssize_sD1] at hmeas
                rcases List.mem_cons.mp hR1 with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sD1 hsideR hsubR hneT B hR
            | sD2 hR1 hR2 hsubR R1 R2 R3 =>
                simp only [scrk_sD2] at hR
                obtain ⟨hR1k, hR2k, hR3k⟩ : scrk R1 ≤ k ∧ scrk R2 ≤ k ∧ scrk R3 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneT, hnR1, hnR2, hnR3⟩ := hnR
                simp only [ssize_sD2] at hmeas
                rcases List.mem_cons.mp hR1 with hhead1 | hside1
                · rcases List.mem_cons.mp hR2 with hhead2 | hside2
                  · cases hhead1
                  · cases hhead1
                · rcases List.mem_cons.mp hR2 with hhead2 | hside2
                  · cases hhead2
                  · exact permuteR_sD2 hside1 hside2 hsubR hneT R1 R2 R3 hR1k hR2k hR3k
            | sCut hc u v =>
                obtain ⟨huk, hvk, hbk⟩ := sCut_bounds hc hR
                simp only [NoCopy] at hnR
                obtain ⟨hnu, hnv⟩ := hnR
                simp only [ssize_sCut] at hmeas
                exact permuteR_sCut K u v (SDer.sImpR hm hsub P) hmeas hbk hk hL huk hvk hnL0 hnu hnv
          · exact permuteL_sImpR hside hsub hneS P R hL
      | sFour hm hsub A =>
          have hnL0 : NoCopy a (SDer.sFour hm hsub A) := hnL
          simp only [scrk_sFour] at hL
          simp only [ssize_sFour] at hmeas
          simp only [NoCopy] at hnL
          obtain ⟨hneS, hnA⟩ := hnL
          rcases List.mem_cons.mp hm with hhead | hside
          · subst a
            cases R with
            | ax hp hq =>
                rcases List.mem_cons.mp hp with h | h
                · exfalso
                  rw [← h] at hk
                  rw [rank_atom] at hk
                  omega
                · exact ⟨axMerge h hq, by simp only [axMerge, scrk_ax]; omega⟩
            | botL hb =>
                rcases List.mem_cons.mp hb with h | h
                · exfalso
                  rw [← h] at hk
                  rw [rank_bot] at hk
                  omega
                · exact ⟨botMerge h, by simp only [botMerge, scrk_botL]; omega⟩
            | sImpL hmR hsubR Q1 Q2 =>
                simp only [scrk_sImpL] at hR
                obtain ⟨hQ1, hQ2⟩ : scrk Q1 ≤ k ∧ scrk Q2 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnQ1, hnQ2⟩ := hnR
                simp only [ssize_sImpL] at hmeas
                rcases List.mem_cons.mp hmR with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sImpL hsideR hsubR hneR Q1 Q2 hQ1 hQ2
            | sImpR hmR hsubR Q =>
                simp only [scrk_sImpR] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnQ⟩ := hnR
                simp only [ssize_sImpR] at hmeas
                exact permuteR_sImpR K hmR hsubR Q (SDer.sFour hm hsub A) hmeas hk hL hR hnL0 hnQ
            | sFour hmR hsubR B =>
                simp only [scrk_sFour] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnB⟩ := hnR
                simp only [ssize_sFour] at hmeas
                exact permuteR_sFour hmR hsubR hneR B hR
            | sT hmR hsubR B =>
                simp only [scrk_sT] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnB⟩ := hnR
                simp only [ssize_sT] at hmeas
                rcases List.mem_cons.mp hmR with hheadR | hsideR
                · cases hheadR
                  obtain ⟨t, ht⟩ := sfour_st_clash
                    (SDer.mono A (fun z hz => hsub z hz) (fun _ hx => hx)) B
                    (mem_of_sub_cons_of_not_mem hsubR hneR)
                  rw [rank_box] at hk
                  refine ⟨t, ?_⟩
                  simp only [scrk_mono] at ht
                  omega
                · exact permuteR_sT hsideR hsubR hneR B hR
            | sMon hR1 hR2 hsubR R1 R2 R3 =>
                simp only [scrk_sMon] at hR
                obtain ⟨hR1k, hR2k, hR3k⟩ : scrk R1 ≤ k ∧ scrk R2 ≤ k ∧ scrk R3 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnR1, hnR2, hnR3⟩ := hnR
                simp only [ssize_sMon] at hmeas
                rcases List.mem_cons.mp hR1 with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sMon hsideR hR2 hsubR hneR R1 R2 R3 hR1k hR2k hR3k
            | sD1 hR1 hsubR B =>
                simp only [scrk_sD1] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnB⟩ := hnR
                simp only [ssize_sD1] at hmeas
                rcases List.mem_cons.mp hR1 with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sD1 hsideR hsubR hneR B hR
            | sD2 hR1 hR2 hsubR R1 R2 R3 =>
                simp only [scrk_sD2] at hR
                obtain ⟨hR1k, hR2k, hR3k⟩ : scrk R1 ≤ k ∧ scrk R2 ≤ k ∧ scrk R3 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnR1, hnR2, hnR3⟩ := hnR
                simp only [ssize_sD2] at hmeas
                rcases List.mem_cons.mp hR1 with hhead1 | hside1
                · rcases List.mem_cons.mp hR2 with hhead2 | hside2
                  · cases hhead1
                  · cases hhead1
                · rcases List.mem_cons.mp hR2 with hhead2 | hside2
                  · cases hhead2
                  · exact permuteR_sD2 hside1 hside2 hsubR hneR R1 R2 R3 hR1k hR2k hR3k
            | sCut hc u v =>
                obtain ⟨huk, hvk, hbk⟩ := sCut_bounds hc hR
                simp only [NoCopy] at hnR
                obtain ⟨hnu, hnv⟩ := hnR
                simp only [ssize_sCut] at hmeas
                exact permuteR_sCut K u v (SDer.sFour hm hsub A) hmeas hbk hk hL huk hvk hnL0 hnu hnv
          · exact permuteL_sFour hside hsub A R hL
      | sT hm hsub B =>
          simp only [scrk_sT] at hL
          simp only [ssize_sT] at hmeas
          simp only [NoCopy] at hnL
          obtain ⟨-, hnB⟩ := hnL
          exact permuteL_sT K hm hsub B R hmeas hk hL hR hnB hnR
      | sMon h1 h2 hsub P1 P2 P3 =>
          have hnL0 : NoCopy a (SDer.sMon h1 h2 hsub P1 P2 P3) := hnL
          simp only [scrk_sMon] at hL
          obtain ⟨hP1, hP2, hP3⟩ : scrk P1 ≤ k ∧ scrk P2 ≤ k ∧ scrk P3 ≤ k := by omega
          simp only [NoCopy] at hnL
          obtain ⟨-, hnP1, hnP2, hnP3⟩ := hnL
          simp only [ssize_sMon] at hmeas
          rcases List.mem_cons.mp h2 with hhead | hside
          · subst a
            cases R with
            | ax hp hq =>
                rcases List.mem_cons.mp hp with h | h
                · exfalso
                  rw [← h] at hk
                  rw [rank_atom] at hk
                  omega
                · exact ⟨axMerge h hq, by simp only [axMerge, scrk_ax]; omega⟩
            | botL hb =>
                rcases List.mem_cons.mp hb with h | h
                · exfalso
                  rw [← h] at hk
                  rw [rank_bot] at hk
                  omega
                · exact ⟨botMerge h, by simp only [botMerge, scrk_botL]; omega⟩
            | sImpL hmR hsubR Q1 Q2 =>
                simp only [scrk_sImpL] at hR
                obtain ⟨hQ1, hQ2⟩ : scrk Q1 ≤ k ∧ scrk Q2 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnQ1, hnQ2⟩ := hnR
                simp only [ssize_sImpL] at hmeas
                rcases List.mem_cons.mp hmR with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sImpL hsideR hsubR hneR Q1 Q2 hQ1 hQ2
            | sImpR hmR hsubR Q =>
                simp only [scrk_sImpR] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnQ⟩ := hnR
                simp only [ssize_sImpR] at hmeas
                exact permuteR_sImpR K hmR hsubR Q (SDer.sMon h1 h2 hsub P1 P2 P3) hmeas hk hL hR hnL0 hnQ
            | sFour hmR hsubR B =>
                simp only [scrk_sFour] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnB⟩ := hnR
                simp only [ssize_sFour] at hmeas
                exact permuteR_sFour hmR hsubR hneR B hR
            | sT hmR hsubR B =>
                simp only [scrk_sT] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnB⟩ := hnR
                simp only [ssize_sT] at hmeas
                rcases List.mem_cons.mp hmR with hheadR | hsideR
                · cases hheadR
                · exact permuteR_sT hsideR hsubR hneR B hR
            | sMon hR1 hR2 hsubR R1 R2 R3 =>
                simp only [scrk_sMon] at hR
                obtain ⟨hR1k, hR2k, hR3k⟩ : scrk R1 ≤ k ∧ scrk R2 ≤ k ∧ scrk R3 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnR1, hnR2, hnR3⟩ := hnR
                simp only [ssize_sMon] at hmeas
                rcases List.mem_cons.mp hR1 with hheadR | hsideR
                · cases hheadR
                  obtain ⟨t, ht⟩ := smon_mon_clash h1
                    (SDer.mono P1 (sub_cons hsub) (fun _ hx => hx))
                    (SDer.mono P2 (sub_cons hsub) (fun _ hx => hx))
                    (SDer.mono P3 (sub_cons hsub) (fun _ hx => hx))
                    hR2
                    (SDer.mono R1 (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                    (SDer.mono R2 (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                    (SDer.mono R3 (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                    hk
                    (by simp only [scrk_mono]; exact hP1)
                    (by simp only [scrk_mono]; exact hP2)
                    (by simp only [scrk_mono]; exact hP3)
                    (by simp only [scrk_mono]; exact hR1k)
                    (by simp only [scrk_mono]; exact hR2k)
                    (by simp only [scrk_mono]; exact hR3k)
                  exact ⟨SDer.mono t (fun _ hx => hx) subset_append_fst,
                    by rw [scrk_mono]; exact ht⟩
                · exact permuteR_sMon hsideR hR2 hsubR hneR R1 R2 R3 hR1k hR2k hR3k
            | sD1 hR1 hsubR B =>
                simp only [scrk_sD1] at hR
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnB⟩ := hnR
                simp only [ssize_sD1] at hmeas
                rcases List.mem_cons.mp hR1 with hheadR | hsideR
                · cases hheadR
                  obtain ⟨t, ht⟩ := smon_d1_clash h1
                    (SDer.mono P1 (sub_cons hsub) (fun _ hx => hx))
                    (SDer.mono B (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                    hk
                    (by simp only [scrk_mono]; exact hP1)
                    (by simp only [scrk_mono]; exact hR)
                  exact ⟨SDer.mono t (fun _ hx => hx) subset_append_fst,
                    by rw [scrk_mono]; exact ht⟩
                · exact permuteR_sD1 hsideR hsubR hneR B hR
            | sD2 hR1 hR2 hsubR R1 R2 R3 =>
                simp only [scrk_sD2] at hR
                obtain ⟨hR1k, hR2k, hR3k⟩ : scrk R1 ≤ k ∧ scrk R2 ≤ k ∧ scrk R3 ≤ k := by omega
                simp only [NoCopy] at hnR
                obtain ⟨hneR, hnR1, hnR2, hnR3⟩ := hnR
                simp only [ssize_sD2] at hmeas
                rcases List.mem_cons.mp hR1 with hhead1 | hside1
                · rcases List.mem_cons.mp hR2 with hhead2 | hside2
                  · cases hhead1
                    cases hhead2
                    obtain ⟨t, ht⟩ := smon_d2_clash_of_eq h1
                      (SDer.mono P1 (sub_cons hsub) (fun _ hx => hx))
                      (SDer.mono R1 (sub_cons (sub_cons (boxes_subset_drop hsubR hneR))) (fun _ hx => hx))
                      hk
                      (by simp only [scrk_mono]; exact hP1)
                      (by simp only [scrk_mono]; exact hR1k)
                    exact ⟨SDer.mono t (fun _ hx => hx) subset_append_fst,
                      by rw [scrk_mono]; exact ht⟩
                  · cases hhead1
                    obtain ⟨t, ht⟩ := smon_d2_clash_of_mem h1
                      (SDer.mono P1 (sub_cons hsub) (fun _ hx => hx))
                      (SDer.mono P2 (sub_cons hsub) (fun _ hx => hx))
                      (SDer.mono P3 (sub_cons hsub) (fun _ hx => hx))
                      hside2
                      (SDer.mono R1 (sub_cons (sub_cons (boxes_subset_drop hsubR hneR))) (fun _ hx => hx))
                      (SDer.mono R2 (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                      (SDer.mono R3 (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                      hk
                      (by simp only [scrk_mono]; exact hP1)
                      (by simp only [scrk_mono]; exact hP2)
                      (by simp only [scrk_mono]; exact hP3)
                      (by simp only [scrk_mono]; exact hR1k)
                      (by simp only [scrk_mono]; exact hR2k)
                      (by simp only [scrk_mono]; exact hR3k)
                    exact ⟨SDer.mono t (fun _ hx => hx) subset_append_fst,
                      by rw [scrk_mono]; exact ht⟩
                · rcases List.mem_cons.mp hR2 with hhead2 | hside2
                  · cases hhead2
                    obtain ⟨t, ht⟩ := smon_d2_clash_of_second_eq h1
                      (SDer.mono P1 (sub_cons hsub) (fun _ hx => hx))
                      (SDer.mono P2 (sub_cons hsub) (fun _ hx => hx))
                      (SDer.mono P3 (sub_cons hsub) (fun _ hx => hx))
                      hside1
                      (SDer.mono R1 (sub_cons (sub_cons (boxes_subset_drop hsubR hneR))) (fun _ hx => hx))
                      (SDer.mono R2 (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                      (SDer.mono R3 (sub_cons (boxes_subset_drop hsubR hneR)) (fun _ hx => hx))
                      hk
                      (by simp only [scrk_mono]; exact hP1)
                      (by simp only [scrk_mono]; exact hP2)
                      (by simp only [scrk_mono]; exact hP3)
                      (by simp only [scrk_mono]; exact hR1k)
                      (by simp only [scrk_mono]; exact hR2k)
                      (by simp only [scrk_mono]; exact hR3k)
                    exact ⟨SDer.mono t (fun _ hx => hx) subset_append_fst,
                      by rw [scrk_mono]; exact ht⟩
                  · exact permuteR_sD2 hside1 hside2 hsubR hneR R1 R2 R3 hR1k hR2k hR3k
            | sCut hc u v =>
                obtain ⟨huk, hvk, hbk⟩ := sCut_bounds hc hR
                simp only [NoCopy] at hnR
                obtain ⟨hnu, hnv⟩ := hnR
                simp only [ssize_sCut] at hmeas
                exact permuteR_sCut K u v (SDer.sMon h1 h2 hsub P1 P2 P3) hmeas hbk hk hL huk hvk hnL0 hnu hnv
          · exact permuteL_sMon h1 hside hsub P1 P2 P3 R hP1 hP2 hP3
      | sD1 h1 hsub P =>
          simp only [scrk_sD1] at hL
          simp only [ssize_sD1] at hmeas
          simp only [NoCopy] at hnL
          obtain ⟨-, hnP⟩ := hnL
          exact permuteL_sD1 h1 hsub P R hL
      | sD2 h1 h2 hsub P1 P2 P3 =>
          simp only [scrk_sD2] at hL
          obtain ⟨hP1, hP2, hP3⟩ : scrk P1 ≤ k ∧ scrk P2 ≤ k ∧ scrk P3 ≤ k := by omega
          simp only [NoCopy] at hnL
          obtain ⟨-, hnP1, hnP2, hnP3⟩ := hnL
          simp only [ssize_sD2] at hmeas
          exact permuteL_sD2 h1 h2 hsub P1 P2 P3 R hP1 hP2 hP3
      | sCut hc u v =>
          obtain ⟨huk, hvk, hbk⟩ := sCut_bounds hc hL
          simp only [NoCopy] at hnL
          obtain ⟨hnu, hnv⟩ := hnL
          simp only [ssize_sCut] at hmeas
          exact permuteL_sCut K u v R hmeas hbk hk huk hvk hR hnu hnv hnR

/-- **The saturated-variant one-step cut elimination.**  For every `k`, a cut on
a formula of rank `k + 1` between saturated derivations of cut rank at most `k`
eliminates into the merged conclusion at cut rank at most `k`. -/
theorem cutElim_all (k : Nat) : CutElim k := by
  intro a Γ₁ Δ₁ Γ₂ Δ₂ L R hk hL hR hnL hnR
  exact cutElim_size k (ssize L + ssize R) L R (Nat.le_refl _) hk hL hR hnL hnR

/-! ## 7. The rank-zero base -/

/-- **The rank-zero base.**  A derivation all of whose cut formulas have rank
zero yields a cut-free `GbMDL` derivation.  This is the `SDer`
analogue of `GbMDLCutRank.tder_crk_zero`: at a `cut` node the recursive results
are combined by the rank-zero single cut `gderiv_rank_zero_cut`. -/
theorem sder_crk_zero :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), scrk t = 0 → GDeriv Γ Δ := by
  intro Γ Δ t
  induction t with
  | ax h1 h2 => intro _; exact .ax h1 h2
  | botL hb => intro _; exact .botL hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro h
      rw [scrk_sImpL] at h
      exact .impL hm
        ((ih1 (by omega)).mono (fun z hz => hsub z hz) (fun _ hx => hx))
        ((ih2 (by omega)).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sImpR hm hsub s ih =>
      intro h
      rw [scrk_sImpR] at h
      exact .impR hm ((ih h).mono (fun _ hx => hx) (fun z hz => sub_cons hsub z hz))
  | sFour hm hsub s ih =>
      intro h
      rw [scrk_sFour] at h
      exact .four hm ((ih h).mono (fun z hz => hsub z hz) (fun _ hx => hx))
  | sT hm hsub s ih =>
      intro h
      rw [scrk_sT] at h
      exact .t hm ((ih h).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h
      rw [scrk_sMon] at h
      exact .mon h1 h2
        ((ih1 (by omega)).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
        ((ih2 (by omega)).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
        ((ih3 (by omega)).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sD1 h1 hsub s ih =>
      intro h
      rw [scrk_sD1] at h
      exact .d1 h1 ((ih h).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h
      rw [scrk_sD2] at h
      exact .d2 h1 h2
        ((ih1 (by omega)).mono (fun z hz => sub_cons (sub_cons hsub) z hz) (fun _ hx => hx))
        ((ih2 (by omega)).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
        ((ih3 (by omega)).mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i a
      intro h
      rw [scrk_sCut] at h
      exact gderiv_rank_zero_cut (a := a) (by omega)
        (ih1 (by omega)) (ih2 (by omega))

/-! ## 8. Saturation and the iteration -/

/-- `Sat t`: every cut node of `t` has both premises satisfying `NoCopy` for the
cut formula.  This is the derivational form of the saturation condition that the
rank step consumes. -/
def Sat : {c : Bool} → {Γ Δ : List Formula} → SDer c Γ Δ → Prop
  | _, _, _, .ax _ _ => True
  | _, _, _, .botL _ => True
  | _, _, _, .sImpL _ _ s1 s2 => Sat s1 ∧ Sat s2
  | _, _, _, .sImpR _ _ s => Sat s
  | _, _, _, .sFour _ _ s => Sat s
  | _, _, _, .sT _ _ s => Sat s
  | _, _, _, .sMon _ _ _ s1 s2 s3 => Sat s1 ∧ Sat s2 ∧ Sat s3
  | _, _, _, .sD1 _ _ s => Sat s
  | _, _, _, .sD2 _ _ _ s1 s2 s3 => Sat s1 ∧ Sat s2 ∧ Sat s3
  | _, _, _, @SDer.sCut _ _ _ a _ s1 s2 => NoCopy a s1 ∧ NoCopy a s2 ∧ Sat s1 ∧ Sat s2

/-- **The missing preservation step, stated exactly.**  `SatStep k` says that the
rank step at level `k` re-enters the saturated fragment: every saturated
derivation of cut rank at most `k + 1` has a saturated reduct of cut rank at most
`k`.  This is *not* a consequence of `cutElim_all`: the rank step's retained
subformula cuts (`SDer.merge L1 R1` on `θ` inside `smon_mon_clash`, the cuts on
`x`, `y` inside `impImp_reduce`) are cut on formulas whose absence from the
premises is not assumed, so their premises need not satisfy `NoCopy`. -/
def SatStep (k : Nat) : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), Sat t → scrk t ≤ k + 1 →
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ Sat t'

/-- A cut-free derivation of the variant is also a derivation of the variant with
cut (the cut flag is inserted by the lift). -/
def SDer.liftTrue : {Γ Δ : List Formula} → SDer false Γ Δ → SDer true Γ Δ
  | _, _, .ax h1 h2 => .ax h1 h2
  | _, _, .botL hb => .botL hb
  | _, _, .sImpL hm hsub s1 s2 => .sImpL hm hsub (SDer.liftTrue s1) (SDer.liftTrue s2)
  | _, _, .sImpR hm hsub s => .sImpR hm hsub (SDer.liftTrue s)
  | _, _, .sFour hm hsub s => .sFour hm hsub (SDer.liftTrue s)
  | _, _, .sT hm hsub s => .sT hm hsub (SDer.liftTrue s)
  | _, _, .sMon h1 h2 hsub s1 s2 s3 =>
      .sMon h1 h2 hsub (SDer.liftTrue s1) (SDer.liftTrue s2) (SDer.liftTrue s3)
  | _, _, .sD1 h1 hsub s => .sD1 h1 hsub (SDer.liftTrue s)
  | _, _, .sD2 h1 h2 hsub s1 s2 s3 =>
      .sD2 h1 h2 hsub (SDer.liftTrue s1) (SDer.liftTrue s2) (SDer.liftTrue s3)
  | _, _, .sCut hc _ _ => nomatch hc

/-- The lift of a cut-free variant derivation has cut rank zero. -/
theorem sder_liftTrue_scrk : ∀ {Γ Δ : List Formula} (t : SDer false Γ Δ),
    scrk (SDer.liftTrue t) = 0 := by
  intro Γ Δ t
  induction t with
  | ax h1 h2 => rfl
  | botL hb => rfl
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      simp only [SDer.liftTrue, scrk_sImpL, ih1, ih2]
      omega
  | sImpR hm hsub s ih =>
      simp only [SDer.liftTrue, scrk_sImpR, ih]
  | sFour hm hsub s ih =>
      simp only [SDer.liftTrue, scrk_sFour, ih]
  | sT hm hsub s ih =>
      simp only [SDer.liftTrue, scrk_sT, ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, scrk_sMon, ih1, ih2, ih3]
      omega
  | sD1 h1 hsub s ih =>
      simp only [SDer.liftTrue, scrk_sD1, ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, scrk_sD2, ih1, ih2, ih3]
      omega
  | sCut hc _ _ => nomatch hc

/-- The lift of a cut-free variant derivation is saturated: it has no cut nodes. -/
theorem sder_liftTrue_sat : ∀ {Γ Δ : List Formula} (t : SDer false Γ Δ),
    Sat (SDer.liftTrue t) := by
  intro Γ Δ t
  induction t with
  | ax h1 h2 => simp only [SDer.liftTrue, Sat]
  | botL hb => simp only [SDer.liftTrue, Sat]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      simp only [SDer.liftTrue, Sat]
      exact ⟨ih1, ih2⟩
  | sImpR hm hsub s ih =>
      simp only [SDer.liftTrue, Sat]
      exact ih
  | sFour hm hsub s ih =>
      simp only [SDer.liftTrue, Sat]
      exact ih
  | sT hm hsub s ih =>
      simp only [SDer.liftTrue, Sat]
      exact ih
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, Sat]
      exact ⟨ih1, ih2, ih3⟩
  | sD1 h1 hsub s ih =>
      simp only [SDer.liftTrue, Sat]
      exact ih
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, Sat]
      exact ⟨ih1, ih2, ih3⟩
  | sCut hc _ _ => nomatch hc

/-- **`SatStep` is available semantically.**  This uses `GbMDL.completeness`
(`cut_admissible`): the reduct is the cut-free variant derivation of the same
sequent, lifted to the calculus with cut.  It supplies `SatStep` without any
syntactic commutation of the retained cuts — the syntactic saturation
preservation remains open; this theorem does not close it. -/
theorem satStep_semantic (k : Nat) : SatStep k := by
  intro Γ Δ t _ _
  obtain ⟨u⟩ := (deriv_iff (c := false)).mp (cut_admissible t.toDer)
  exact ⟨SDer.liftTrue u, by rw [sder_liftTrue_scrk]; omega, sder_liftTrue_sat u⟩

/-- **The syntactic endgame, conditional on saturation preservation.**  Iterating
`SatStep` down to rank zero and applying the rank-zero base yields a cut-free
`GbMDL` derivation of every saturated `SDer` derivation. -/
theorem gderiv_of_satStep (HS : ∀ k, SatStep k) :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), Sat t → GDeriv Γ Δ := by
  intro Γ Δ t hsat
  have aux : ∀ n, ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ),
      Sat t → scrk t ≤ n → GDeriv Γ Δ := by
    intro n
    induction n with
    | zero =>
        intro Γ Δ t _ h
        exact sder_crk_zero t (Nat.le_zero.mp h)
    | succ n ih =>
        intro Γ Δ t hs h
        by_cases h0 : scrk t = 0
        · exact sder_crk_zero t h0
        · obtain ⟨t', ht', hsat'⟩ := HS (scrk t - 1) t hs (by omega)
          exact ih t' hsat' (by omega)
  exact aux (scrk t) t hsat (Nat.le_refl _)

/-! ## 9. Transport back to `GbMDL` -/

/-- A cut-free saturated derivation is a cut-free `GbMDL` derivation: the forward
direction of `deriv_iff` at `c = false`. -/
theorem gderiv_of_sder_false {Γ Δ : List Formula} (t : SDer false Γ Δ) : GDeriv Γ Δ :=
  t.toDer

/-- The `c = false` instance of `deriv_iff`: cut-free derivability agrees with the
cut-free saturated variant. -/
theorem sder_false_iff {Γ Δ : List Formula} :
    GDeriv Γ Δ ↔ Nonempty (SDer false Γ Δ) :=
  deriv_iff (c := false)

/-- **The semantic endform.**  Every saturated derivation has a cut-free `GbMDL`
derivation, through soundness (`SDer.sound`) and semantic completeness
(`GbMDL.completeness`).  This is the route `GbMDL.cut_admissible` already takes;
the module above supplies the syntactic rank step, and the syntactic iteration
is exactly `SatStep`. -/
theorem gderiv_of_sder {Γ Δ : List Formula} (t : SDer true Γ Δ) : GDeriv Γ Δ :=
  cut_admissible t.toDer

/-- The endform for the cumulative calculus, via the same semantic cut
admissibility. -/
theorem gderiv_of_deriv {Γ Δ : List Formula} (h : Der true Γ Δ) : GDeriv Γ Δ :=
  cut_admissible h

/-- **The conditional syntactic cut elimination theorem**, stated in the shape of
`GbMDLCutRank.gderiv_of_cutElim`: from the (proved) one-step elimination
`∀ k, CutElim k` and the (missing) saturation-preservation `∀ k, SatStep k`,
every saturated `SDer` derivation is cut-free derivable. -/
theorem gderiv_cut_elimination_of_cutElim_of_satStep (H : ∀ k, CutElim k)
    (HS : ∀ k, SatStep k) {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : Sat t) :
    GDeriv Γ Δ :=
  gderiv_of_satStep HS t h

/-- **Cut elimination for saturated derivations.**  The unconditional form of
`gderiv_of_satStep`, with `satStep_semantic` supplying saturation preservation.
That ingredient is semantic (it goes through completeness); the syntactic rank
step itself is `cutElim_all`. -/
theorem gderiv_of_saturated {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : Sat t) :
    GDeriv Γ Δ :=
  gderiv_of_satStep satStep_semantic t h

end Scripture.Vedic.GbMDLCutElim
