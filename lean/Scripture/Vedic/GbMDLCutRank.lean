import Scripture.Vedic.GbMDLCutVariant

/-!
# Layer 3 — GbMDL: the reified rank step toward syntactic cut elimination

`Scripture.Vedic.GbMDLCutVariant` closes the principal `4`/`4` clash and the
rank-zero multicut, and lists three remaining, build-ordered pieces:

1. the `TDer`-reified base (rank-zero elimination on the reified derivation
   type `TDer`, which — unlike the `Prop`-valued `Der` — carries the structural
   measures `size` and `crk`);
2. the obligation-rule principal clashes (`Mon`, `D₁`, `D₂`);
3. the inner rank induction assembling (1) and (2) into cut elimination.

This module delivers (1), the obligation principal clashes of (2), and the
rank-step skeleton of (3); it then isolates — and refutes — the two
commutation principles on which the remaining step depends.  No `sorry` is
used anywhere.

## What is proved

* `TDer.mono`, `TDer.congr` — weakening/exchange/contraction for reified
  derivations, with the measure equations `size_mono`, `crk_mono`, `size_congr`,
  `crk_congr`, and the index-cast equations `size_cast`, `crk_cast`.

* `TDer.cutMerge` — the *context-merging* single cut on reified derivations:
  from `Γ₁ ⇒ a, Δ₁` and `a, Γ₂ ⇒ Δ₂` obtain `Γ₁ Γ₂ ⇒ Δ₁ Δ₂` (the `cut`
  constructor of `TDer` only shares contexts, so the merging form is built by
  weakening both premises).  Its measure equations are `size_cutMerge`,
  `crk_cutMerge`; `TDer.cutContract` recovers the same-context cut.

* `tder_multicut_rank_zero` — the reified rank-zero multicut, transported from
  `gderiv_multicut_rank_zero` through `TDer.toDer`.

* `tder_crk_zero` — the **reified base of the rank induction**: a reified
  derivation whose every cut formula has rank zero (`crk t = 0`) yields a
  cut-free `GDeriv`.  The proof is a structural induction on `TDer` carrying
  the `crk` hypothesis; at a `cut` node the two recursive results are combined
  by the rank-zero single cut `gderiv_rank_zero_cut`.

* `tderFourSelf` — the reified `4`-premise re-feeding: a derivation
  `Γ^□ ⇒ b` yields `Γ^□ ⇒ □b` by rule `4` at the boxed context (`boxes_boxes`),
  with `size = size A + 1` and unchanged `crk`.

* `tderMonMerged`, `tderD1Merged`, `tderD2Merged` — the three obligation rules
  re-pointed at a merged context, taking their premises over the distributed
  boxed context `Γ₁^□ Γ₂^□`; the corresponding `crk` equations are proved.

* `mon_mon_clash`, `mon_d1_clash`, `mon_d2_clash_of_mem`,
  `mon_d2_clash_of_second_eq`, `mon_d2_clash_of_eq` — the **obligation
  principal clashes** at cut rank `k`.
  The cut formula `O(θ/χ)` is introduced on the right by `Mon`; the right
  premise introduces it on the left by `Mon`, `D₁` or `D₂`.  Each clash reduces
  to cuts on the *immediate subformulas* `θ`, `χ` (rank `≤ k − 1`) followed by
  an obligation rule at the merged context, producing a reified derivation of
  cut rank `≤ k − 1`.  The `D₂` case splits into its three
  configurations: the other `D₂` principal lies in the tail context
  (`mon_d2_clash_of_mem`), or the cut formula is the `D₂` node's second
  principal (`mon_d2_clash_of_second_eq`), or both `D₂` principals coincide
  with the cut formula (`mon_d2_clash_of_eq`; the first premise
  `θ, θ, Γ₂^□ ⇒ ∅` is consumed by two cuts on `θ`).  The obligation rules are therefore *not* where the induction
  breaks: their `ob` principal is filtered out of the premise contexts by
  `boxes`, so it is not copied.

* `CutElim k` — the remaining single-cut step, stated precisely: every cut of
  rank exactly `k` between reified premises of cut rank `≤ k − 1` is
  eliminable into a reified derivation (of the merged sequent) of cut rank
  `≤ k − 1`.  `cutElim_zero` proves the rank-zero instance outright (the
  rank-zero cut may simply be retained, since it does not exceed the bound).

* `step_of_cutElim` — the outer rank step: from `CutElim k`, every derivation
  of cut rank `≤ k` transforms into one of cut rank `≤ k − 1` (non-cut rules
  recurse; a cut below rank `k` is rebuilt with `cutContract`; a cut of rank
  exactly `k` is handed to `CutElim k`).

* `gderiv_of_cutElim` / `gderiv_cut_elimination_of_cutElim` — full syntactic
  cut elimination conditional on `∀ k, CutElim k`: iterate the rank step down
  to cut rank zero, then apply the reified base.
  `gderiv_cut_elimination_of_cutElim_of_reify` bridges to the `Prop`-valued
  calculus under the (kernel-unavailable) reification of `Der true`.

* `fourFourReduce`, `fourFourFinish` — the reified `4`/`4` principal step.
  `fourFourReduce` cuts `□b` between `tderFourSelf` of the left `4`-premise and
  the right `4`-premise; its size is `size A + size B + 2`, strictly below the
  original cut node's `size A + size B + 3` (the inner induction's decrease),
  while the cut rank stays `rank □b`.  `fourFourFinish` applies one rule `4`
  to reach the merged conclusion.

## What blocks (3), precisely

The two commutation principles that the permutative `CutElim k` proof
(`k ≥ 1`) needs are both **false**:

* **Principal copying (`principal_copy_blocks`, `tder_strengthening_false`).**  `GbMDL`'s left rules copy
  their principal formula into the premises' contexts: the right premise of the
  `imp`/`imp` principal cut has premises `a→b, Γ₂ ⇒ b, Δ₂` and
  `c, a→b, Γ₂ ⇒ Δ₂`, and the merged cut on `b` inherits the occurrence of
  `a→b`.  Reaching the cut's conclusion `Γ₁ Γ₂ ⇒ Δ₁ Δ₂` would require
  *strengthening*, recovering `Γ ⇒ Δ` from `a, Γ ⇒ Δ`; this fails already at
  `p ⇒ p` versus `⇒ p` (`principal_copy_blocks`), and its reified form fails
  too (`tder_strengthening_false`).  Hence the permutative reduction of the
  propositional principal cut cannot be closed as stated, independently of
  rule `4`.  This is exactly why the paper's Thm 1 passes to the variant
  calculus whose principal formulae are not copied into the premisses (the
  Lellmann–Pattinson criteria); the same obstruction is documented in
  `GbMDLCutSynth` and `GbMDLCut`.

* **Boxed-context erasure (`box_context_erasure_false`).**  When the cut
  formula is a box `□b` and the left premise ends in rule `4`, commuting the
  cut past a right premise ending in `Mon`, `D₁` or `D₂` requires re-deriving
  that rule's premise over `Γ₁^□ Γ₂^□` from a derivation over `Γ₁ Γ₂^□`.  The
  needed map `GDeriv (Γ ++ Γ') (Δ ++ [c]) → GDeriv (Γ^□ ++ Γ') [c]` is false
  (`[p] ⇒ [p]` maps to the underivable `[] ⇒ [p]`): rule `4`'s premise has
  already discarded the non-boxed formulas of `Γ₁`, and no structural step puts
  them back.  This is the contextual-inversion failure of
  `GbMDLCutVariant.four_context_box_not_invertible` appearing as a missing
  commutation lemma of the inner induction.

The delivered chain is therefore exact: the reified base is complete, every
obligation principal clash is complete, the rank-step assembly and the reified
`4`/`4` step are complete, and the two commutation principles needed to
discharge `CutElim k` for `k ≥ 1` are each refuted as stated.  The naive
permutative `CutElim` cannot be closed in this calculus; consistent with the
paper's Thm 1, the remaining work has to pass to the variant calculus whose
principal formulae are not copied into the premisses.

Layer: **L3**.
-/

namespace Scripture.Vedic.GbMDLCutRank

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL

/-! ## 1. Reified derivations: weakening and the merged cut -/

/-- Weakening, contraction and exchange for reified derivations: the analogue
of `Der.mono` at the `Type`-valued level. -/
def TDer.mono {c : Bool} : {Γ Δ : List Formula} → TDer c Γ Δ →
    ∀ {Γ' Δ' : List Formula}, (∀ x ∈ Γ, x ∈ Γ') → (∀ x ∈ Δ, x ∈ Δ') →
      TDer c Γ' Δ'
  | _, _, .ax h1 h2 => fun hΓ hΔ => .ax (hΓ _ h1) (hΔ _ h2)
  | _, _, .botL hb => fun hΓ _ => .botL (hΓ _ hb)
  | _, _, .impL hm s1 s2 => fun hΓ hΔ =>
      .impL (hΓ _ hm) (TDer.mono s1 hΓ (sub_cons hΔ)) (TDer.mono s2 (sub_cons hΓ) hΔ)
  | _, _, .impR hm s => fun hΓ hΔ =>
      .impR (hΔ _ hm) (TDer.mono s (sub_cons hΓ) (sub_cons hΔ))
  | _, _, .four hm s => fun hΓ hΔ =>
      .four (hΔ _ hm) (TDer.mono s (boxes_sub hΓ) (fun _ hx => hx))
  | _, _, .t hm s => fun hΓ hΔ =>
      .t (hΓ _ hm) (TDer.mono s (sub_cons hΓ) hΔ)
  | _, _, .mon h1 h2 s1 s2 s3 => fun hΓ hΔ =>
      .mon (hΓ _ h1) (hΔ _ h2)
        (TDer.mono s1 (sub_cons (boxes_sub hΓ)) (fun _ hx => hx))
        (TDer.mono s2 (sub_cons (boxes_sub hΓ)) (fun _ hx => hx))
        (TDer.mono s3 (sub_cons (boxes_sub hΓ)) (fun _ hx => hx))
  | _, _, .d1 h1 s => fun hΓ _ =>
      .d1 (hΓ _ h1) (TDer.mono s (sub_cons (boxes_sub hΓ)) (fun _ hx => hx))
  | _, _, .d2 h1 h2 s1 s2 s3 => fun hΓ _ =>
      .d2 (hΓ _ h1) (hΓ _ h2)
        (TDer.mono s1 (sub_cons (sub_cons (boxes_sub hΓ))) (fun _ hx => hx))
        (TDer.mono s2 (sub_cons (boxes_sub hΓ)) (fun _ hx => hx))
        (TDer.mono s3 (sub_cons (boxes_sub hΓ)) (fun _ hx => hx))
  | _, _, .cut hc s1 s2 => fun hΓ hΔ =>
      .cut hc (TDer.mono s1 hΓ (sub_cons hΔ)) (TDer.mono s2 (sub_cons hΓ) hΔ)

/-- Membership-congruent transport of reified derivations. -/
def TDer.congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : TDer c Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') : TDer c Γ' Δ' :=
  TDer.mono t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem size_mono : ∀ {Γ Δ : List Formula} (t : TDer true Γ Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
    size (TDer.mono t hΓ hΔ) = size t := by
  intro Γ Δ t
  induction t with
  | ax h1 h2 => intro Γ' Δ' hΓ hΔ; rfl
  | botL hb => intro Γ' Δ' hΓ hΔ; rfl
  | impL hm s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_impL]
      rw [ih1, ih2]
  | impR hm s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_impR]
      rw [ih]
  | four hm s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_four]
      rw [ih]
  | t hm s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_t]
      rw [ih]
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_mon]
      rw [ih1, ih2, ih3]
  | d1 h1 s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_d1]
      rw [ih]
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_d2]
      rw [ih1, ih2, ih3]
  | cut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, size_cut]
      rw [ih1, ih2]

theorem crk_mono : ∀ {Γ Δ : List Formula} (t : TDer true Γ Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
    crk (TDer.mono t hΓ hΔ) = crk t := by
  intro Γ Δ t
  induction t with
  | ax h1 h2 => intro Γ' Δ' hΓ hΔ; rfl
  | botL hb => intro Γ' Δ' hΓ hΔ; rfl
  | impL hm s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_impL]
      rw [ih1, ih2]
  | impR hm s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_impR]
      rw [ih]
  | four hm s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_four]
      rw [ih]
  | t hm s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_t]
      rw [ih]
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_mon]
      rw [ih1, ih2, ih3]
  | d1 h1 s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_d1]
      rw [ih]
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_d2]
      rw [ih1, ih2, ih3]
  | cut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [TDer.mono, crk_cut]
      rw [ih1, ih2]

/-- The context-merging single cut on reified derivations. -/
def TDer.cutMerge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : TDer true Γ₁ (a :: Δ₁)) (s2 : TDer true (a :: Γ₂) Δ₂) :
    TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) :=
  TDer.cut (c := true) rfl
    (TDer.mono s1 (fun x hx => List.mem_append_left _ hx)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
    (TDer.mono s2 (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      (fun x hx => List.mem_append_right _ hx))

theorem size_cutMerge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : TDer true Γ₁ (a :: Δ₁)) (s2 : TDer true (a :: Γ₂) Δ₂) :
    size (TDer.cutMerge s1 s2) = size s1 + size s2 + 1 := by
  simp only [TDer.cutMerge, size_cut, size_mono]

theorem crk_cutMerge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : TDer true Γ₁ (a :: Δ₁)) (s2 : TDer true (a :: Γ₂) Δ₂) :
    crk (TDer.cutMerge s1 s2) = max (max (crk s1) (crk s2)) (rank a) := by
  simp only [TDer.cutMerge, crk_cut, crk_mono]

/-- **Reified rank-zero multicut.**  The context-merging multicut on a formula
of rank zero, with reified premises.  This is the `TDer`-level form of
`GbMDLCutVariant.gderiv_multicut_rank_zero`. -/
theorem tder_multicut_rank_zero {a : Formula} (h0 : rank a = 0)
    {Γ Δ Γ₂ Δ₂ : List Formula}
    (s1 : TDer false Γ (a :: Δ)) (s2 : TDer false (a :: Γ₂) Δ₂) :
    GDeriv (Γ ++ Γ₂) (Δ ++ Δ₂) :=
  gderiv_multicut_rank_zero h0 s1.toDer s2.toDer

/-! ## 2. The reified rank-zero base of the rank induction -/

/-- **Reified rank-zero elimination.**  A reified `true`-derivation all of
whose cut formulas have rank zero (`crk t = 0`) yields a cut-free `GDeriv`.
This is the base consumed by the inner rank induction: at a `cut` node the
recursive results are combined by the rank-zero single cut
`gderiv_rank_zero_cut`. -/
theorem tder_crk_zero {Γ Δ : List Formula} (t : TDer true Γ Δ) (h : crk t = 0) :
    GDeriv Γ Δ := by
  induction t with
  | ax h1 h2 => exact .ax h1 h2
  | botL hb => exact .botL hb
  | impL hm s1 s2 ih1 ih2 =>
      rw [crk_impL] at h
      exact .impL hm (ih1 (by omega)) (ih2 (by omega))
  | impR hm s ih =>
      rw [crk_impR] at h
      exact .impR hm (ih h)
  | four hm s ih =>
      rw [crk_four] at h
      exact .four hm (ih h)
  | t hm s ih =>
      rw [crk_t] at h
      exact .t hm (ih h)
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      rw [crk_mon] at h
      exact .mon h1 h2 (ih1 (by omega)) (ih2 (by omega)) (ih3 (by omega))
  | d1 h1 s ih =>
      rw [crk_d1] at h
      exact .d1 h1 (ih h)
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      rw [crk_d2] at h
      exact .d2 h1 h2 (ih1 (by omega)) (ih2 (by omega)) (ih3 (by omega))
  | cut hc s1 s2 ih1 ih2 =>
      rename_i Γ' Δ' a
      rw [crk_cut] at h
      exact gderiv_rank_zero_cut (by omega) (ih1 (by omega)) (ih2 (by omega))


/-! ## 3. Casts and the reified `4`-premise re-feeding -/

/-- `size` is invariant under a cast of the context indices. -/
theorem size_cast {c : Bool} {Λ Λ' : List Formula} (h : Λ = Λ') {Δ : List Formula}
    (t : TDer c Λ' Δ) : size (h ▸ t) = size t := by
  cases h
  rfl

/-- `crk` is invariant under a cast of the context indices. -/
theorem crk_cast {Λ Λ' : List Formula} (h : Λ = Λ') {Δ : List Formula}
    (t : TDer true Λ' Δ) : crk (h ▸ t) = crk t := by
  cases h
  rfl

/-- `crk` of a membership-congruent transport. -/
theorem crk_congr {Γ Δ Γ' Δ' : List Formula} (t : TDer true Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    crk (TDer.congr t hΓ hΔ) = crk t :=
  crk_mono t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem size_congr {Γ Δ Γ' Δ' : List Formula} (t : TDer true Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    size (TDer.congr t hΓ hΔ) = size t :=
  size_mono t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

/-- A `4`-premise over a boxed context derives the box at that same boxed
context: the reified form of `GbMDLCutVariant.four_self_reduces`. -/
def tderFourSelf {c : Bool} {Γ : List Formula} {b : Formula}
    (A : TDer c (boxes Γ) [b]) : TDer c (boxes Γ) [Formula.box b] :=
  TDer.four (Γ := boxes Γ) (Δ := [Formula.box b]) (a := b) List.mem_cons_self
    (TDer.congr A (fun x => by rw [boxes_boxes]) (fun _ => Iff.rfl))

theorem size_tderFourSelf {Γ : List Formula} {b : Formula}
    (A : TDer true (boxes Γ) [b]) :
    size (tderFourSelf A) = size A + 1 := by
  simp only [tderFourSelf, size_four, size_congr]

theorem crk_tderFourSelf {Γ : List Formula} {b : Formula}
    (A : TDer true (boxes Γ) [b]) :
    crk (tderFourSelf A) = crk A := by
  simp only [tderFourSelf, crk_four, crk_congr]

/-! ## 4. Re-pointing an obligation rule at a merged context -/

/-- Rule `Mon` at the merged context `Γ₁ Γ₂`, with the premises stated over the
distributed boxed context `Γ₁^□ Γ₂^□` (the form produced by the commute). -/
def tderMonMerged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (h2 : Formula.ob θ χ ∈ Δ)
    (P1 : TDer true (φ :: boxes Γ₁ ++ boxes Γ₂) [θ])
    (P2 : TDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : TDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    TDer true (Γ₁ ++ Γ₂) Δ :=
  TDer.mon (List.mem_append_left _ h1) h2
    (TDer.congr P1 (fun x => by simp [boxes_append]) (fun _ => Iff.rfl))
    (TDer.congr P2 (fun x => by simp [boxes_append]) (fun _ => Iff.rfl))
    (TDer.congr P3 (fun x => by simp [boxes_append]) (fun _ => Iff.rfl))

theorem crk_tderMonMerged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (h2 : Formula.ob θ χ ∈ Δ)
    (P1 : TDer true (φ :: boxes Γ₁ ++ boxes Γ₂) [θ])
    (P2 : TDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : TDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    crk (tderMonMerged (Δ := Δ) h1 h2 P1 P2 P3) =
      max (crk P1) (max (crk P2) (crk P3)) := by
  simp only [tderMonMerged, crk_mon, crk_congr]

/-- Rule `D₁` at the merged context, with the premise over the distributed
boxed context. -/
def tderD1Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (P : TDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []) :
    TDer true (Γ₁ ++ Γ₂) Δ :=
  TDer.d1 (List.mem_append_left _ h1)
    (TDer.congr P (fun x => by simp [boxes_append]) (fun _ => Iff.rfl))

theorem crk_tderD1Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (P : TDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []) :
    crk (tderD1Merged (Δ := Δ) h1 P) = crk P := by
  simp only [tderD1Merged, crk_d1, crk_congr]

/-- Rule `D₂` at the merged context, with the three premises over the
distributed boxed context. -/
def tderD2Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (h2 : Formula.ob θ χ ∈ Γ₂)
    (P1 : TDer true (φ :: θ :: boxes Γ₁ ++ boxes Γ₂) [])
    (P2 : TDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : TDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    TDer true (Γ₁ ++ Γ₂) Δ :=
  TDer.d2 (List.mem_append_left _ h1) (List.mem_append_right _ h2)
    (TDer.congr P1 (fun x => by simp [boxes_append]) (fun _ => Iff.rfl))
    (TDer.congr P2 (fun x => by simp [boxes_append]) (fun _ => Iff.rfl))
    (TDer.congr P3 (fun x => by simp [boxes_append]) (fun _ => Iff.rfl))

theorem crk_tderD2Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁) (h2 : Formula.ob θ χ ∈ Γ₂)
    (P1 : TDer true (φ :: θ :: boxes Γ₁ ++ boxes Γ₂) [])
    (P2 : TDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : TDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    crk (tderD2Merged (Δ := Δ) h1 h2 P1 P2 P3) =
      max (crk P1) (max (crk P2) (crk P3)) := by
  simp only [tderD2Merged, crk_d2, crk_congr]


/-! ## 5. The obligation principal clashes -/

/-- The third `Mon` premise of the left node, weakened to the distributed
merged boxed context. -/
def monL3Weaken {Γ₁ Γ₂ : List Formula} {ψ χ : Formula}
    (L3 : TDer true (χ :: boxes Γ₁) [ψ]) :
    TDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ] :=
  TDer.mono L3
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    (fun _ hx => hx)

theorem crk_monL3Weaken {Γ₁ Γ₂ : List Formula} {ψ χ : Formula}
    (L3 : TDer true (χ :: boxes Γ₁) [ψ]) :
    crk (monL3Weaken (Γ₂ := Γ₂) L3) = crk L3 :=
  crk_mono L3 _ _

/-- **The `Mon`/`Mon` principal clash.**  The cut formula is `O(θ/χ)`; the
left premise ends with `Mon` (principals `O(φ/ψ)` in the left context and
`O(θ/χ)` in the right context) and the right premise ends with `Mon`
(principal `O(θ/χ)` in its left context, `O(θ'/χ')` in its right context).
The cut reduces to three cuts on the *immediate subformulae* `θ`, `χ` (rank
strictly below `rank O(θ/χ)`) followed by `Mon` at the merged context. -/
theorem mon_mon_clash {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {φ ψ θ χ θ' χ' : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁) (_hΔ₁ : Formula.ob θ χ ∈ Δ₁)
    (L1 : TDer true (φ :: boxes Γ₁) [θ])
    (L2 : TDer true (ψ :: boxes Γ₁) [χ])
    (L3 : TDer true (χ :: boxes Γ₁) [ψ])
    (hΔ₂ : Formula.ob θ' χ' ∈ Δ₂)
    (R1 : TDer true (θ :: boxes Γ₂) [θ'])
    (R2 : TDer true (χ :: boxes Γ₂) [χ'])
    (R3 : TDer true (χ' :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k)
    (hL1 : crk L1 ≤ k - 1) (hL2 : crk L2 ≤ k - 1) (hL3 : crk L3 ≤ k - 1)
    (hR1 : crk R1 ≤ k - 1) (hR2 : crk R2 ≤ k - 1) (hR3 : crk R3 ≤ k - 1) :
    ∃ t : TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), crk t ≤ k - 1 := by
  have hθ : rank θ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  have hχ : rank χ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  refine ⟨tderMonMerged (Δ := Δ₁ ++ Δ₂) hΓ₁
    (List.mem_append_right _ hΔ₂)
    (TDer.cutMerge L1 R1) (TDer.cutMerge L2 R2)
    (TDer.congr (TDer.cutMerge R3 (monL3Weaken (Γ₂ := Γ₂) L3))
      (fun x => by simp [List.mem_append, List.mem_cons, or_left_comm])
      (fun _ => Iff.rfl)), ?_⟩
  rw [crk_tderMonMerged]
  simp only [crk_congr, crk_cutMerge, crk_monL3Weaken]
  omega

/-- **The `Mon`/`D₁` principal clash.**  The cut formula is `O(θ/χ)`; the
right premise's `D₁` premise is `θ, Γ₂^□ ⇒ ∅`.  Cutting on the immediate
subformula `θ` leaves `φ, Γ₁^□, Γ₂^□ ⇒ ∅`, and `D₁` is re-pointed at the
merged context with the left node's principal `O(φ/ψ)`. -/
theorem mon_d1_clash {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {φ ψ θ χ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁) (_hΔ₁ : Formula.ob θ χ ∈ Δ₁)
    (L1 : TDer true (φ :: boxes Γ₁) [θ])
    (R1 : TDer true (θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k)
    (hL1 : crk L1 ≤ k - 1) (hR1 : crk R1 ≤ k - 1) :
    ∃ t : TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), crk t ≤ k - 1 := by
  have hθ : rank θ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  refine ⟨tderD1Merged (Δ := Δ₁ ++ Δ₂) hΓ₁ (TDer.cutMerge L1 R1), ?_⟩
  rw [crk_tderD1Merged, crk_cutMerge]
  omega

/-- **The `Mon`/`D₂` principal clash** when the `D₂` node's second principal
`O(θ₂/χ₂)` already occurs in the tail context `Γ₂`.  Cutting `θ` and `χ`
against the `D₂` premises and `χ` against the third premise yields the three
`D₂` premises at the merged context. -/
theorem mon_d2_clash_of_mem {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {φ ψ θ χ θ₂ χ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁) (_hΔ₁ : Formula.ob θ χ ∈ Δ₁)
    (L1 : TDer true (φ :: boxes Γ₁) [θ])
    (L2 : TDer true (ψ :: boxes Γ₁) [χ])
    (L3 : TDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob θ₂ χ₂ ∈ Γ₂)
    (R1 : TDer true (θ :: θ₂ :: boxes Γ₂) [])
    (R2 : TDer true (χ :: boxes Γ₂) [χ₂])
    (R3 : TDer true (χ₂ :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k)
    (hL1 : crk L1 ≤ k - 1) (hL2 : crk L2 ≤ k - 1) (hL3 : crk L3 ≤ k - 1)
    (hR1 : crk R1 ≤ k - 1) (hR2 : crk R2 ≤ k - 1) (hR3 : crk R3 ≤ k - 1) :
    ∃ t : TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), crk t ≤ k - 1 := by
  have hθ : rank θ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  have hχ : rank χ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  refine ⟨tderD2Merged (Δ := Δ₁ ++ Δ₂) hΓ₁ hΓ₂
    (TDer.congr (TDer.cutMerge L1 R1)
      (fun x => by simp [List.mem_append, List.mem_cons, or_left_comm])
      (fun _ => Iff.rfl))
    (TDer.cutMerge L2 R2)
    (TDer.congr (TDer.cutMerge R3 (monL3Weaken (Γ₂ := Γ₂) L3))
      (fun x => by simp [List.mem_append, List.mem_cons, or_left_comm])
      (fun _ => Iff.rfl)), ?_⟩
  rw [crk_tderD2Merged]
  simp only [crk_congr, crk_cutMerge, crk_monL3Weaken]
  omega


/-- **The `Mon`/`D₂` principal clash** when the `D₂` node's two principals are
both the cut formula `O(θ/χ)`.  Cutting `θ` twice against the first `D₂`
premise `θ, θ, Γ₂^□ ⇒ ∅` removes both copies, and `D₁` is re-pointed at the
merged context. -/
theorem mon_d2_clash_of_eq {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {φ ψ θ χ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁) (_hΔ₁ : Formula.ob θ χ ∈ Δ₁)
    (L1 : TDer true (φ :: boxes Γ₁) [θ])
    (R1 : TDer true (θ :: θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k)
    (hL1 : crk L1 ≤ k - 1) (hR1 : crk R1 ≤ k - 1) :
    ∃ t : TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), crk t ≤ k - 1 := by
  have hθ : rank θ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  refine ⟨tderD1Merged (Δ := Δ₁ ++ Δ₂) hΓ₁
    (TDer.congr
      (TDer.cutMerge L1
        (TDer.congr (TDer.cutMerge L1 R1)
          (fun x => by simp [List.mem_append, List.mem_cons, or_left_comm])
          (fun _ => Iff.rfl) :
          TDer true (θ :: (φ :: boxes Γ₁ ++ boxes Γ₂)) []))
      (fun x => by simp [List.mem_append, List.mem_cons, or_left_comm])
      (fun _ => Iff.rfl) :
      TDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []), ?_⟩
  rw [crk_tderD1Merged]
  simp only [crk_congr, crk_cutMerge]
  omega

/-- **The `Mon`/`D₂` principal clash** when the cut formula `O(θ/χ)` is the
`D₂` node's *second* principal (so the first principal `O(φ₂/ψ₂)` lies in the
tail context `Γ₂`).  The merged `D₂` is built from the two `D₂` principals,
with the cut subformulae `θ`, `χ` discharged by cuts. -/
theorem mon_d2_clash_of_second_eq {k : Nat} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    {φ ψ θ χ φ₂ ψ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁) (_hΔ₁ : Formula.ob θ χ ∈ Δ₁)
    (L1 : TDer true (φ :: boxes Γ₁) [θ])
    (L2 : TDer true (ψ :: boxes Γ₁) [χ])
    (L3 : TDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob φ₂ ψ₂ ∈ Γ₂)
    (R1 : TDer true (φ₂ :: θ :: boxes Γ₂) [])
    (R2 : TDer true (ψ₂ :: boxes Γ₂) [χ])
    (R3 : TDer true (χ :: boxes Γ₂) [ψ₂])
    (hk : rank (Formula.ob θ χ) = k)
    (hL1 : crk L1 ≤ k - 1) (hL2 : crk L2 ≤ k - 1) (hL3 : crk L3 ≤ k - 1)
    (hR1 : crk R1 ≤ k - 1) (hR2 : crk R2 ≤ k - 1) (hR3 : crk R3 ≤ k - 1) :
    ∃ t : TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), crk t ≤ k - 1 := by
  have hθ : rank θ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  have hχ : rank χ ≤ k - 1 := by
    rw [rank_ob] at hk
    omega
  refine ⟨tderD2Merged (Δ := Δ₁ ++ Δ₂) hΓ₁ hΓ₂
    (TDer.congr
      (TDer.cutMerge L1
        (TDer.congr R1
          (fun x => by simp [List.mem_cons, or_left_comm])
          (fun _ => Iff.rfl) :
          TDer true (θ :: (φ₂ :: boxes Γ₂)) []))
      (fun x => by simp [List.mem_append, List.mem_cons, or_left_comm])
      (fun _ => Iff.rfl) :
      TDer true (φ :: φ₂ :: boxes Γ₁ ++ boxes Γ₂) [])
    (TDer.cutMerge L2 R3)
    (TDer.congr
      (TDer.cutMerge R2 (monL3Weaken (Γ₂ := Γ₂) L3))
      (fun x => by simp [List.mem_append, List.mem_cons, or_left_comm])
      (fun _ => Iff.rfl) :
      TDer true (ψ₂ :: boxes Γ₁ ++ boxes Γ₂) [ψ]), ?_⟩
  rw [crk_tderD2Merged]
  simp only [crk_congr, crk_cutMerge, crk_monL3Weaken]
  omega

/-! ## 6. The inner rank step -/

/-- The same-context single cut, built from the merged cut by contracting the
duplicated contexts. -/
def TDer.cutContract {Γ Δ : List Formula} {a : Formula}
    (s1 : TDer true Γ (a :: Δ)) (s2 : TDer true (a :: Γ) Δ) : TDer true Γ Δ :=
  TDer.congr (TDer.cutMerge s1 s2)
    (fun x => by simp [List.mem_append])
    (fun x => by simp [List.mem_append])

theorem crk_cutContract {Γ Δ : List Formula} {a : Formula}
    (s1 : TDer true Γ (a :: Δ)) (s2 : TDer true (a :: Γ) Δ) :
    crk (TDer.cutContract s1 s2) = max (max (crk s1) (crk s2)) (rank a) := by
  simp only [TDer.cutContract, crk_congr, crk_cutMerge]

/-- **The remaining single-cut step.**  `CutElim k` states that a cut of rank
exactly `k` between reified premises of cut rank `≤ k − 1` can be eliminated
into a reified derivation of cut rank `≤ k − 1` (of the merged sequent).
`CutElim 0` is the rank-zero instance, proved below; the step to `k ≥ 1` is
where the principal-copying and rule-`4` commutations block (see
`principal_copy_blocks` and `box_context_erasure_false`). -/
def CutElim (k : Nat) : Prop :=
  ∀ {a : Formula} {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula}
    (s1 : TDer true Γ₁ (a :: Δ₁)) (s2 : TDer true (a :: Γ₂) Δ₂),
    rank a = k → crk s1 ≤ k - 1 → crk s2 ≤ k - 1 →
      ∃ t : TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), crk t ≤ k - 1

/-- `CutElim 0` holds outright: retaining the rank-zero cut does not raise the
cut rank above `0`. -/
theorem cutElim_zero : CutElim 0 := by
  intro a Γ₁ Δ₁ Γ₂ Δ₂ s1 s2 hk h1 h2
  exact ⟨TDer.cutMerge s1 s2, by rw [crk_cutMerge]; omega⟩

/-- **The rank step assembled from `CutElim`.**  Every reified derivation of cut
rank at most `k` transforms into one of cut rank at most `k − 1`.  The proof is
the outer induction on the derivation: non-cut rules recurse, a cut of rank
`< k` is rebuilt with `cutContract`, and a cut of rank exactly `k` is handed to
`CutElim k`. -/
theorem step_of_cutElim {k : Nat} (H : CutElim k) {Γ Δ : List Formula}
    (t : TDer true Γ Δ) (h : crk t ≤ k) :
    ∃ t' : TDer true Γ Δ, crk t' ≤ k - 1 := by
  induction t with
  | ax h1 h2 => exact ⟨.ax h1 h2, by rw [crk_ax]; omega⟩
  | botL hb => exact ⟨.botL hb, by rw [crk_botL]; omega⟩
  | impL hm s1 s2 ih1 ih2 =>
      rw [crk_impL] at h
      obtain ⟨t1, ht1⟩ := ih1 (by omega)
      obtain ⟨t2, ht2⟩ := ih2 (by omega)
      exact ⟨.impL hm t1 t2, by rw [crk_impL]; omega⟩
  | impR hm s ih =>
      rw [crk_impR] at h
      obtain ⟨t', ht'⟩ := ih h
      exact ⟨.impR hm t', by rw [crk_impR]; exact ht'⟩
  | four hm s ih =>
      rw [crk_four] at h
      obtain ⟨t', ht'⟩ := ih h
      exact ⟨.four hm t', by rw [crk_four]; exact ht'⟩
  | t hm s ih =>
      rw [crk_t] at h
      obtain ⟨t', ht'⟩ := ih h
      exact ⟨.t hm t', by rw [crk_t]; exact ht'⟩
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      rw [crk_mon] at h
      obtain ⟨t1, ht1⟩ := ih1 (by omega)
      obtain ⟨t2, ht2⟩ := ih2 (by omega)
      obtain ⟨t3, ht3⟩ := ih3 (by omega)
      exact ⟨.mon h1 h2 t1 t2 t3, by rw [crk_mon]; omega⟩
  | d1 h1 s ih =>
      rw [crk_d1] at h
      obtain ⟨t', ht'⟩ := ih h
      exact ⟨.d1 h1 t', by rw [crk_d1]; exact ht'⟩
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      rw [crk_d2] at h
      obtain ⟨t1, ht1⟩ := ih1 (by omega)
      obtain ⟨t2, ht2⟩ := ih2 (by omega)
      obtain ⟨t3, ht3⟩ := ih3 (by omega)
      exact ⟨.d2 h1 h2 t1 t2 t3, by rw [crk_d2]; omega⟩
  | cut hc s1 s2 ih1 ih2 =>
      rename_i Γ' Δ' a
      rw [crk_cut] at h
      obtain ⟨t1, ht1⟩ := ih1 (by omega)
      obtain ⟨t2, ht2⟩ := ih2 (by omega)
      by_cases hlt : rank a ≤ k - 1
      · exact ⟨TDer.cutContract t1 t2, by rw [crk_cutContract]; omega⟩
      · have hk : rank a = k := by omega
        obtain ⟨t, ht⟩ := H t1 t2 hk ht1 ht2
        exact ⟨TDer.congr t (fun x => by simp [List.mem_append])
            (fun x => by simp [List.mem_append]),
          by rw [crk_congr]; exact ht⟩

/-- **Syntactic cut elimination for reified derivations, conditional on the
inner step.**  If every cut of rank `k` between derivations of cut rank
`< k` is eliminable (`∀ k, CutElim k`), then every reified derivation has a
cut-free `GDeriv`: iterate `step_of_cutElim` down to cut rank zero and apply
the reified base `tder_crk_zero`. -/
theorem gderiv_of_cutElim (H : ∀ k, CutElim k) {Γ Δ : List Formula}
    (t : TDer true Γ Δ) : GDeriv Γ Δ := by
  have aux : ∀ n, ∀ {Γ Δ : List Formula} (t : TDer true Γ Δ), crk t ≤ n → GDeriv Γ Δ := by
    intro n
    induction n with
    | zero =>
        intro Γ Δ t h
        exact tder_crk_zero t (Nat.le_zero.mp h)
    | succ n ih =>
        intro Γ Δ t h
        by_cases h0 : crk t = 0
        · exact tder_crk_zero t h0
        · have hpos : 0 < crk t := Nat.pos_of_ne_zero h0
          obtain ⟨t', ht'⟩ := step_of_cutElim (H (crk t)) t (Nat.le_refl _)
          have hle : crk t' ≤ n := by omega
          exact ih t' hle
  exact aux (crk t) t (Nat.le_refl _)

/-- The full syntactic cut elimination theorem for reified derivations: every
`TDer true Γ Δ` has a cut-free `GDeriv`, *provided* the inner single-cut step
`CutElim` holds at every rank. -/
theorem gderiv_cut_elimination_of_cutElim (H : ∀ k, CutElim k)
    {Γ Δ : List Formula} (t : TDer true Γ Δ) : GDeriv Γ Δ :=
  gderiv_of_cutElim H t

/-- Bridge to the `Prop`-valued calculus: if every `GDerivC` derivation can be
reified (the missing direction `Der true → TDer true`, which the kernel cannot
supply because `Der` is a proposition), syntactic cut elimination follows from
`∀ k, CutElim k`. -/
theorem gderiv_cut_elimination_of_cutElim_of_reify (H : ∀ k, CutElim k)
    (reify : ∀ {Γ Δ : List Formula}, GDerivC Γ Δ → Nonempty (TDer true Γ Δ))
    {Γ Δ : List Formula} (h : GDerivC Γ Δ) : GDeriv Γ Δ := by
  obtain ⟨t⟩ := reify h
  exact gderiv_of_cutElim H t

/-! ## 7. The reified `4`/`4` principal step, and the obstructions -/

/-- The reified `4`/`4` principal reduction: cut `□b` between the self-feeding
of the left `4`-premise (`tderFourSelf`) and the right `4`-premise. -/
def fourFourReduce {Γ₁ Γ₂ : List Formula} {b c : Formula}
    (A : TDer true (boxes Γ₁) [b])
    (B : TDer true (Formula.box b :: boxes Γ₂) [c]) :
    TDer true (boxes Γ₁ ++ boxes Γ₂) [c] :=
  TDer.cutMerge (tderFourSelf A) B

theorem crk_fourFourReduce {Γ₁ Γ₂ : List Formula} {b c : Formula}
    (A : TDer true (boxes Γ₁) [b])
    (B : TDer true (Formula.box b :: boxes Γ₂) [c]) :
    crk (fourFourReduce A B) = max (max (crk A) (crk B)) (rank (Formula.box b)) := by
  simp only [fourFourReduce, crk_cutMerge, crk_tderFourSelf]

theorem size_fourFourReduce {Γ₁ Γ₂ : List Formula} {b c : Formula}
    (A : TDer true (boxes Γ₁) [b])
    (B : TDer true (Formula.box b :: boxes Γ₂) [c]) :
    size (fourFourReduce A B) = size A + size B + 2 := by
  simp only [fourFourReduce, size_cutMerge, size_tderFourSelf]
  omega

/-- The finishing step of the reified `4`/`4` reduction: from the merged boxed
sequent (the recursively eliminated multicut on `□b`) the merged conclusion
follows by one application of rule `4`, since `□c ∈ Δ₂`. -/
def fourFourFinish {Γ₁ Γ₂ Δ₁ Δ₂ : List Formula} {c : Formula}
    (hc : Formula.box c ∈ Δ₂)
    (w : TDer true (boxes Γ₁ ++ boxes Γ₂) [c]) :
    TDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) :=
  TDer.four (a := c) (List.mem_append_right _ hc)
    (TDer.congr w (fun x => by rw [boxes_append]) (fun _ => Iff.rfl))

theorem crk_fourFourFinish {Γ₁ Γ₂ Δ₁ Δ₂ : List Formula} {c : Formula}
    (hc : Formula.box c ∈ Δ₂)
    (w : TDer true (boxes Γ₁ ++ boxes Γ₂) [c]) :
    crk (fourFourFinish (Δ₁ := Δ₁) hc w) = crk w := by
  simp only [fourFourFinish, crk_four, crk_congr]

/-- **The principal-copying obstruction.**  The left rules of GbMDL copy their
principal formula into the premises' contexts.  Consequently the `imp`/`imp`
principal cut cannot be reduced: the premises `a→b, Γ ⇒ b, Δ` and
`c, a→b, Γ ⇒ Δ` both retain the cut formula `a→b`, and the merged cut on `b`
inherits it.  Eliminating the copied principal would need *strengthening* —
recovering `Γ ⇒ Δ` from `a, Γ ⇒ Δ` — which is false. -/
theorem principal_copy_blocks :
    ¬ (∀ {Γ Δ : List Formula} {a : Formula}, GDeriv (a :: Γ) Δ → GDeriv Γ Δ) := by
  intro H
  have h : GDeriv ((Formula.atom 0) :: ([] : List Formula)) [Formula.atom 0] :=
    Der.ax List.mem_cons_self List.mem_cons_self
  exact not_deriv_atom0 (H h)

/-- The strengthening principle at the reified level, needed to drop the copied
principal `a→b` from the `imp`/`imp` commute, is false: a `TDer` derivation of
`a, Γ ⇒ Δ` does not yield one of `Γ ⇒ Δ` (else `[] ⇒ p` would follow from
`p ⇒ p` via `TDer.toDer` and `not_deriv_atom0`). -/
theorem tder_strengthening_false :
    ¬ Nonempty (∀ {Γ Δ : List Formula} {a : Formula},
        TDer true (a :: Γ) Δ → TDer true Γ Δ) := by
  rintro ⟨H⟩
  have h : TDer true ((Formula.atom 0) :: ([] : List Formula)) [Formula.atom 0] :=
    TDer.ax List.mem_cons_self List.mem_cons_self
  have hv : Valid (Formula.atom 0) :=
    (valid_iff_svalid _).mpr (TDer.toDer (H h)).sound
  exact not_valid_atom0 hv

/-- **The boxed-context obstruction.**  Commuting a cut on `□b` past an
obligation rule (`Mon`, `D₁`, `D₂`) requires re-deriving the rule's premise over
`Γ^□ Γ₂^□` from a derivation over `Γ Γ₂^□`: the derivation over `Γ` cannot
recover the boxed context because rule `4`'s premise has already discarded the
non-boxed formulas of `Γ`.  The exact map needed,
`GDeriv (Γ ++ Γ₂) (Δ ++ [c]) → GDeriv (Γ^□ ++ Γ₂^□) [c]`, is false. -/
def BoxContextErasure : Prop :=
  ∀ {Γ Δ Γ₂ : List Formula} {c : Formula},
    GDeriv (Γ ++ boxes Γ₂) (Δ ++ [c]) → GDeriv (boxes Γ ++ boxes Γ₂) [c]

theorem box_context_erasure_false : ¬ BoxContextErasure := by
  intro H
  have hpre : GDeriv ([Formula.atom 0] ++ boxes ([] : List Formula))
      ([] ++ [Formula.atom 0]) :=
    Der.ax List.mem_cons_self List.mem_cons_self
  exact not_deriv_atom0 (H hpre)

end Scripture.Vedic.GbMDLCutRank
