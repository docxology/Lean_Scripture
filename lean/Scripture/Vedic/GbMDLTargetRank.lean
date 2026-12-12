import Scripture.Vedic.GbMDLDeepUseTransfer
import Scripture.Vedic.GbMDLFullElim

/-!
# Layer 3 — GbMDL: the target rank drop — exact reductions and its unconditional
fragment

`GbMDLDeepUseTransfer` isolated the missing direction of the deep-use residual as
the rank drop

`TargetRankDrop : FoldTargetTransfer S k Γ Δ z w → FoldTargetTransfer S 0 Γ Δ z w`

on inhabited `→R` row shapes.  This module decides what can be decided about it.
It does **not** claim the drop: the component-carrying cut-elimination step
`GbMDLNestedCut.SatClSStep` (equivalently the non-deletion maximal-rank cut
`GbMDLFullElim.ResidualCut`) remains open, and the drop is one of its
consequences.  What is established is the exact reduction, one nontrivial
unconditional fragment, and the exact shape any counterexample must have.

## What is proved

### §1. Cut-free derivations stay inside the subformula universe

* `univ_subset_right` — the sequent universe `univ Γ Δ` is monotone in the right
  context.
* `noCopyAll_of_cutfree_over_univ` — **the cut-free preservation law**: a cut-free
  `SDer false` derivation whose conclusion contexts lie in a subformula-closed
  universe `U` avoids every list `S` disjoint from `U`.  The induction only has
  to read each rule's explicit tail off the universe; there is no cut node (the
  `sCut` constructor of `SDer false` is impossible).

### §2. The unconditional fragment: `S` disjoint from the target's universe

* `foldTargetTransfer_zero_of_avoid_univ` — if `S` avoids `univ (z :: Γ)
  (w :: Δ₁')` and the target is valid, then the rank-zero target transfer exists
  at the same tail `Δ₁'`: completeness gives a cut-free derivation of the target,
  and §1 makes it `S`-avoiding.  This is the fragment named in the
  roadmap ("when `S` avoids the target's subformulas").
* `foldTargetTransfer_drop_of_avoid_univ` — the same as a genuine rank drop: a
  rank-`k` transfer whose component avoids the *whole* context universe
  `univ (z :: Γ) (w :: Δ)` drops to rank zero, because every witness tail
  `Δ₁' ⊆ Δ` sits inside that universe.
* `foldTargetTransfer_drop_nil` — the empty component is a special case, and is
  moreover exactly validity (`foldTargetTransfer_nil_iff_sValid`); the drop at
  `S = []` needs no step hypothesis.
* `foldTargetTransfer_zero_of_bot_mem`, `foldTargetTransfer_zero_of_initial` —
  the two leaf fragments: a `⊥` in the fold's left context, or an initial target
  (`w = atom p ∈ z :: Γ`), give the rank-zero transfer with empty tail for
  *every* component, because the leaf rules have no explicit tail at all.

### §3. The drop follows from the component-carrying step

* `targetRankDrop_of_satClSStep` — **the exact reduction**: if
  `SatClSStep k` holds for every `k`, then `TargetRankDrop` holds on *every*
  shape (not only the inhabited ones).  The witness is pushed down the normal
  form `GbMDLFullElim.satClSStep_all_iff_rankZero`, which preserves the
  conclusion and hence the tail `Δ₁'` and its avoidance clause.
* `deepUseFoldResidual_iff_rankZeroOnInhabited_of_satClSStep` — under
  `∀ k, SatClSStep k`, the deep-use residual is *exactly* the rank-zero target
  transfer on inhabited shapes.  (Unconditionally only one direction holds:
  `deepUseFoldResidual_of_rankZeroOnInhabited`.)
* `rankZeroOnInhabited_of_satClSStep_of_inputSatCl` — `SatClSStep` together with
  the carried input closure `InputSatClUniform` gives the rank-zero transfer on
  inhabited shapes: the row data supplies validity of the fold's target at the
  wholesale tail `Δ₁ ++ Δ'` (`sValid_escapeFold`), the input closure turns any
  derivation of it into an `S`-avoiding saturated one at *some* rank, and §3's
  reduction drops that rank.
* `deepUseFoldResidual_of_satClSStep_of_inputSatCl` — consequently the deep-use
  residual itself follows from the two named open inputs of the library.  This
  is the sense in which the residual and the drop are cut elimination, not a
  semantic or rank-free phenomenon.
* Route (c)'s `TraceOK` discipline is subsumed by the above: the trace-certified
  step is *implied* by the component-carrying step
  (`GbMDLCbB.satClStepTrace_content_of_satClSStep`), so the certified fragment
  adds no hypothesis beyond `SatClSStep`.

### §4. The exact obstruction

* `rank_pos_of_not_foldTargetTransfer_zero` — every failure of the drop has
  positive rank bound `k`: at `k = 0` the transfer already *is* the rank-zero
  one.  So the rank index is doing real work at any counterexample.
* `exists_mem_univ_of_not_foldTargetTransfer_zero` — **the exact necessary
  condition on counterexamples**: if a rank-`k` transfer exists and the rank-zero
  one does not, then some formula of `S` lies in the target's subformula universe
  `univ (z :: Γ) (w :: Δ)`.  Equivalently, *every* refutation of
  `TargetRankDrop` must live outside §2's fragment.
* `not_targetRankDrop_iff` — the exact counterexample shape:
  `¬ TargetRankDrop` iff there are `S, k, Γ, Δ, z, w` with
  `ResidualInhabited S k Γ Δ z w`, `FoldTargetTransfer S k Γ Δ z w`, and
  `¬ FoldTargetTransfer S 0 Γ Δ z w`.
* `not_targetRankDrop_of_refutedTransfer` — the conditional refutation at the
  refuted segment: if the distinguished target of
  `GbMDLDeepUseTransfer` is inhabited **and** admits a rank-`k` transfer, then
  `TargetRankDrop` is false.  The positive-rank transfer is *not* constructed
  here (it is not read off the row data), so this is an interface, not a
  refutation.
* `rank_separated_at_refuted_of_transfer`, `not_avoid_univ_refutedSegment` — the
  two exact sides of that interface: a positive-rank transfer at the refuted
  target would separate the rank levels there, and the refuted target
  (`p = atom 0 ∈ Sref ∩ univ`) is precisely outside §2's unconditional
  fragment, where `not_foldTargetTransfer_zero_refutedSegment` is already
  kernel-checked.

## What remains, exactly

1. `TargetRankDrop` is **equivalent, given the residual, to `RankZeroOnInhabited`**
   (`targetRankDrop_iff_rankZeroOnInhabited_of_deepUseFoldResidual`); §3 shows it
   follows from `SatClSStep`, and §2 proves it unconditionally on the components
   disjoint from the target's subformula universe.  No unconditional
   proof of the general statement and no counterexample are constructed: §4
   localises any counterexample to a shape where `S` meets `univ (z :: Γ)
   (w :: Δ)`, and the only known such refuted target carries *no* rank-`k`
   transfer (`not_foldTargetTransfer_zero_refutedSegment`), so it separates
   nothing.
2. Whether the distinguished target `(atom 0 → atom 1) :: [atom 0] ⊢ [atom 1]`
   (respectively the `→R` row-adapted target `esc :: [p] ⊢ [q]`) is inhabited by
   residual row data is not decided; `not_targetRankDrop_of_refutedTransfer` shows
   that inhabitation plus a positive-rank transfer would refute the drop
   outright.
3. The two named open inputs `SatClSStep` (equivalently `ResidualCut`) and
   `InputSatClUniform` remain open; §3 proves the residual and the drop follow
   from them.

**Frontier sentence.**  `TargetRankDrop` is not a semantic consequence of the
row data: it follows from the component-carrying cut-elimination step
`SatClSStep` (`targetRankDrop_of_satClSStep`) and — with the carried input
closure — gives the deep-use residual exactly
(`deepUseFoldResidual_of_satClSStep_of_inputSatCl`,
`deepUseFoldResidual_iff_rankZeroOnInhabited_of_satClSStep`); unconditionally it
holds on components disjoint from the target's subformula universe
(`foldTargetTransfer_drop_of_avoid_univ`, `foldTargetTransfer_zero_of_avoid_univ`)
and at the empty component (`foldTargetTransfer_drop_nil`), while every failure
must have positive rank and meet that universe
(`rank_pos_of_not_foldTargetTransfer_zero`,
`exists_mem_univ_of_not_foldTargetTransfer_zero`); the refuted segment lies
outside the unconditional fragment (`not_avoid_univ_refutedSegment`) but carries
no known rank-`k` transfer, so it refutes nothing
(`not_targetRankDrop_of_refutedTransfer`).

## Build order

1. §1's `univ_subset_right`, `noCopyAll_of_cutfree_over_univ`.
2. §2's `foldTargetTransfer_zero_of_avoid_univ`, the drop form, the `nil` and
   leaf fragments.
3. §3's `targetRankDrop_of_satClSStep`, the residual equivalences, and the
   `InputSatClUniform` composition.
4. §4's `rank_pos_of_not_foldTargetTransfer_zero`, the universe-meet condition,
   the counterexample characterisation, and the refuted-segment interface.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]`; `Classical.choice`
enters through `GbMDL.completeness` (§2) and the classical negation in §4.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLTargetRank

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLEscapeFold
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLDeepUseFold
open Scripture.Vedic.GbMDLInput
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLDeepUseTransfer
open Scripture.Vedic.GbMDLFullElim

/-! ## 1. Cut-free derivations stay inside the subformula universe -/

/-- The sequent universe `univ Γ Δ` is monotone in the right context. -/
theorem univ_subset_right {Γ Δ Δ' : List Formula} (h : ∀ v ∈ Δ, v ∈ Δ') :
    ∀ x ∈ univ Γ Δ, x ∈ univ Γ Δ' := by
  intro x hx
  rw [univ, List.mem_flatMap] at hx ⊢
  obtain ⟨z, hz, hxz⟩ := hx
  rcases List.mem_append.mp hz with hz | hz
  · exact ⟨z, List.mem_append_left _ hz, hxz⟩
  · exact ⟨z, List.mem_append_right _ (h z hz), hxz⟩

/-- **Cut-free derivations stay inside the subformula universe.**  If `U` is a
closed universe containing the conclusion contexts of a cut-free derivation `t`
and `S` avoids `U`, then `t` is `S`-avoiding in every explicit tail.  Only the
rule tails have to be checked: the `sCut` constructor of `SDer false` is
impossible. -/
theorem noCopyAll_of_cutfree_over_univ :
    ∀ {Γ Δ : List Formula} (t : SDer false Γ Δ) (U S : List Formula),
      Closed U → Over U Γ → Over U Δ → (∀ a ∈ S, a ∉ U) → NoCopyAll S t := by
  intro Γ Δ t
  induction t with
  | ax hp hq =>
      intro U S hU hΓ hΔ hS a ha
      simp only [NoCopy]
  | botL hb =>
      intro U S hU hΓ hΔ hS a ha
      simp only [NoCopy]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro U S hU hΓ hΔ hS a ha
      obtain ⟨hx, hy⟩ := closed_imp hU (hΓ _ hm)
      refine (noCopy_sImpL_iff (c := false) (a := a)).mpr ⟨?_, ?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (hsub a hmem))
      · exact ih1 U S hU (fun z hz => hΓ z (hsub z hz)) (over_cons hx hΔ) hS a ha
      · exact ih2 U S hU (over_cons hy (fun z hz => hΓ z (hsub z hz))) hΔ hS a ha
  | sImpR hm hsub s ih =>
      intro U S hU hΓ hΔ hS a ha
      obtain ⟨hx, hy⟩ := closed_imp hU (hΔ _ hm)
      refine (noCopy_sImpR_iff (c := false) (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΔ a (hsub a hmem))
      · exact ih U S hU (over_cons hx hΓ)
          (over_cons hy (fun z hz => hΔ z (hsub z hz))) hS a ha
  | sFour hm hsub s ih =>
      intro U S hU hΓ hΔ hS a ha
      refine (noCopy_sFour_iff (c := false) (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih U S hU (fun z hz => over_boxes (U := U) hΓ z (hsub z hz))
          (over_single (U := U) (closed_box hU (hΔ _ hm))) hS a ha
  | sT hm hsub s ih =>
      intro U S hU hΓ hΔ hS a ha
      refine (noCopy_sT_iff (c := false) (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (hsub a hmem))
      · exact ih U S hU
          (over_cons (closed_box hU (hΓ _ hm)) (fun z hz => hΓ z (hsub z hz)))
          hΔ hS a ha
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro U S hU hΓ hΔ hS a ha
      refine (noCopy_sMon_iff (c := false) (a := a)).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih1 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).1
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΔ _ h2)).1) hS a ha
      · exact ih2 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΔ _ h2)).2) hS a ha
      · exact ih3 U S hU
          (over_cons (closed_ob hU (hΔ _ h2)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΓ _ h1)).2) hS a ha
  | sD1 h1 hsub s ih =>
      intro U S hU hΓ hΔ hS a ha
      refine (noCopy_sD1_iff (c := false) (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).1
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_nil (U := U)) hS a ha
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro U S hU hΓ hΔ hS a ha
      refine (noCopy_sD2_iff (c := false) (a := a)).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih1 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).1
            (over_cons (closed_ob hU (hΓ _ h2)).1
              (fun z hz => over_boxes (U := U) hΓ z (hsub z hz))))
          (over_nil (U := U)) hS a ha
      · exact ih2 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΓ _ h2)).2) hS a ha
      · exact ih3 U S hU
          (over_cons (closed_ob hU (hΓ _ h2)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΓ _ h1)).2) hS a ha
  | sCut hc _ _ => nomatch hc

/-! ## 2. The unconditional fragment: the component avoids the target universe -/

/-- **The avoid-universe fragment.**  If the target `z :: Γ ⊢ w :: Δ₁'` is valid
and its component avoids the target's subformula universe, the rank-zero target
transfer exists at the same tail: completeness yields a cut-free derivation, and
§1 makes it `S`-avoiding. -/
theorem foldTargetTransfer_zero_of_avoid_univ {S : List Formula}
    {Γ Δ Δ₁' : List Formula} {z w : Formula}
    (hvalid : SValid (z :: Γ) (w :: Δ₁'))
    (hsub : ∀ v ∈ Δ₁', v ∈ Δ)
    (hav : ∀ a ∈ S, a ∉ univ (z :: Γ) (w :: Δ₁')) :
    FoldTargetTransfer S 0 Γ Δ z w := by
  have hd : GDeriv (z :: Γ) (w :: Δ₁') := GbMDL.completeness hvalid
  obtain ⟨t⟩ := (GbMDLSatVariant.deriv_iff (c := false)).mp hd
  have hn : NoCopyAll S t :=
    noCopyAll_of_cutfree_over_univ t (univ (z :: Γ) (w :: Δ₁')) S
      closed_univ over_univ_l over_univ_r hav
  have hSC : SatClS S (SDer.liftTrue t) := satClS_liftTrue t hn
  refine ⟨Δ₁', SDer.liftTrue t, hsub, ?_, ?_, hSC.1, hSC.2⟩
  · intro a ha hmem
    exact hav a ha
      (over_univ_r (Γ := z :: Γ) (Δ := w :: Δ₁') a (List.mem_cons_of_mem w hmem))
  · rw [sder_liftTrue_scrk]
    omega

/-- **The rank drop on the avoid-universe fragment.**  A rank-`k` target transfer
whose component avoids the *whole* context universe `univ (z :: Γ) (w :: Δ)`
drops to rank zero at the same witness tail.  Every witness tail is a
sub-context of `Δ`, hence inside that universe. -/
theorem foldTargetTransfer_drop_of_avoid_univ {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {z w : Formula} (H : FoldTargetTransfer S k Γ Δ z w)
    (hav : ∀ a ∈ S, a ∉ univ (z :: Γ) (w :: Δ)) :
    FoldTargetTransfer S 0 Γ Δ z w := by
  obtain ⟨Δ₁', U', hsub, -, -, hsat, hnc⟩ := H
  have hvalid : SValid (z :: Γ) (w :: Δ₁') := SDer.sound U'
  refine foldTargetTransfer_zero_of_avoid_univ hvalid hsub ?_
  intro a ha hmem
  exact hav a ha (univ_subset_right (Γ := z :: Γ) (Δ := w :: Δ₁') (Δ' := w :: Δ)
    (fun v hv => by
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem w (hsub v hv)) a hmem)

/-- **The empty component drops at every rank**: at `S = []` the target transfer
is validity (`foldTargetTransfer_nil_iff_sValid`), independently of the rank
bound. -/
theorem foldTargetTransfer_drop_nil {k : Nat} {Γ Δ : List Formula} {z w : Formula}
    (H : FoldTargetTransfer [] k Γ Δ z w) : FoldTargetTransfer [] 0 Γ Δ z w :=
  (foldTargetTransfer_nil_iff_sValid (k := 0)).mpr
    ((foldTargetTransfer_nil_iff_sValid (k := k)).mp H)

/-- **The `⊥`-left leaf fragment.**  A `⊥` in the fold's left context gives the
rank-zero target transfer with empty tail for every component: `botL` has no
explicit tail at all. -/
theorem foldTargetTransfer_zero_of_bot_mem {S : List Formula} {Γ Δ : List Formula}
    {z w : Formula} (hb : Formula.bot ∈ z :: Γ) : FoldTargetTransfer S 0 Γ Δ z w := by
  refine ⟨[], SDer.botL hb, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    exact absurd hv List.not_mem_nil
  · intro v hv hmem
    exact absurd hmem List.not_mem_nil
  · rw [scrk_botL]
    omega
  · simp only [SatCl]
  · intro a ha
    simp only [NoCopy]

/-- **The initial-target leaf fragment.**  If the fold's right formula is an atom
already present in the left context, the target is an initial sequent, which has
a rank-zero transfer with empty tail for every component. -/
theorem foldTargetTransfer_zero_of_initial {S : List Formula} {Γ Δ : List Formula}
    {z w : Formula} {p : Nat} (hp : Formula.atom p ∈ z :: Γ)
    (hw : w = Formula.atom p) : FoldTargetTransfer S 0 Γ Δ z w := by
  subst hw
  refine ⟨[], SDer.ax hp ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro v hv
    exact absurd hv List.not_mem_nil
  · intro v hv hmem
    exact absurd hmem List.not_mem_nil
  · rw [scrk_ax]
    omega
  · simp only [SatCl]
  · intro a ha
    simp only [NoCopy]

/-! ## 3. The drop from the component-carrying cut-elimination step -/

/-- **The rank drop follows from the component-carrying step.**  If `SatClSStep k`
holds for every `k`, every `S`-avoiding saturated target transfer drops to cut
rank zero, with the *same* conclusion and hence the same witness tail and
avoidance clause.  The rank normal form
`GbMDLFullElim.satClSStep_all_iff_rankZero` does the iteration. -/
theorem foldTargetTransfer_drop_of_satClSStep (H : ∀ k, SatClSStep k)
    {S : List Formula} {k : Nat} {Γ Δ : List Formula} {z w : Formula}
    (Htr : FoldTargetTransfer S k Γ Δ z w) : FoldTargetTransfer S 0 Γ Δ z w := by
  obtain ⟨Δ₁', U', hsub, hav, -, hsat, hnc⟩ := Htr
  obtain ⟨U₀, h0, hS₀⟩ :=
    (GbMDLFullElim.satClSStep_all_iff_rankZero.mp H) S U' ⟨hsat, hnc⟩
  exact ⟨Δ₁', U₀, hsub, hav, by omega, hS₀.1, hS₀.2⟩

/-- **The rank drop on inhabited shapes** follows from the component-carrying
step; the residual data is not needed for the drop itself. -/
theorem targetRankDrop_of_satClSStep (H : ∀ k, SatClSStep k) : TargetRankDrop :=
  fun S k Γ Δ z w _ Htr => foldTargetTransfer_drop_of_satClSStep H Htr

/-- **Under the component-carrying step the residual is exactly the rank-zero
target transfer**: the rank-`k` transfer at every inhabited shape is dropped to
rank zero, and the rank-zero transfer reconstructs the residual
(`deepUseFoldResidual_of_rankZeroOnInhabited`). -/
theorem deepUseFoldResidual_iff_rankZeroOnInhabited_of_satClSStep
    (H : ∀ k, SatClSStep k) : DeepUseFoldResidual ↔ RankZeroOnInhabited := by
  constructor
  · intro hres S k Γ Δ z w hinh
    exact targetRankDrop_of_satClSStep H S k hinh
      ((deepUseFoldResidual_iff_targetTransfer.mp hres) S k hinh)
  · exact deepUseFoldResidual_of_rankZeroOnInhabited

/-- **The rank-zero transfer on inhabited shapes from the step and the carried
input closure.**  The row data gives validity of the fold's target at the
wholesale tail `Δ₁ ++ Δ'` (`sValid_escapeFold`), `InputSatClS S` turns that into
an `S`-avoiding saturated derivation at some rank
(`exists_foldTargetTransfer_of_inputSatClS`), and the step drops it to rank
zero. -/
theorem rankZeroOnInhabited_of_satClSStep_of_inputSatCl
    (HS : ∀ k, SatClSStep k) (HI : InputSatClUniform) : RankZeroOnInhabited := by
  intro S k Γ Δ z w hinh
  have hinh' : ResidualInhabited S k Γ Δ z w := hinh
  obtain ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, hR, hU,
    hΓmem, hΔmem⟩ := hinh'
  have hvalid : SValid (z :: Γ) (w :: Δ₁ ++ Δ') :=
    sValid_escapeFold (Q := Q) (R' := R') ha hsub'
  obtain ⟨U, -, -⟩ := sder_cutfree_of_sValid hvalid
  obtain ⟨-, -, -, hnR, havΔ₁, -, -, hnaΔ₁⟩ := rootImpR_invariants hS
  have hsplit : (∀ v ∈ S, v ∉ Δ') ∧ NoCopyAll S R' :=
    (noCopyAll_sImpR_iff (c := true) (A := S)).mp hnR
  have hsubTail : ∀ v ∈ Δ₁ ++ Δ', v ∈ Δ := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · rcases List.mem_cons.mp (hsub v hv) with heq | hin
      · exact absurd (heq ▸ hv) hnaΔ₁
      · exact hin
    · exact hsub' v hv
  have havTail : ∀ v ∈ S, v ∉ Δ₁ ++ Δ' := by
    intro v hv
    rw [List.mem_append]
    rintro (h | h)
    · exact havΔ₁ v hv h
    · exact hsplit.1 v hv h
  obtain ⟨k', Htr⟩ :=
    exists_foldTargetTransfer_of_inputSatClS (HI S) ⟨U⟩ hsubTail havTail
  exact foldTargetTransfer_drop_of_satClSStep HS Htr

/-- **The deep-use residual follows from the two named open inputs** of the
library: the component-carrying cut-elimination step and the carried input
closure.  No other ingredient is consumed. -/
theorem deepUseFoldResidual_of_satClSStep_of_inputSatCl
    (HS : ∀ k, SatClSStep k) (HI : InputSatClUniform) : DeepUseFoldResidual :=
  deepUseFoldResidual_of_rankZeroOnInhabited
    (rankZeroOnInhabited_of_satClSStep_of_inputSatCl HS HI)

/-! ## 4. The exact obstruction -/

/-- **Every failure of the drop has positive rank.**  At rank bound `0` the
transfer already *is* the rank-zero transfer, so a counterexample can only sit
at `k > 0`. -/
theorem rank_pos_of_not_foldTargetTransfer_zero {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {z w : Formula} (H : FoldTargetTransfer S k Γ Δ z w)
    (h0 : ¬ FoldTargetTransfer S 0 Γ Δ z w) : 0 < k := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst k
    exact absurd H h0
  · exact hk

/-- **The exact necessary condition on a counterexample.**  If a rank-`k`
transfer exists and the rank-zero one does not, the component must meet the
target's subformula universe.  Equivalently, no refutation of the drop can live
inside §2's fragment. -/
theorem exists_mem_univ_of_not_foldTargetTransfer_zero {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {z w : Formula} (H : FoldTargetTransfer S k Γ Δ z w)
    (h0 : ¬ FoldTargetTransfer S 0 Γ Δ z w) :
    ∃ a, a ∈ S ∧ a ∈ univ (z :: Γ) (w :: Δ) := by
  apply Classical.byContradiction
  intro h
  have hav : ∀ a ∈ S, a ∉ univ (z :: Γ) (w :: Δ) := by
    intro a ha hmem
    exact h ⟨a, ha, hmem⟩
  exact h0 (foldTargetTransfer_drop_of_avoid_univ H hav)

/-- **The exact counterexample shape.**  `TargetRankDrop` fails exactly when some
inhabited shape carries a rank-`k` transfer but no rank-zero one. -/
theorem not_targetRankDrop_iff :
    ¬ TargetRankDrop ↔
      ∃ (S : List Formula) (k : Nat) (Γ Δ : List Formula) (z w : Formula),
        ResidualInhabited S k Γ Δ z w ∧ FoldTargetTransfer S k Γ Δ z w ∧
          ¬ FoldTargetTransfer S 0 Γ Δ z w := by
  unfold TargetRankDrop
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    apply h
    intro S k Γ Δ z w hinh Htr
    apply Classical.byContradiction
    intro h0
    exact h' ⟨S, k, Γ, Δ, z, w, hinh, Htr, h0⟩
  · rintro ⟨S, k, Γ, Δ, z, w, hinh, Htr, h0⟩ D
    exact h0 (D S k hinh Htr)

/-- **The conditional refutation interface at the refuted segment.**  If the
distinguished fold target `esc :: Γref ⊢ q :: Δref` is inhabited by residual row
data and admits a rank-`k` transfer, then `TargetRankDrop` is *false*, because the
rank-zero transfer at that target is already refuted
(`not_foldTargetTransfer_zero_refutedSegment`). -/
theorem not_targetRankDrop_of_refutedTransfer {k : Nat}
    (hinh : ResidualInhabited Sref k Γref Δref esc q)
    (H : FoldTargetTransfer Sref k Γref Δref esc q) : ¬ TargetRankDrop :=
  fun D => not_foldTargetTransfer_zero_refutedSegment (D Sref k hinh H)

/-- **The rank separation at the refuted target, conditional on a positive-rank
transfer.**  A rank-`k` transfer there separates the rank levels at
`(Sref, Γref, Δref, esc, q)`: the rank-zero one does not exist. -/
theorem rank_separated_at_refuted_of_transfer {k : Nat}
    (H : FoldTargetTransfer Sref k Γref Δref esc q) :
    FoldTargetTransfer Sref k Γref Δref esc q ∧
      ¬ FoldTargetTransfer Sref 0 Γref Δref esc q :=
  ⟨H, not_foldTargetTransfer_zero_refutedSegment⟩

/-- The distinguished atom `p = atom 0` lies in the refuted target's subformula
universe. -/
theorem p_mem_univ_refuted : p ∈ univ (esc :: Γref) (q :: Δref) :=
  List.mem_flatMap.mpr
    ⟨p, List.mem_append_left _ (by simp [Γref]), self_mem_sub p⟩

/-- **The refuted target lies outside the unconditional fragment**: its component
`Sref = [escPrin, p]` meets the target's subformula universe at `p`, so
`foldTargetTransfer_drop_of_avoid_univ` cannot be applied there.  This is the
reason the fragment's boundary is real, not vacuous. -/
theorem not_avoid_univ_refutedSegment :
    ¬ (∀ a ∈ Sref, a ∉ univ (esc :: Γref) (q :: Δref)) :=
  fun h => h p (by simp [Sref]) p_mem_univ_refuted

end Scripture.Vedic.GbMDLTargetRank

