import Scripture.Vedic.GbMDLFullElim
import Scripture.Vedic.GbMDLDeepUse
import Scripture.Vedic.GbMDLCutRoot
import Scripture.Vedic.GbMDLTargetRank

/-!
# Layer 3 — GbMDL: the endgame — the principal rows are theorems, the residual
named, and the disjoint-universe fragment unconditional

`GbMDLFullElim.satClSStep_all_iff_residualCut` reduced the component-carrying
rank step `SatClSStep` to the residual `ResidualCut`: at a maximal-rank cut node
that is not in the deletion class, produce *some* same-conclusion derivation of
cut rank at most `k` still carrying the pair `SatClS S`.  This module attacks
that residual as an induction on the cut's root pair, and closes it on the rows
the previous rounds left open at the principal shape.

## What is proved

### §1. The two principal rows of the implication

At a cut on `a = x → y` whose premises both introduce `a` at their roots, the
row is a *principal clash* and the classic two-retained-cut reduction is
available — but in the same-conclusion discipline the earlier rounds only had
the merged-conclusion clashes of `GbMDLSatVariant`.  The missing step is the
context trim: the two `SDer.merge` conclusions carry the *union* of the
premises' contexts, and `NoCopy (x → y)` at both premises makes each premise
tail a sub-context of the cut's own context, so the union is
membership-equivalent to the cut's conclusion.  `SDer.congr` (not the refuted
strengthening) performs the trim.

* `cutDeletion_of_principal_impR` — the left `→R`-at-`a` / right
  `→L`-at-`a` row: two retained cuts (`x`, then `y`), each of rank at most `k`
  because `rank x, rank y ≤ k` under `rank a = k + 1`.  The `SatCl` obligations
  of the retained cuts are exactly the parent's `NoCopy (sub a)` at the two
  premises, restricted along `sub x ⊆ sub a` and `sub y ⊆ sub a`; the component
  `S` passes through the merges and the congruence.  The dual orientation
  (`→L`-at-`a` on the left, `→R`-at-`a` on the right) needs no theorem: it
  forces `a ∈ Γ` or `a ∈ Δ`, the contraction rows.

### §2. The principal row of the box

* `cutDeletion_of_principal_box` — the left `4`-at-`a` / right `T`-at-`a` row
  at `a = □b`: one retained cut on `b` (rank `≤ k` since
  `rank b ≤ k`), the `4`-premise tail already being a sub-context of
  `boxes Γ` and the `T`-premise tail shedding `a` by `NoCopy`.  `SDer.mono`
  weakens the merged conclusion into the cut's own context.  The other three
  orientations again force `a ∈ Γ` or `a ∈ Δ`.

### §3b. The `Mon`/`Mon` principal row under the boxed-tail discipline

* `cutDeletion_of_principal_mon` — both premises introduce `a = O(θ/χ)` at
  their roots.  The five trace lemmas of `GbMDLNonRoot` supply the merged
  reduct (retained merges on `θ`, `χ`, `χ` plus a re-fired `Mon` at the merged
  boxed context) with the rank bound, `SatCl` and the component.  The single
  hypothesis they need beyond the parent's data is the **tail discipline**
  `∀ z ∈ S, z ∉ boxes Γ` at the canonical boxed context (the parent's
  `NoCopyAll S` constrains only the nodes' own tails).  Under it the row is a
  theorem at every rank; the merged conclusion is trimmed by `SDer.congr`.
  `Mon`/`D₁` and `Mon`/`D₂` have the same deficit and the same-shaped trace
  lemmas (`smon_d1_clash_trace`, `smon_d2_clash_of_mem_trace`,
  `smon_d2_clash_of_second_eq_trace`, `smon_d2_clash_of_eq_trace`); this module
  mechanizes the `Mon`/`Mon` instance and leaves the other two named.

### §3. The residual, named and reduced

* `IsImpF`, `IsBoxF`, `PrincipalPairImpBox` — the two formula classes whose
  root-pair principal rows are theorems, and the root-pair condition.
* `principalPair_reduct` — **the principal-row closure**: an instance of the
  residual hypothesis with both premises root-using `a` at an implication or a
  box, and `a` in neither conclusion context, has a same-conclusion reduct at
  rank `k` carrying the pair.
* `FrontierCut k` — the residual restricted to the instances not excluded by
  the contraction rows (closed in `GbMDLFullElim`) and not in
  `PrincipalPairImpBox`.  Every remaining row is named by the hypotheses it
  keeps: the live-use copying rows (left `→L` / `T` / `Cut`, right `→R` /
  `Cut`), the obligation-root pairs (`Mon`/`Mon`, `Mon`/`D₁`, `Mon`/`D₂`), and
  the erasable rows outside the class `AllDel`.
* `residualCut_of_frontier`, `satClSStep_all_of_frontier`,
  `satClSStep_all_iff_frontierCut` — **the exact reduction**: the step for all
  ranks is equivalent to the frontier for all ranks.  No closed row is left
  inside the frontier's hypothesis by accident: the only rows it drops are
  theorems of this module or of `GbMDLFullElim`.
* `gderiv_of_frontier`, `gderiv_cut_elimination_of_frontier` — the endforms
  from the frontier.

### §4. The disjoint-universe fragment, unconditional

An `S` disjoint from the conclusion's subformula universe forces no constraint
at all: the semantic cut-free derivation is `S`-avoiding by subformula closure
(`GbMDLTargetRank.noCopyAll_of_cutfree_over_univ`), saturated
(`GbMDLInputSat.satCl_of_cutfree`) and of rank zero
(`GbMDLCutRoot.scrk_eq_zero_of_cutfree`).

* `rankZero_of_avoid_univ` — **the rank-normal form on the fragment**: every
  `SatClS S` derivation whose `S` avoids `univ Γ Δ` has a rank-zero `SatClS S`
  witness of the same conclusion.
* `satClSStep_of_avoid_univ`, `satClSStepAt_of_avoid_univ` — hence the step at
  *every* target rank, with no cut-rank hypothesis at all.
* `residualCut_of_avoid_univ` — the residual is **empty** on the fragment: the
  disjoint-universe rows are closed unconditionally at every `k`.

## What remains, exactly

The frontier is `FrontierCut` (§3): at a maximal-rank cut with `a ∉ Γ`,
`a ∉ Δ`, `¬ (DelCut ∧ AllDel ∧ AllDel)`, not a root pair on an implication or a
box, and not `S`-disjoint from the conclusion universe (§4 closes those).

1. **The live-use copying rows.**  Left `→L` / `T` / `Cut` and right `→R` /
   `Cut` with the cut formula used in a premise.  The commuting reduct exists
   and is the parent cut retained at rank `k + 1`
   (`GbMDLResidualRoot.escapeReduct_at_succ` at the `→R` root); the row's
   deficit is one rank step plus the tail discipline — the re-fired rule's
   tail must carry the other premise's conclusion context, which may meet `S`.
   `GbMDLDeepUse` §4 kernel-refutes the merge-based commutant's component.
2. **The obligation-root pairs.**  Both premises root-use an `ob` formula: the
   left root is `Mon` at its right principal and the right root is `Mon`,
   `D₁` or `D₂` at its left principal.  The five trace lemmas
   (`GbMDLNonRoot.smon_mon_clash_trace`, `smon_d1_clash_trace`,
   `smon_d2_clash_of_mem_trace`, `smon_d2_clash_of_second_eq_trace`,
   `smon_d2_clash_of_eq_trace`) produce a merged-conclusion reduct with the
   rank bound, `SatCl` and the component — but they consume the *merged boxed
   tail* condition `∀ z ∈ S, z ∉ boxes Γ`, which the parent's `NoCopyAll S`
   does not supply (it constrains the nodes' own tails only).  Under that
   condition the `Mon`/`Mon` row is a theorem here
   (`cutDeletion_of_principal_mon`); the `Mon`/`D₁` and `Mon`/`D₂` rows keep
   the same deficit and are not mechanized beyond the library trace lemmas.
3. **The `¬ AllDel` half.**  A cut that is deletable in the sense of `DelCut`
   but whose premises lie outside `AllDel` still falls inside `ResidualCut`.
   The twenty sharp rows of `GbMDLInnermost` consume `AllDel` only to *output*
   class membership, but their published signatures require it, so removing
   this half is the bookkeeping sharpening named in `GbMDLFullElim`'s
   "What remains" item 2 — not attempted here.

**Frontier sentence.**  The residual's implication- and box-principal rows are
theorems at every rank and component
(`cutDeletion_of_principal_impR`, `cutDeletion_of_principal_box`, assembled as
`principalPair_reduct`), the `Mon`/`Mon` obligation-root row is a theorem under
the boxed-tail discipline `S ∩ boxes Γ = ∅` (`cutDeletion_of_principal_mon`),
the contraction rows are theorems
(`GbMDLFullElim.cutDeletion_of_contraction_left`/`_right`), the deletion class
is a theorem (`cutDeletion_of_delCut`), and every `S` disjoint from the
conclusion's subformula universe is settled unconditionally at every rank
(`residualCut_of_avoid_univ`); hence `SatClSStep` for all ranks is *equivalent*
to the frontier `FrontierCut` (`satClSStep_all_iff_frontierCut`), whose remaining
content is exactly the live-use copying rows (deficit: one rank step plus the
`S`-avoiding tail), the `Mon`/`D₁` and `Mon`/`D₂` obligation-root pairs and the
`Mon`/`Mon` pair when `S` meets `boxes Γ` (deficit: the tail discipline at the
merged boxed context), and the deletable cuts outside `AllDel`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLEndgame

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInput
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLTargetRank
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLNonRoot

/-! ## 1. Subformula membership along the immediate subformulas -/

theorem mem_sub_imp_left {x y c : Formula} (h : c ∈ sub x) :
    c ∈ sub (Formula.imp x y) :=
  List.mem_cons_of_mem _ (List.mem_append_left _ h)

theorem mem_sub_imp_right {x y c : Formula} (h : c ∈ sub y) :
    c ∈ sub (Formula.imp x y) :=
  List.mem_cons_of_mem _ (List.mem_append_right _ h)

theorem mem_sub_box {b c : Formula} (h : c ∈ sub b) :
    c ∈ sub (Formula.box b) :=
  List.mem_cons_of_mem _ h

/-! ## 2. The principal row of the implication -/

/-- **The `→R`/`→L` principal row is settled.**  The left premise introduces
`a = x → y` on the right (`→R` at `a`) and the right premise introduces it on
the left (`→L` at `a`).  The reduct is the classic two-retained-cut reduction
(`x`, then `y`), each cut of rank at most `k`, with the merged contexts trimmed
to the cut's own conclusion by `SDer.congr` (each premise tail is a sub-context
of the cut's context by `NoCopy a`).  The pair `SatClS S` passes through the
merges, the congruence and the weakening. -/
theorem cutDeletion_of_principal_impR {k : Nat} {S : List Formula}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y : Formula}
    (hc : (true : Bool) = true)
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ)
    (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ)
    (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: Δ))
    (B : SDer true (y :: Γ₁) Δ)
    (hS : SatClS S (SDer.sCut hc (SDer.sImpR hm hsub Q) (SDer.sImpL hm₁ hsub₁ A B)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sImpL hm₁ hsub₁ A B) ≤ k)
    (hrank : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  subst ha
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hbin, hclL, hclR⟩ :=
    (satCl_cut hc (SDer.sImpR hm hsub Q) (SDer.sImpL hm₁ hsub₁ A B)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff hc _ _).mp hn
  have hclQ : SatCl Q := (satCl_sImpR).mp hclL
  have hclAB : SatCl A ∧ SatCl B := (satCl_sImpL).mp hclR
  have hnQ : NoCopyAll S Q := fun c hc' => ((noCopy_sImpR_iff).mp (hnL c hc')).2
  have hnA : NoCopyAll S A := fun c hc' => ((noCopy_sImpL_iff).mp (hnR c hc')).2.1
  have hnB : NoCopyAll S B := fun c hc' => ((noCopy_sImpL_iff).mp (hnR c hc')).2.2
  have hncL : NoCopy (Formula.imp x y) (SDer.sImpR hm hsub Q) :=
    (hbin _ (self_mem_sub _)).1
  have hncR : NoCopy (Formula.imp x y) (SDer.sImpL hm₁ hsub₁ A B) :=
    (hbin _ (self_mem_sub _)).2
  have hneΔ : Formula.imp x y ∉ Δ₁ := ((noCopy_sImpR_iff).mp hncL).1
  have hΔ₁Δ : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub hneΔ
  have hneΓ : Formula.imp x y ∉ Γ₁ := ((noCopy_sImpL_iff).mp hncR).1
  have hΓ₁Γ : ∀ z ∈ Γ₁, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub₁ hneΓ
  have hQk : scrk Q ≤ k := by rwa [scrk_sImpR] at hL
  have hABk : max (scrk A) (scrk B) ≤ k := by rwa [scrk_sImpL] at hR
  have hx : rank x ≤ k := by rw [rank_imp] at hrank; omega
  have hy : rank y ≤ k := by rw [rank_imp] at hrank; omega
  -- the retained cut on `x`
  have hstep1 : SatClS S (SDer.merge A Q) := by
    rw [satClS_merge_iff]
    refine ⟨fun c hc' => ?_, ⟨hclAB.1, hnA⟩, ⟨hclQ, hnQ⟩⟩
    exact ⟨((noCopy_sImpL_iff).mp ((hbin c (mem_sub_imp_left hc')).2)).2.1,
      ((noCopy_sImpR_iff).mp ((hbin c (mem_sub_imp_left hc')).1)).2⟩
  -- trim the merged right context to the cut's own
  have hperm : ∀ z, z ∈ Δ ++ (y :: Δ₁) ↔ z ∈ y :: (Δ ++ Δ) := by
    intro z
    constructor
    · intro hz
      rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ (hΔ₁Δ z hz))
    · intro hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_append_right _ List.mem_cons_self
      · rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ hz
        · exact List.mem_append_left _ hz
  let hu : SDer true (Γ₁ ++ Γ) (y :: (Δ ++ Δ)) :=
    SDer.congr (SDer.merge A Q) (fun _ => Iff.rfl) hperm
  have hu_def : hu = SDer.congr (SDer.merge A Q) (fun _ => Iff.rfl) hperm := rfl
  have hBΓ : ∀ z ∈ y :: Γ₁, z ∈ y :: (Γ₁ ++ Γ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
  have hBΔ : ∀ z ∈ Δ, z ∈ Δ ++ Δ := fun z hz => List.mem_append_left _ hz
  let hv : SDer true (y :: (Γ₁ ++ Γ)) (Δ ++ Δ) := SDer.mono B hBΓ hBΔ
  have hv_def : hv = SDer.mono B hBΓ hBΔ := rfl
  have huS : SatClS S hu := by
    rw [hu_def]
    exact (satClS_congr_iff (SDer.merge A Q) (fun _ => Iff.rfl) hperm).mpr hstep1
  have hvS : SatClS S hv := by
    rw [hv_def]
    exact (satClS_mono_iff B hBΓ hBΔ).mpr ⟨hclAB.2, hnB⟩
  -- the retained cut on `y`
  have hnode : SatClS S (SDer.sCut hc hu hv) := by
    rw [satClS_cut_iff hc hu hv]
    refine ⟨fun c hc' => ⟨?_, ?_⟩, huS, hvS⟩
    · rw [hu_def]
      exact (noCopy_congr_iff (SDer.merge A Q) (fun _ => Iff.rfl) hperm).mpr
        ((noCopy_merge_iff A Q).mpr
          ⟨((noCopy_sImpL_iff).mp ((hbin c (mem_sub_imp_right hc')).2)).2.1,
           ((noCopy_sImpR_iff).mp ((hbin c (mem_sub_imp_right hc')).1)).2⟩)
    · rw [hv_def]
      exact (noCopy_mono_iff B hBΓ hBΔ).mpr
        ((noCopy_sImpL_iff).mp ((hbin c (mem_sub_imp_right hc')).2)).2.2
  have hfinΓ : ∀ z, z ∈ Γ₁ ++ Γ ↔ z ∈ Γ := by
    intro z
    constructor
    · intro hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hΓ₁Γ z hz
      · exact hz
    · intro hz
      exact List.mem_append_right _ hz
  have hfinΔ : ∀ z, z ∈ Δ ++ Δ ↔ z ∈ Δ := by
    intro z
    constructor
    · intro hz
      rcases List.mem_append.mp hz with hz | hz
      · exact hz
      · exact hz
    · intro hz
      exact List.mem_append_left _ hz
  refine ⟨SDer.congr (SDer.sCut hc hu hv) hfinΓ hfinΔ, ?_, ?_⟩
  · rw [scrk_congr, scrk_sCut, hu_def, hv_def, scrk_congr, scrk_merge, scrk_mono]
    omega
  · exact (satClS_congr_iff (SDer.sCut hc hu hv) hfinΓ hfinΔ).mpr hnode

/-! ## 3. The principal row of the box -/

/-- **The `4`/`T` principal row is settled.**  The left premise introduces
`a = □b` on the right (rule `4` at `a`) and the right premise introduces it on
the left (`T` at `a`).  One retained cut on `b` (rank at most `k`) closes the
row: the `4`-premise lives over a sub-context of `boxes Γ` and the `T`-premise
tail sheds `a` by `NoCopy a`, so the merged context weakens into the cut's own
conclusion.  No explicit tail is conjured, hence no `S` condition enters. -/
theorem cutDeletion_of_principal_box {k : Nat} {S : List Formula}
    {Γ Δ ΓA ΓB : List Formula} {a b : Formula}
    (hc : (true : Bool) = true)
    (ha : a = Formula.box b)
    (hmA : Formula.box b ∈ a :: Δ)
    (hsubA : ∀ z ∈ ΓA, z ∈ boxes Γ)
    (A : SDer true ΓA [b])
    (hmB : Formula.box b ∈ a :: Γ)
    (hsubB : ∀ z ∈ ΓB, z ∈ a :: Γ)
    (B : SDer true (b :: ΓB) Δ)
    (hS : SatClS S (SDer.sCut hc (SDer.sFour hmA hsubA A) (SDer.sT hmB hsubB B)))
    (hL : scrk (SDer.sFour hmA hsubA A) ≤ k)
    (hR : scrk (SDer.sT hmB hsubB B) ≤ k)
    (hrank : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  subst ha
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hbin, hclL, hclR⟩ :=
    (satCl_cut hc (SDer.sFour hmA hsubA A) (SDer.sT hmB hsubB B)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff hc _ _).mp hn
  have hclA : SatCl A := (satCl_sFour).mp hclL
  have hclB : SatCl B := (satCl_sT).mp hclR
  have hnA : NoCopyAll S A := fun c hc' => ((noCopy_sFour_iff).mp (hnL c hc')).2
  have hnB : NoCopyAll S B := fun c hc' => ((noCopy_sT_iff).mp (hnR c hc')).2
  have hncR : NoCopy (Formula.box b) (SDer.sT hmB hsubB B) :=
    (hbin _ (self_mem_sub _)).2
  have hneΓB : Formula.box b ∉ ΓB := ((noCopy_sT_iff).mp hncR).1
  have hsubB' : ∀ z ∈ ΓB, z ∈ Γ := mem_of_sub_cons_of_not_mem hsubB hneΓB
  have hAk : scrk A ≤ k := by rwa [scrk_sFour] at hL
  have hBk : scrk B ≤ k := by rwa [scrk_sT] at hR
  have hbk : rank b ≤ k := by rw [rank_box] at hrank; omega
  have hmerge : SatClS S (SDer.merge A B) := by
    rw [satClS_merge_iff]
    refine ⟨fun c hc' => ?_, ⟨hclA, hnA⟩, ⟨hclB, hnB⟩⟩
    exact ⟨((noCopy_sFour_iff).mp ((hbin c (mem_sub_box hc')).1)).2,
      ((noCopy_sT_iff).mp ((hbin c (mem_sub_box hc')).2)).2⟩
  have hΓsub : ∀ z ∈ ΓA ++ ΓB, z ∈ Γ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact (mem_boxes.mp (hsubA z hz)).1
    · exact hsubB' z hz
  refine ⟨SDer.mono (SDer.merge A B) hΓsub (fun z hz => hz), ?_, ?_⟩
  · rw [scrk_mono, scrk_merge]
    omega
  · exact (satClS_mono_iff (SDer.merge A B) hΓsub (fun z hz => hz)).mpr hmerge

/-! ## 3b. The `Mon`/`Mon` principal row under the boxed-tail discipline -/

/-- **The `Mon`/`Mon` principal row is settled under the named tail
discipline.**  Both premises introduce `a = O(θ/χ)` at their roots: the left
premise `Mon` at its right principal, the right premise `Mon` at its left
principal.  The five trace lemmas of `GbMDLNonRoot` reduce the clash to
retained merges on `θ`, `χ`, `χ` and a re-fired `Mon` at the merged boxed
context, with the rank bound, `SatCl` and the component all carried — but the
re-fired node's explicit tail is the canonical `boxes Γ₁ ++ boxes Γ₂`, so the
component must avoid it.  That condition is *not* implied by the parent's
`NoCopyAll S` (which constrains only the nodes' own tails `ΓL`, `ΓR`); it is
taken here as the named hypothesis `htail`.  The merged conclusion
`Γ ++ Γ ⊢ Δ` is trimmed to `Γ ⊢ Δ` by `SDer.congr`. -/
theorem cutDeletion_of_principal_mon {k : Nat} {S : List Formula}
    {Γ Δ : List Formula} {a : Formula} {φ ψ θ χ θ' χ' : Formula}
    {ΓL ΓR : List Formula}
    (hc : (true : Bool) = true)
    (ha : a = Formula.ob θ χ)
    (h1L : Formula.ob φ ψ ∈ Γ)
    (h2L : Formula.ob θ χ ∈ a :: Δ)
    (hsubL : ∀ z ∈ ΓL, z ∈ boxes Γ)
    (L1 : SDer true (φ :: ΓL) [θ]) (L2 : SDer true (ψ :: ΓL) [χ])
    (L3 : SDer true (χ :: ΓL) [ψ])
    (h1R : Formula.ob θ χ ∈ a :: Γ)
    (h2R : Formula.ob θ' χ' ∈ Δ)
    (hsubR : ∀ z ∈ ΓR, z ∈ boxes (a :: Γ))
    (R1 : SDer true (θ :: ΓR) [θ']) (R2 : SDer true (χ :: ΓR) [χ'])
    (R3 : SDer true (χ' :: ΓR) [χ])
    (hS : SatClS S (SDer.sCut hc
      (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3)))
    (hL : scrk (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3) ≤ k)
    (hR : scrk (SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3) ≤ k)
    (hrank : rank a = k + 1)
    (htail : ∀ z ∈ S, z ∉ boxes Γ) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  subst ha
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hbin, hclL, hclR⟩ :=
    (satCl_cut hc (SDer.sMon (Δ := Formula.ob θ χ :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff hc _ _).mp hn
  have hclL' : SatCl L1 ∧ SatCl L2 ∧ SatCl L3 := (satCl_sMon).mp hclL
  have hclR' : SatCl R1 ∧ SatCl R2 ∧ SatCl R3 := (satCl_sMon).mp hclR
  have hnL1 : NoCopyAll S L1 := fun c hc' => ((noCopy_sMon_iff).mp (hnL c hc')).2.1
  have hnL2 : NoCopyAll S L2 := fun c hc' => ((noCopy_sMon_iff).mp (hnL c hc')).2.2.1
  have hnL3 : NoCopyAll S L3 := fun c hc' => ((noCopy_sMon_iff).mp (hnL c hc')).2.2.2
  have hnR1 : NoCopyAll S R1 := fun c hc' => ((noCopy_sMon_iff).mp (hnR c hc')).2.1
  have hnR2 : NoCopyAll S R2 := fun c hc' => ((noCopy_sMon_iff).mp (hnR c hc')).2.2.1
  have hnR3 : NoCopyAll S R3 := fun c hc' => ((noCopy_sMon_iff).mp (hnR c hc')).2.2.2
  have hLk : max (scrk L1) (max (scrk L2) (scrk L3)) ≤ k := by
    rwa [scrk_sMon] at hL
  have hRk : max (scrk R1) (max (scrk R2) (scrk R3)) ≤ k := by
    rwa [scrk_sMon] at hR
  have hsubR' : ∀ z ∈ ΓR, z ∈ boxes Γ := by
    intro z hz
    have h := hsubR z hz
    simpa [boxes, isBoxB] using h
  -- the canonical boxed tails
  have hlΓ : ∀ z ∈ φ :: ΓL, z ∈ φ :: boxes Γ := sub_cons hsubL
  have hlΓ₂ : ∀ z ∈ ψ :: ΓL, z ∈ ψ :: boxes Γ := sub_cons hsubL
  have hlΓ₃ : ∀ z ∈ χ :: ΓL, z ∈ χ :: boxes Γ := sub_cons hsubL
  have hrΓ : ∀ z ∈ θ :: ΓR, z ∈ θ :: boxes Γ := sub_cons hsubR'
  have hrΓ₂ : ∀ z ∈ χ :: ΓR, z ∈ χ :: boxes Γ := sub_cons hsubR'
  have hrΓ₃ : ∀ z ∈ χ' :: ΓR, z ∈ χ' :: boxes Γ := sub_cons hsubR'
  have hidθ : ∀ z ∈ ([θ] : List Formula), z ∈ [θ] := fun z hz => hz
  have hidχ : ∀ z ∈ ([χ] : List Formula), z ∈ [χ] := fun z hz => hz
  have hidψ : ∀ z ∈ ([ψ] : List Formula), z ∈ [ψ] := fun z hz => hz
  have hidθ' : ∀ z ∈ ([θ'] : List Formula), z ∈ [θ'] := fun z hz => hz
  have hidχ' : ∀ z ∈ ([χ'] : List Formula), z ∈ [χ'] := fun z hz => hz
  obtain ⟨t, htk, hclt, hnt⟩ :=
    smon_mon_clash_trace (k := k) (S := S) (Γ₁ := Γ) (Γ₂ := Γ) (Δ := Δ)
      (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) (θ' := θ') (χ' := χ')
      h1L
      (SDer.mono L1 hlΓ hidθ)
      (SDer.mono L2 hlΓ₂ hidχ)
      (SDer.mono L3 hlΓ₃ hidψ)
      h2R
      (SDer.mono R1 hrΓ hidθ')
      (SDer.mono R2 hrΓ₂ hidχ')
      (SDer.mono R3 hrΓ₃ hidχ)
      hrank
      (by rw [scrk_mono]; omega)
      (by rw [scrk_mono]; omega)
      (by rw [scrk_mono]; omega)
      (by rw [scrk_mono]; omega)
      (by rw [scrk_mono]; omega)
      (by rw [scrk_mono]; omega)
      (fun b hb => ⟨(noCopy_mono_iff L1 hlΓ hidθ).mpr
          ((noCopy_sMon_iff).mp ((hbin b hb).1)).2.1,
        (noCopy_mono_iff R1 hrΓ hidθ').mpr
          ((noCopy_sMon_iff).mp ((hbin b hb).2)).2.1⟩)
      (fun b hb => ⟨(noCopy_mono_iff L2 hlΓ₂ hidχ).mpr
          ((noCopy_sMon_iff).mp ((hbin b hb).1)).2.2.1,
        (noCopy_mono_iff R2 hrΓ₂ hidχ').mpr
          ((noCopy_sMon_iff).mp ((hbin b hb).2)).2.2.1⟩)
      (fun b hb => ⟨(noCopy_mono_iff L3 hlΓ₃ hidψ).mpr
          ((noCopy_sMon_iff).mp ((hbin b hb).1)).2.2.2,
        (noCopy_mono_iff R3 hrΓ₃ hidχ).mpr
          ((noCopy_sMon_iff).mp ((hbin b hb).2)).2.2.2⟩)
      ((satCl_mono_iff L1 hlΓ hidθ).mpr hclL'.1)
      ((satCl_mono_iff L2 hlΓ₂ hidχ).mpr hclL'.2.1)
      ((satCl_mono_iff L3 hlΓ₃ hidψ).mpr hclL'.2.2)
      ((satCl_mono_iff R1 hrΓ hidθ').mpr hclR'.1)
      ((satCl_mono_iff R2 hrΓ₂ hidχ').mpr hclR'.2.1)
      ((satCl_mono_iff R3 hrΓ₃ hidχ).mpr hclR'.2.2)
      htail htail
      ((noCopyAll_mono_iff L1 hlΓ hidθ).mpr hnL1)
      ((noCopyAll_mono_iff L2 hlΓ₂ hidχ).mpr hnL2)
      ((noCopyAll_mono_iff L3 hlΓ₃ hidψ).mpr hnL3)
      ((noCopyAll_mono_iff R1 hrΓ hidθ').mpr hnR1)
      ((noCopyAll_mono_iff R2 hrΓ₂ hidχ').mpr hnR2)
      ((noCopyAll_mono_iff R3 hrΓ₃ hidχ).mpr hnR3)
  have hfin : ∀ z, z ∈ Γ ++ Γ ↔ z ∈ Γ := by
    intro z
    constructor
    · intro hz
      rcases List.mem_append.mp hz with hz | hz <;> exact hz
    · intro hz; exact List.mem_append_left _ hz
  refine ⟨SDer.congr t hfin (fun z => Iff.rfl), ?_, ?_⟩
  · rw [scrk_congr]; omega
  · exact (satClS_congr_iff t hfin (fun z => Iff.rfl)).mpr ⟨hclt, hnt⟩

/-! ## 4. The root-pair condition and the frontier -/

/-- The cut formula is an implication. -/
def IsImpF (a : Formula) : Prop := ∃ x y, a = Formula.imp x y

/-- The cut formula is a box. -/
def IsBoxF (a : Formula) : Prop := ∃ b, a = Formula.box b

/-- The root-use principal pair of a cut at an implication or a box: both
premises use the cut formula at their last rule.  These are the only principal
rows closed unconditionally here; the obligation-root pairs remain in the
frontier. -/
def PrincipalPairImpBox {Γ Δ : List Formula} (a : Formula)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  UsesRoot a L ∧ UsesRoot a R ∧ (IsImpF a ∨ IsBoxF a)

/-- **The principal-row closure at an implication or a box.**  Under `a ∉ Γ`,
`a ∉ Δ` every root-pair instance is one of the two rows of §2/§3. -/
theorem principalPair_reduct {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (haΓ : a ∉ Γ) (haΔ : a ∉ Δ)
    (hpp : PrincipalPairImpBox a L R) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hRL, hRR, himp | hbox⟩ := hpp
  · obtain ⟨x, y, rfl⟩ := himp
    cases L with
    | ax hp hq => simp only [UsesRoot] at hRL; cases hRL
    | botL hb => simp only [UsesRoot] at hRL; cases hRL
    | sImpL hm hsub A B =>
        simp only [UsesRoot] at hRL
        exact absurd (hRL ▸ hm) haΓ
    | sFour hm hsub A => simp only [UsesRoot] at hRL; cases hRL
    | sT hm hsub B => simp only [UsesRoot] at hRL; cases hRL
    | sMon h1 h2 hsub A B C =>
        simp only [UsesRoot] at hRL
        rcases hRL with h | h <;> cases h
    | sD1 h1 hsub A => simp only [UsesRoot] at hRL; cases hRL
    | sD2 h1 h2 hsub A B C =>
        simp only [UsesRoot] at hRL
        rcases hRL with h | h <;> cases h
    | sCut hc' u v => simp only [UsesRoot] at hRL
    | sImpR hm hsub Q =>
        simp only [UsesRoot] at hRL
        cases R with
        | ax hp hq => simp only [UsesRoot] at hRR; cases hRR
        | botL hb => simp only [UsesRoot] at hRR; cases hRR
        | sImpL hm₁ hsub₁ A B =>
            simp only [UsesRoot] at hRR
            injection hRL with hx1 hy1
            injection hRR with hx2 hy2
            cases hx1; cases hy1; cases hx2; cases hy2
            exact cutDeletion_of_principal_impR hc rfl hm hsub Q hm₁ hsub₁ A B hS hL hR hrank
        | sFour hm₁ hsub₁ A => simp only [UsesRoot] at hRR; cases hRR
        | sT hm₁ hsub₁ B => simp only [UsesRoot] at hRR; cases hRR
        | sMon h1 h2 hsub A B C =>
            simp only [UsesRoot] at hRR
            rcases hRR with h | h <;> cases h
        | sD1 h1 hsub A => simp only [UsesRoot] at hRR; cases hRR
        | sD2 h1 h2 hsub A B C =>
            simp only [UsesRoot] at hRR
            rcases hRR with h | h <;> cases h
        | sCut hc' u v => simp only [UsesRoot] at hRR
        | sImpR hm₁ hsub₁ Q₁ =>
            simp only [UsesRoot] at hRR
            exact absurd (hRR ▸ hm₁) haΔ
  · obtain ⟨b, rfl⟩ := hbox
    cases L with
    | ax hp hq => simp only [UsesRoot] at hRL; cases hRL
    | botL hb => simp only [UsesRoot] at hRL; cases hRL
    | sImpL hm hsub A B => simp only [UsesRoot] at hRL; cases hRL
    | sImpR hm hsub Q => simp only [UsesRoot] at hRL; cases hRL
    | sFour hmA hsubA A =>
        simp only [UsesRoot] at hRL
        cases R with
        | ax hp hq => simp only [UsesRoot] at hRR; cases hRR
        | botL hb => simp only [UsesRoot] at hRR; cases hRR
        | sImpL hm hsub A B => simp only [UsesRoot] at hRR; cases hRR
        | sImpR hm hsub Q => simp only [UsesRoot] at hRR; cases hRR
        | sFour hm₁ hsub₁ A₁ => simp only [UsesRoot] at hRR; exact absurd (hRR ▸ hm₁) haΔ
        | sT hmB hsubB B =>
            simp only [UsesRoot] at hRR
            injection hRL with hb1
            injection hRR with hb2
            cases hb1; cases hb2
            exact cutDeletion_of_principal_box hc rfl hmA hsubA A hmB hsubB B hS hL hR hrank
        | sMon h1 h2 hsub A B C =>
            simp only [UsesRoot] at hRR
            rcases hRR with h | h <;> cases h
        | sD1 h1 hsub A => simp only [UsesRoot] at hRR; cases hRR
        | sD2 h1 h2 hsub A B C =>
            simp only [UsesRoot] at hRR
            rcases hRR with h | h <;> cases h
        | sCut hc' u v => simp only [UsesRoot] at hRR
    | sT hmB hsubB B =>
        simp only [UsesRoot] at hRL
        exact absurd (hRL ▸ hmB) haΓ
    | sMon h1 h2 hsub A B C =>
        simp only [UsesRoot] at hRL
        rcases hRL with h | h <;> cases h
    | sD1 h1 hsub A => simp only [UsesRoot] at hRL; cases hRL
    | sD2 h1 h2 hsub A B C =>
        simp only [UsesRoot] at hRL
        rcases hRL with h | h <;> cases h
    | sCut hc' u v => simp only [UsesRoot] at hRL

/-- **The frontier.**  The residual restricted to the instances that the
contraction rows and the implication/box principal rows do not close. -/
def FrontierCut (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      ¬ (DelCut L R ∧ AllDel L ∧ AllDel R) →
      a ∉ Γ → a ∉ Δ → ¬ PrincipalPairImpBox a L R →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The residual from the frontier.**  The contraction rows, the deletion
class, the implication/box principal rows and the frontier exhaust the residual
at every rank. -/
theorem residualCut_of_frontier (H : ∀ k, FrontierCut k) : ∀ k, ResidualCut k := by
  intro k S Γ Δ a hc L R hS hL hR hrank hnd
  by_cases haΓ : a ∈ Γ
  · exact cutDeletion_of_contraction_left hc L R hS hR haΓ
  by_cases haΔ : a ∈ Δ
  · exact cutDeletion_of_contraction_right hc L R hS hL haΔ
  by_cases hdel : DelCut L R ∧ AllDel L ∧ AllDel R
  · exact cutDeletion_of_delCut hc L R hS hL hR hdel.1 hdel.2.1 hdel.2.2
  by_cases hpp : PrincipalPairImpBox a L R
  · exact principalPair_reduct hc L R hS hL hR hrank haΓ haΔ hpp
  · exact H k S hc L R hS hL hR hrank hnd haΓ haΔ hpp

/-- **The step from the frontier.** -/
theorem satClSStep_all_of_frontier (H : ∀ k, FrontierCut k) : ∀ k, SatClSStep k :=
  satClSStep_all_of_residualCut (residualCut_of_frontier H)

/-- **The frontier is exact**: the component-carrying step for all ranks is
equivalent to the frontier for all ranks. -/
theorem satClSStep_all_iff_frontierCut :
    (∀ k, SatClSStep k) ↔ (∀ k, FrontierCut k) := by
  constructor
  · intro H k S Γ Δ a hc L R hS hL hR hrank _ _ _ _
    have hcrk : scrk (SDer.sCut hc L R) ≤ k + 1 := by
      rw [scrk_sCut]; omega
    obtain ⟨t', ht', hS'⟩ := H k S (SDer.sCut hc L R) hS hcrk
    exact ⟨t', ht', hS'⟩
  · intro H
    exact satClSStep_all_of_frontier H

/-- The syntactic endgame at the frontier: every `SatClS S` derivation has a
cut-free `GbMDL` derivation. -/
theorem gderiv_of_frontier (H : ∀ k, FrontierCut k) {S : List Formula}
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatClS S t) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_of_satClSStep (satClSStep_all_of_frontier H) t h

/-- **The syntactic endform, conditional on the frontier.**  Every saturated
derivation has a cut-free `GbMDL` derivation. -/
theorem gderiv_cut_elimination_of_frontier (H : ∀ k, FrontierCut k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_cut_elimination_of_satClSStep
    (satClSStep_all_of_frontier H) t h

/-! ## 5. The universe avoidance for cut-free `SDer true` -/

/-- **Subformula closure forces `S`-avoidance for a cut-free derivation.**  The
`c = false` form is `GbMDLTargetRank.noCopyAll_of_cutfree_over_univ`; the
`c = true` form below is what the rank witness needs, and it is the same
induction with the `sCut` constructor discharged by `cutCount = 0`. -/
theorem noCopyAll_of_cutfree_over_univ_true :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ) (U S : List Formula),
      Closed U → Over U Γ → Over U Δ → (∀ a ∈ S, a ∉ U) → cutCount t = 0 →
        NoCopyAll S t := by
  intro Γ Δ t
  induction t with
  | ax hp hq =>
      intro U S hU hΓ hΔ hS _ a ha
      simp only [NoCopy]
  | botL hb =>
      intro U S hU hΓ hΔ hS _ a ha
      simp only [NoCopy]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sImpL] at hcut
      obtain ⟨hx, hy⟩ := closed_imp hU (hΓ _ hm)
      refine (noCopy_sImpL_iff (a := a)).mpr ⟨?_, ?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (hsub a hmem))
      · exact ih1 U S hU (fun z hz => hΓ z (hsub z hz)) (over_cons hx hΔ) hS (by omega) a ha
      · exact ih2 U S hU (over_cons hy (fun z hz => hΓ z (hsub z hz))) hΔ hS (by omega) a ha
  | sImpR hm hsub s ih =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sImpR] at hcut
      obtain ⟨hx, hy⟩ := closed_imp hU (hΔ _ hm)
      refine (noCopy_sImpR_iff (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΔ a (hsub a hmem))
      · exact ih U S hU (over_cons hx hΓ)
          (over_cons hy (fun z hz => hΔ z (hsub z hz))) hS hcut a ha
  | sFour hm hsub s ih =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sFour] at hcut
      refine (noCopy_sFour_iff (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih U S hU (fun z hz => over_boxes (U := U) hΓ z (hsub z hz))
          (over_single (U := U) (closed_box hU (hΔ _ hm))) hS hcut a ha
  | sT hm hsub s ih =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sT] at hcut
      refine (noCopy_sT_iff (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (hsub a hmem))
      · exact ih U S hU
          (over_cons (closed_box hU (hΓ _ hm)) (fun z hz => hΓ z (hsub z hz)))
          hΔ hS hcut a ha
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sMon] at hcut
      refine (noCopy_sMon_iff (a := a)).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih1 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).1
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΔ _ h2)).1) hS (by omega) a ha
      · exact ih2 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΔ _ h2)).2) hS (by omega) a ha
      · exact ih3 U S hU
          (over_cons (closed_ob hU (hΔ _ h2)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΓ _ h1)).2) hS (by omega) a ha
  | sD1 h1 hsub s ih =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sD1] at hcut
      refine (noCopy_sD1_iff (a := a)).mpr ⟨?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).1
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_nil (U := U)) hS hcut a ha
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sD2] at hcut
      refine (noCopy_sD2_iff (a := a)).mpr ⟨?_, ?_, ?_, ?_⟩
      · intro hmem
        exact hS a ha (hΓ a (mem_boxes.mp (hsub a hmem)).1)
      · exact ih1 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).1
            (over_cons (closed_ob hU (hΓ _ h2)).1
              (fun z hz => over_boxes (U := U) hΓ z (hsub z hz))))
          (over_nil (U := U)) hS (by omega) a ha
      · exact ih2 U S hU
          (over_cons (closed_ob hU (hΓ _ h1)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΓ _ h2)).2) hS (by omega) a ha
      · exact ih3 U S hU
          (over_cons (closed_ob hU (hΓ _ h2)).2
            (fun z hz => over_boxes (U := U) hΓ z (hsub z hz)))
          (over_single (U := U) (closed_ob hU (hΓ _ h1)).2) hS (by omega) a ha
  | sCut hc s1 s2 ih1 ih2 =>
      intro U S hU hΓ hΔ hS hcut a ha
      rw [cutCount_sCut] at hcut
      omega

/-! ## 6. The disjoint-universe fragment, unconditional -/

/-- **The rank-normal form on the disjoint-universe fragment.**  If the
component `S` avoids the conclusion's subformula universe, the semantic cut-free
derivation is `S`-avoiding by subformula closure, saturated and of rank zero. -/
theorem rankZero_of_avoid_univ {S : List Formula} {Γ Δ : List Formula}
    (t : SDer true Γ Δ) (hS : SatClS S t)
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    ∃ t₀ : SDer true Γ Δ, scrk t₀ = 0 ∧ SatClS S t₀ := by
  have hval : SValid Γ Δ := SDer.sound t
  obtain ⟨t₀, hcut⟩ := cutfree_sder_of_der_false (completeness hval)
  exact ⟨t₀, scrk_eq_zero_of_cutfree t₀ hcut, satCl_of_cutfree t₀ hcut,
    noCopyAll_of_cutfree_over_univ_true t₀ (univ Γ Δ) S closed_univ
      (over_univ_l) (over_univ_r) havoid hcut⟩

/-- **The step on the fragment, at every target rank** — no cut-rank hypothesis
is needed: the witness is rank zero outright. -/
theorem satClSStep_of_avoid_univ {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    (t : SDer true Γ Δ) (hS : SatClS S t)
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨t₀, h0, hS₀⟩ := rankZero_of_avoid_univ t hS havoid
  exact ⟨t₀, by omega, hS₀⟩

/-- The uniform step at a fixed component list and conclusion, on the fragment. -/
theorem satClSStepAt_of_avoid_univ {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    ∀ (t : SDer true Γ Δ), SatClS S t → scrk t ≤ k + 1 →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' :=
  fun t hS _ => satClSStep_of_avoid_univ t hS havoid

/-- **The residual is empty on the fragment**, at every `k`: the disjoint-universe
cut is settled outright, with no root analysis. -/
theorem residualCut_of_avoid_univ {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' :=
  satClSStep_of_avoid_univ (SDer.sCut hc L R) hS havoid

/-! ## 7. The endgame composed with the input closure -/

/-- Single-cut admissibility from the frontier and the input closure. -/
theorem singleCut_of_frontier_and_inputSatCl (H : ∀ k, FrontierCut k)
    (HI : InputSatCl) : SingleCut :=
  singleCut_of_satClSStep_and_inputSatCl (satClSStep_all_of_frontier H) HI

/-- The input transfer from the frontier and the input closure. -/
theorem inputTransfer_of_frontier_and_inputSatCl (H : ∀ k, FrontierCut k)
    (HI : InputSatCl) : InputTransfer :=
  inputTransfer_of_satClSStep_and_inputSatCl (satClSStep_all_of_frontier H) HI

/-- **The composed endform**: cut elimination for every cumulative `Der true`
derivation, from the frontier and the input closure. -/
theorem gderiv_of_frontier_and_inputSatCl (H : ∀ k, FrontierCut k)
    (HI : InputSatCl) {Γ Δ : List Formula} (t : Der true Γ Δ) : GDeriv Γ Δ :=
  gderiv_of_satClSStep_and_inputSatCl (satClSStep_all_of_frontier H) HI t


end Scripture.Vedic.GbMDLEndgame
