import Scripture.Vedic.GbMDLFailRows

/-!
# Layer 3 — GbMDL: the both-premises-essential failing rows, resolved

`GbMDLFailRows` reduced the component-carrying rank step to the frontier
`FrontierFailRows k`: the cut nodes at which *both* premises essentially use the
cut formula (`Uses a L`, `Uses a R`), the passive-side erasure does not apply, and
the cut is not one of the deletable rows (`¬ (DelCut L R ∧ AllDel L ∧ AllDel R)`).
The module left the class open, with the inhabited witness `ess` showing that the
class is non-vacuous and that a reduct exists there, but supplying no uniform
construction.

This module resolves the class in the only way the data allow: by pinning it to
its exact content, and by **removing its deletable half outright**.

## What is proved

### §1. The deletable half of the class is empty

`GbMDLFullElim.cutDeletion_of_delCut` deletes a root cut at a deletable row only
under the whole-derivation hypothesis `AllDel L`, `AllDel R` (the `GbMDLInnermost`
erasure is an induction over the deletion class).  At the row itself that
hypothesis is unnecessary: the `GbMDLDeepUse` row lemmas delete the cut at its
own conclusion from the row data alone, and their reducts have cut rank at most
the deletable premise's — the *sharp* bound that the published statements relax
to the cut node's rank.  §1 reproves the eleven shapes that can occur at a
both-essential deletable row with the sharp bound:

* `sharp_left_sImpR`, `sharp_left_sFour`, `sharp_left_sMon`, `sharp_left_sD1`,
  `sharp_left_sD2` — the left premise rooted at a rule that never copies the cut
  formula's position (`RectLeft`), at a both-essential row;
* `sharp_right_sImpL`, `sharp_right_sT`, `sharp_right_sMon`, `sharp_right_sD1`,
  `sharp_right_sD2`, `sharp_right_botL` — the right duals (the `⊥L` leaf is
  reachable at a both-essential row only with `a = ⊥`, so it carries its own
  sharp lemma).

The dispatcher `rowReduct_of_delCut` then shows: **`DelCut L R` alone suffices**
at a both-essential row.  Hence the frontier's `AllDel` conjuncts are redundant,
and the class "deletable cuts outside `AllDel`" is closed.

### §2. The frontier with the deletable half removed

* `FrontierEssRows k` — the frontier with `¬ (DelCut ∧ AllDel ∧ AllDel)` replaced
  by `¬ DelCut`, i.e. exactly the non-deletable both-premises-essential rows.
* `frontierFailRows_of_frontierEssRows` — the reduced frontier implies the
  fail-rows frontier (the deletable half is §1).
* `frontierEssRows_of_frontierFailRows` — the converse inclusion (fewer
  instances), so the two frontiers are **equivalent**
  (`frontierEssRows_iff_frontierFailRows`), and
  `satClSStep_all_iff_frontierEssRows` restates the exact reduction.
* `gderiv_of_frontierEssRows`, `gderiv_cut_elimination_of_frontierEssRows` — the
  syntactic endforms from the reduced frontier.

### §3. The exact shape census of the residual

* `rootUse_left_shape` / `rootUse_right_shape` — under `a ∉ Γ` (resp. `a ∉ Δ`), a
  root use of `a` at the left (resp. right) premise is one of exactly three
  (resp. five, plus the `⊥L` leaf at `a = ⊥`) introduction shapes: `→R`, `4`,
  `Mon`-with-`a`-principal on the left; `→L`, `T`, `Mon`, `D₁`, `D₂`-with-`a`-
  principal on the right.
* `both_rootUse_imp_pair` — **both premises root-using `a` is not a residual
  shape**: it forces `PrincipalPairImpBox a L R` (at `a` an implication or a box)
  or `ObligationRootPair Γ Δ a L R` (at `a` an obligation), both closed
  unconditionally in `GbMDLEndgame` / `GbMDLObligationPairs`.  Hence the
  non-deletable both-essential rows have **at least one live-use copying
  premise**.
* `notDelCut_census_left` / `notDelCut_census_right` — at `¬ DelCut` each premise
  is a live-use copying row (`RefireLeft` / `RefireRight` / nested shape) or a
  root use.
* `essRows_census` — **the exact residual**: every `FrontierEssRows` instance is
  one of
  - a live-use left re-fire with the tail discipline failing (`RefireLeft a L ∧
    ¬ Avoid S Γ`), or a left nested row with the sibling closure failing;
  - a live-use right re-fire with `¬ Avoid S Δ`, or a right nested row with the
    failing sibling.
  No other row shape survives.
* `essRows_liveUse_exists` — in particular **at least one premise is a live-use
  copying row** at every non-deletable both-essential row.
* `FrontierCensusRows k` — the frontier statement taken only on the four census
  shapes.  `frontierEssRows_iff_censusRows` — **the exact residual**: the
  reduced frontier is *equivalent* to its census restriction, and
  `satClSStep_all_iff_frontierCensusRows` restates the rank step through it.

### §4. The rank obstruction and the one-step relaxation

* `rowReductSucc_of_rowData` — the one-rank relaxation `RowReductSucc S k Γ Δ` is
  **automatic** at every row: the cut node itself is the reduct.
* `recut_rank_succ`, `recut_not_rowReduct` — any construction that re-fires the
  cut on `a` between premises of cut rank `≤ k` lands at rank exactly `k + 1`, so
  no re-cut pays the row's own rank; the gap between §4's trivial relaxation and
  the frontier is exactly one rank.

### §5. The disjoint-universe escape

* `rowReduct_of_avoid_univ` — if `S` avoids the conclusion's subformula universe,
  the row closes at every rank (`GbMDLEndgame.residualCut_of_avoid_univ`).
* `essRows_residual_meets_univ` — hence a frontier instance can fail only when
  `S` meets `univ Γ Δ`: the residual is confined to `∃ z ∈ S, z ∈ univ Γ Δ`.

### §6. The inhabited instance, placed exactly

The `GbMDLFailRows` witness `ess` is placed in the census and its route failures
are made explicit:

* `ess_refireLeft`, `ess_rootUse_R` — the left premise is a live-use `→L` re-fire,
  the right premise a root use of `essA` at `→L` (so `ess` is a §3 residual
  instance, and its right side is *not* a re-fire).
* `ess_commutant_not_saturated` — the canonical commutant of the row is **not**
  `SatClS` (the component meets the cut's left context), so the disciplined route
  is dead at the witness.
* `ess_routes_fail` — at the witness every named route fails: the erasure (both
  premises use), the principal pair (`¬ PrincipalPairImpBox`), the deletion class
  (`¬ DelCut`), the canonical commutant (`¬ NoCopyAll`), and any re-cut on `a`
  costs `k + 1`.
* `ess_verdict` — the packaged statement: the row is an inhabited
  `FrontierEssRows 0` instance, every named construction fails at it, and yet a
  reduct exists (`ess_rowReduct`).  Hence the class is **inhabited and not
  refuted**; what is missing is a uniform reduct at the census shapes of §3.

## What remains, exactly

The residual is now the class of §3: the two left re-fire rows (`→L`, `T`) and
the right re-fire row (`→R`) with their discipline failing, together with the two
nested `Cut` rows whose sibling closure fails, at a both-essential row whose other
premise is either a live-use copying row or one of §3's root-use shapes.
The deletable half of the original frontier is closed (§1–§2); the rank axis is
not the obstruction (§4: the re-cut costs exactly `k + 1`, the relaxation is
automatic); the universe axis is not the obstruction off `univ Γ Δ` (§5).  The
witness `ess` shows the class is inhabited and true but that the canonical
commutant, the erasure, the principal pair, the deletion and the re-cut all fail
there (§6).  So the residual is exactly the tail discipline `Avoid S Γ` /
`Avoid S Δ` and the sibling closures `NoCopyAll (sub b)` at the five live-use
copying shapes — the two components `GbMDLStrengthened` isolated, now with the
deletable class removed and the shape census pinned.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLEssRows

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLEndgame
open Scripture.Vedic.GbMDLCopyRows
open Scripture.Vedic.GbMDLStrengthened
open Scripture.Vedic.GbMDLObligationPairs
open Scripture.Vedic.GbMDLFailRows

/-! ## 1. The deletable half of the both-essential class is empty -/

/-- **`→R` on the left, sharp bound.**  At a both-essential row the left premise
rooted at `→R` at a principal different from the cut formula is deleted: the node
is re-fired at the cut's conclusion over the same premise, and its cut rank is
exactly `scrk L` (not merely the cut node's). -/
theorem sharp_left_sImpR {Γ Δ Δ₁ : List Formula} {a x y : Formula} {S : List Formula}
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (P : SDer true (x :: Γ) (y :: Δ₁))
    (R : SDer true (a :: Γ) Δ)
    (hroot : ¬ UsesRoot a (SDer.sImpR hm hsub P))
    (hcl : SatCl (SDer.sCut rfl (SDer.sImpR hm hsub P) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sImpR hm hsub P) R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sImpR hm hsub P) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sImpR hm hsub P) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sImpR hm hsub P) R).mp hn
  have hnc : NoCopy a (SDer.sImpR hm hsub P) := (hclob a (self_mem_sub a)).1
  have hne : a ∉ Δ₁ := ((noCopy_sImpR_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.imp x y ∈ Δ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  refine ⟨SDer.sImpR hm' hsub' P, ?_, ?_, ?_⟩
  · simp [scrk_sImpR]
  · exact (satCl_sImpR).mpr ((satCl_sImpR).mp hclL)
  · exact (noCopyAll_sImpR_iff).mpr
      ⟨tail_avoids_sImpR hnL, ((noCopyAll_sImpR_iff).mp hnL).2⟩

/-- **`4` on the left, sharp bound.** -/
theorem sharp_left_sFour {Γ Δ T : List Formula} {a b : Formula} {S : List Formula}
    (hm : Formula.box b ∈ a :: Δ) (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (A : SDer true T [b]) (R : SDer true (a :: Γ) Δ)
    (hroot : ¬ UsesRoot a (SDer.sFour hm hsub A))
    (hcl : SatCl (SDer.sCut rfl (SDer.sFour hm hsub A) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sFour hm hsub A) R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sFour hm hsub A) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨-, hclL, -⟩ := (satCl_cut rfl (SDer.sFour hm hsub A) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sFour hm hsub A) R).mp hn
  have hm' : Formula.box b ∈ Δ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sFour hm' hsub A, by simp [scrk_sFour],
    (satCl_sFour).mpr ((satCl_sFour).mp hclL),
    fun z hz => (noCopy_sFour_iff).mpr ((noCopy_sFour_iff).mp (hnL z hz))⟩

/-- **`Mon` on the left, sharp bound.** -/
theorem sharp_left_sMon {Γ Δ T : List Formula} {a φ ψ θ χ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ a :: Δ)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ) Δ)
    (hroot : ¬ UsesRoot a (SDer.sMon h1 h2 hsub P1 P2 P3))
    (hcl : SatCl (SDer.sCut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sMon h1 h2 hsub P1 P2 P3) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨-, hclL, -⟩ := (satCl_cut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hn
  have h2' : Formula.ob θ χ ∈ Δ := mem_of_cons_of_ne h2 (fun h => hroot (Or.inr h.symm))
  exact ⟨SDer.sMon h1 h2' hsub P1 P2 P3, by simp [scrk_sMon],
    (satCl_sMon).mpr ((satCl_sMon).mp hclL),
    fun z hz => (noCopy_sMon_iff).mpr ((noCopy_sMon_iff).mp (hnL z hz))⟩

/-- **`D₁` on the left, sharp bound.** -/
theorem sharp_left_sD1 {Γ Δ T : List Formula} {a φ ψ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P : SDer true (φ :: T) []) (R : SDer true (a :: Γ) Δ)
    (hcl : SatCl (SDer.sCut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sD1 (Δ := a :: Δ) h1 hsub P) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨-, hclL, -⟩ := (satCl_cut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hcl
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hn
  exact ⟨SDer.sD1 (Δ := Δ) h1 hsub P, by simp [scrk_sD1],
    (satCl_sD1).mpr ((satCl_sD1).mp hclL),
    fun z hz => (noCopy_sD1_iff).mpr ((noCopy_sD1_iff).mp (hnL z hz))⟩

/-- **`D₂` on the left, sharp bound.** -/
theorem sharp_left_sD2 {Γ Δ T : List Formula} {a φ ψ θ χ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ) Δ)
    (hcl : SatCl (SDer.sCut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨-, hclL, -⟩ :=
    (satCl_cut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hcl
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hn
  exact ⟨SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3, by simp [scrk_sD2],
    (satCl_sD2).mpr ((satCl_sD2).mp hclL),
    fun z hz => (noCopy_sD2_iff).mpr ((noCopy_sD2_iff).mp (hnL z hz))⟩

/-- **`⊥L` on the right, sharp bound.**  The right premise rooted at `⊥L` with
`a ≠ ⊥`: the witness `⊥` lies in the left context and survives into `Γ`. -/
theorem sharp_right_botL {Γ Δ : List Formula} {a : Formula} {S : List Formula}
    (hb : Formula.bot ∈ a :: Γ) (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.botL hb : SDer true (a :: Γ) Δ))
    (hcl : SatCl (SDer.sCut rfl L (SDer.botL hb : SDer true (a :: Γ) Δ)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.botL hb : SDer true (a :: Γ) Δ))) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.botL hb : SDer true (a :: Γ) Δ) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  have hb' : Formula.bot ∈ Γ := mem_of_cons_of_ne hb (fun h => hroot h.symm)
  exact ⟨SDer.botL hb', by simp [scrk_botL], by simp only [SatCl],
    fun z hz => by simp only [NoCopy]⟩

/-- **`4` on the right, sharp bound.** -/
theorem sharp_right_sFour {Γ Δ T : List Formula} {a b : Formula} {S : List Formula}
    (hm : Formula.box b ∈ Δ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (A : SDer true T [b]) (L : SDer true Γ (a :: Δ))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sFour hm hsub A)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sFour hm hsub A))) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sFour hm hsub A) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sFour hm hsub A)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sFour hm hsub A)).mp hn
  have hnc : NoCopy a (SDer.sFour hm hsub A) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sFour_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  exact ⟨SDer.sFour hm hsub' A, by simp [scrk_sFour],
    (satCl_sFour).mpr ((satCl_sFour).mp hclR),
    fun z hz => (noCopy_sFour_iff).mpr ((noCopy_sFour_iff).mp (hnR z hz))⟩

/-- **`→L` on the right, sharp bound.** -/
theorem sharp_right_sImpL {Γ Δ T : List Formula} {a x y : Formula} {S : List Formula}
    (hm : Formula.imp x y ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ a :: Γ)
    (Q1 : SDer true T (x :: Δ)) (Q2 : SDer true (y :: T) Δ)
    (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sImpL hm hsub Q1 Q2))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sImpL hm hsub Q1 Q2)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sImpL hm hsub Q1 Q2))) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sImpL hm hsub Q1 Q2) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sImpL hm hsub Q1 Q2)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sImpL hm hsub Q1 Q2)).mp hn
  have hnc : NoCopy a (SDer.sImpL hm hsub Q1 Q2) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sImpL_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.imp x y ∈ Γ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sImpL hm' hsub' Q1 Q2, by simp [scrk_sImpL],
    (satCl_sImpL).mpr ((satCl_sImpL).mp hclR),
    fun z hz => (noCopy_sImpL_iff).mpr ((noCopy_sImpL_iff).mp (hnR z hz))⟩

/-- **`T` on the right, sharp bound.** -/
theorem sharp_right_sT {Γ Δ T : List Formula} {a b : Formula} {S : List Formula}
    (hm : Formula.box b ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ a :: Γ)
    (B : SDer true (b :: T) Δ) (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sT (Δ := Δ) hm hsub B))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sT (Δ := Δ) hm hsub B)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sT (Δ := Δ) hm hsub B))) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sT (Δ := Δ) hm hsub B) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sT (Δ := Δ) hm hsub B)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sT (Δ := Δ) hm hsub B)).mp hn
  have hnc : NoCopy a (SDer.sT (Δ := Δ) hm hsub B) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sT_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.box b ∈ Γ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sT hm' hsub' B, by simp [scrk_sT],
    (satCl_sT).mpr ((satCl_sT).mp hclR),
    fun z hz => (noCopy_sT_iff).mpr ((noCopy_sT_iff).mp (hnR z hz))⟩

/-- **`Mon` on the right, sharp bound.** -/
theorem sharp_right_sMon {Γ Δ T : List Formula} {a φ ψ θ χ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (h2 : Formula.ob θ χ ∈ Δ)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sMon h1 h2 hsub P1 P2 P3))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3))) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sMon h1 h2 hsub P1 P2 P3) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)).mp hn
  have hnc : NoCopy a (SDer.sMon h1 h2 hsub P1 P2 P3) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sMon_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hroot (Or.inl h.symm))
  exact ⟨SDer.sMon h1' h2 hsub' P1 P2 P3, by simp [scrk_sMon],
    (satCl_sMon).mpr ((satCl_sMon).mp hclR),
    fun z hz => (noCopy_sMon_iff).mpr ((noCopy_sMon_iff).mp (hnR z hz))⟩

/-- **`D₁` on the right, sharp bound.** -/
theorem sharp_right_sD1 {Γ Δ T : List Formula} {a φ ψ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P : SDer true (φ :: T) []) (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sD1 (Δ := Δ) h1 hsub P))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P))) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sD1 (Δ := Δ) h1 hsub P) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hn
  have hnc : NoCopy a (SDer.sD1 (Δ := Δ) h1 hsub P) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sD1_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hroot h.symm)
  exact ⟨SDer.sD1 (Δ := Δ) h1' hsub' P, by simp [scrk_sD1],
    (satCl_sD1).mpr ((satCl_sD1).mp hclR),
    fun z hz => (noCopy_sD1_iff).mpr ((noCopy_sD1_iff).mp (hnR z hz))⟩

/-- **`D₂` on the right, sharp bound.** -/
theorem sharp_right_sD2 {Γ Δ T : List Formula} {a φ ψ θ χ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (h2 : Formula.ob θ χ ∈ a :: Γ)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ :=
    (satCl_cut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)).mp hcl
  obtain ⟨-, hnR⟩ :=
    (noCopyAll_cut_iff rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)).mp hn
  have hnc : NoCopy a (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3) :=
    (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sD2_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ :=
    mem_of_cons_of_ne h1 (fun h => hroot (Or.inl h.symm))
  have h2' : Formula.ob θ χ ∈ Γ :=
    mem_of_cons_of_ne h2 (fun h => hroot (Or.inr h.symm))
  exact ⟨SDer.sD2 (Δ := Δ) h1' h2' hsub' P1 P2 P3, by simp [scrk_sD2],
    (satCl_sD2).mpr ((satCl_sD2).mp hclR),
    fun z hz => (noCopy_sD2_iff).mpr ((noCopy_sD2_iff).mp (hnR z hz))⟩

/-- **The deletable both-essential row closes at the root.**  `DelCut L R` alone
suffices: the deletable side is a non-copying root (`RectLeft` / `RectRight`), and
at a both-essential row it cannot be a leaf (`Uses` fails at `ax`/`botL`), so it is
one of §1's ten shapes.  The reduct is the premise's rule re-fired at the cut's
conclusion, at the deletable premise's own cut rank. -/
theorem rowReduct_of_delCut {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hUL : Uses a L) (hUR : Uses a R) (haΓ : a ∉ Γ) (haΔ : a ∉ Δ)
    (hd : DelCut L R) : RowReduct S k Γ Δ := by
  have hSe : SatClS S (SDer.sCut rfl L R) := by
    rw [Subsingleton.elim hc rfl] at hS
    exact hS
  obtain ⟨hcl, hn⟩ := hSe
  rcases hd with ⟨hroot, hrect⟩ | ⟨hroot, hrect⟩
  · cases L with
    | ax hp hq =>
        simp only [Uses] at hUL
        exact absurd (hUL ▸ hp) haΓ
    | botL hb =>
        simp only [Uses] at hUL
        exact absurd (hUL ▸ hb) haΓ
    | sImpL hm hsub P1 P2 =>
        simp only [Uses] at hUL
        simp only [UsesRoot] at hroot
        simp only [RectLeft] at hrect
        rcases hUL with rfl | h | h
        · exact absurd rfl hroot
        · exact absurd h hrect.1
        · exact absurd h hrect.2
    | sImpR hm hsub P =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_left_sImpR hm hsub P R hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sFour hm hsub A =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_left_sFour hm hsub A R hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sT hm hsub B =>
        simp only [Uses] at hUL
        simp only [UsesRoot] at hroot
        simp only [RectLeft] at hrect
        rcases hUL with rfl | h
        · exact absurd rfl hroot
        · exact absurd h hrect
    | sMon h1 h2 hsub P1 P2 P3 =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_left_sMon h1 h2 hsub P1 P2 P3 R hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sD1 h1 hsub P =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_left_sD1 h1 hsub P R hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sD2 h1 h2 hsub P1 P2 P3 =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_left_sD2 h1 h2 hsub P1 P2 P3 R hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sCut hc' u v =>
        simp only [Uses] at hUL
        simp only [RectLeft] at hrect
        rcases hUL with h | h
        · exact absurd h hrect.1
        · exact absurd h hrect.2
  · cases R with
    | ax hp hq =>
        simp only [Uses] at hUR
        exact absurd (hUR ▸ hq) haΔ
    | botL hb =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_right_botL hb L hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sImpL hm hsub Q1 Q2 =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_right_sImpL hm hsub Q1 Q2 L hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sImpR hm hsub Q =>
        simp only [Uses] at hUR
        simp only [UsesRoot] at hroot
        simp only [RectRight] at hrect
        rcases hUR with rfl | h
        · exact absurd rfl hroot
        · exact absurd h hrect
    | sFour hm hsub A =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_right_sFour hm hsub A L hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sT hm hsub B =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_right_sT hm hsub B L hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sMon h1 h2 hsub P1 P2 P3 =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_right_sMon h1 h2 hsub P1 P2 P3 L hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sD1 h1 hsub P =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_right_sD1 h1 hsub P L hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sD2 h1 h2 hsub P1 P2 P3 =>
        obtain ⟨t', ht', hc', hn'⟩ := sharp_right_sD2 h1 h2 hsub P1 P2 P3 L hroot hcl hn
        exact ⟨t', by omega, hc', hn'⟩
    | sCut hc' u v =>
        simp only [Uses] at hUR
        simp only [RectRight] at hrect
        rcases hUR with h | h
        · exact absurd h hrect.1
        · exact absurd h hrect.2

/-! ## 2. The frontier with the deletable half removed -/

/-- **The non-deletable both-premises-essential frontier.**  `FrontierFailRows`
with the deletion hypothesis sharpened from `¬ (DelCut ∧ AllDel ∧ AllDel)` to
`¬ DelCut`: §1 shows the deleted half is a theorem at the row, so this is the
exact residual of the fail-rows frontier. -/
def FrontierEssRows (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      a ∉ Γ → a ∉ Δ → ¬ PrincipalPairImpBox a L R →
      ¬ ObligationRootPair Γ Δ a L R →
      ¬ CopyRowDisciplined S Γ Δ a L R →
      Uses a L → Uses a R → ¬ DelCut L R →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The reduced frontier implies the fail-rows frontier.**  The only extra
instances are the deletable ones, closed by §1's sharp root deletion. -/
theorem frontierFailRows_of_frontierEssRows (H : ∀ k, FrontierEssRows k) :
    ∀ k, FrontierFailRows k := by
  intro k S Γ Δ a hc L R hS hL hR hrank hnd haΓ haΔ hpp hob hcd hUL hUR
  by_cases hd : DelCut L R
  · exact rowReduct_of_delCut hc L R hS hL hR hUL hUR haΓ haΔ hd
  · exact H k S hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd

/-- **The fail-rows frontier implies the reduced frontier** (it has fewer
instances). -/
theorem frontierEssRows_of_frontierFailRows (H : ∀ k, FrontierFailRows k) :
    ∀ k, FrontierEssRows k := by
  intro k S Γ Δ a hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd
  exact H k S hc L R hS hL hR hrank (fun h => hd h.1) haΓ haΔ hpp hob hcd hUL hUR

/-- **The two frontiers are equivalent at every rank**: the fail-rows frontier
has no content outside the non-deletable both-essential rows. -/
theorem frontierEssRows_iff_frontierFailRows (k : Nat) :
    FrontierEssRows k ↔ FrontierFailRows k := by
  constructor
  · intro H S Γ Δ a hc L R hS hL hR hrank hnd haΓ haΔ hpp hob hcd hUL hUR
    by_cases hd : DelCut L R
    · exact rowReduct_of_delCut hc L R hS hL hR hUL hUR haΓ haΔ hd
    · exact H S hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd
  · intro H S Γ Δ a hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd
    exact H S hc L R hS hL hR hrank (fun h => hd h.1) haΓ haΔ hpp hob hcd hUL hUR

/-- **The exact reduction, sharpened**: the component-carrying rank step for all
ranks is equivalent to the non-deletable both-essential frontier. -/
theorem satClSStep_all_iff_frontierEssRows :
    (∀ k, SatClSStep k) ↔ (∀ k, FrontierEssRows k) := by
  rw [satClSStep_all_iff_frontierFailRows]
  exact ⟨frontierEssRows_of_frontierFailRows, frontierFailRows_of_frontierEssRows⟩

/-- The syntactic endform from the reduced frontier: every derivation carrying
the pair `SatClS S` has a cut-free `GbMDL` derivation. -/
theorem gderiv_of_frontierEssRows (H : ∀ k, FrontierEssRows k)
    {S : List Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatClS S t) :
    GDeriv Γ Δ :=
  gderiv_of_frontierFailRows (frontierFailRows_of_frontierEssRows H) t h

/-- The syntactic endform from the reduced frontier: every saturated derivation
has a cut-free `GbMDL` derivation. -/
theorem gderiv_cut_elimination_of_frontierEssRows (H : ∀ k, FrontierEssRows k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  gderiv_cut_elimination_of_frontierFailRows (frontierFailRows_of_frontierEssRows H) t h

/-! ## 3. The exact shape census of the residual -/

/-- The left premise's root-use shapes under `a ∉ Γ`: a root use of `a` at a left
premise is a right introduction of `a` — `→R` at `a`, `4` at `a`, or `Mon` with
`a` the right principal.  (At the other roots the principal lives in the left
context `Γ`, where `a` does not occur.) -/
def LeftRootShape (a : Formula) {Γ Δ : List Formula} (L : SDer true Γ (a :: Δ)) : Prop :=
  (∃ (Δ₁ : List Formula) (x y : Formula) (hm : Formula.imp x y ∈ a :: Δ)
      (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ) (Q : SDer true (x :: Γ) (y :: Δ₁)),
      L = SDer.sImpR hm hsub Q)
  ∨ (∃ (T : List Formula) (b : Formula) (hm : Formula.box b ∈ a :: Δ)
      (hsub : ∀ z ∈ T, z ∈ boxes Γ) (A : SDer true T [b]),
      L = SDer.sFour hm hsub A)
  ∨ (∃ (T : List Formula) (φ ψ θ χ : Formula) (h1 : Formula.ob φ ψ ∈ Γ)
      (h2 : Formula.ob θ χ ∈ a :: Δ) (hsub : ∀ z ∈ T, z ∈ boxes Γ)
      (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
      (P3 : SDer true (χ :: T) [ψ]),
      L = SDer.sMon h1 h2 hsub P1 P2 P3 ∧ a = Formula.ob θ χ)

/-- The right premise's root-use shapes under `a ∉ Δ`: `→L` at `a`, `T` at `a`,
`Mon` with `a` the left principal, `D₁` at `a`, `D₂` at `a`. -/
def RightRootShape (a : Formula) {Γ Δ : List Formula} (R : SDer true (a :: Γ) Δ) : Prop :=
  (∃ (T : List Formula) (x y : Formula) (hm : Formula.imp x y ∈ a :: Γ)
      (hsub : ∀ z ∈ T, z ∈ a :: Γ) (Q1 : SDer true T (x :: Δ))
      (Q2 : SDer true (y :: T) Δ),
      R = SDer.sImpL hm hsub Q1 Q2 ∧ a = Formula.imp x y)
  ∨ (∃ (T : List Formula) (b : Formula) (hm : Formula.box b ∈ a :: Γ)
      (hsub : ∀ z ∈ T, z ∈ a :: Γ) (B : SDer true (b :: T) Δ),
      R = SDer.sT hm hsub B ∧ a = Formula.box b)
  ∨ (∃ (T : List Formula) (φ ψ θ χ : Formula) (h1 : Formula.ob φ ψ ∈ a :: Γ)
      (h2 : Formula.ob θ χ ∈ Δ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
      (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
      (P3 : SDer true (χ :: T) [ψ]),
      R = SDer.sMon h1 h2 hsub P1 P2 P3 ∧ a = Formula.ob φ ψ)
  ∨ (∃ (T : List Formula) (φ ψ : Formula) (h1 : Formula.ob φ ψ ∈ a :: Γ)
      (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ)) (P : SDer true (φ :: T) []),
      R = SDer.sD1 (Δ := Δ) h1 hsub P ∧ a = Formula.ob φ ψ)
  ∨ (∃ (T : List Formula) (φ ψ θ χ : Formula) (h1 : Formula.ob φ ψ ∈ a :: Γ)
      (h2 : Formula.ob θ χ ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
      (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
      (P3 : SDer true (χ :: T) [ψ]),
      R = SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3 ∧
        (a = Formula.ob φ ψ ∨ a = Formula.ob θ χ))
  ∨ (∃ (hb : Formula.bot ∈ a :: Γ), R = SDer.botL hb ∧ a = Formula.bot)

/-- **The left root-use census.**  Under `a ∉ Γ`, a root use of `a` at the left
premise is one of the three right introductions. -/
theorem rootUse_left_shape {a : Formula} :
    ∀ {Γ Δ : List Formula} (L : SDer true Γ (a :: Δ)), UsesRoot a L → a ∉ Γ →
      LeftRootShape a L := by
  intro Γ Δ L
  cases L with
  | ax hp hq =>
      intro h haΓ
      simp only [UsesRoot] at h
      exact absurd (h ▸ hp) haΓ
  | botL hb =>
      intro h haΓ
      simp only [UsesRoot] at h
      exact absurd (h ▸ hb) haΓ
  | sImpL hm hsub P1 P2 =>
      intro h haΓ
      simp only [UsesRoot] at h
      exact absurd (h ▸ hm) haΓ
  | sImpR hm hsub P => intro _ _; exact Or.inl ⟨_, _, _, hm, hsub, P, rfl⟩
  | sFour hm hsub A => intro _ _; exact Or.inr (Or.inl ⟨_, _, hm, hsub, A, rfl⟩)
  | sT hm hsub B =>
      intro h haΓ
      simp only [UsesRoot] at h
      exact absurd (h ▸ hm) haΓ
  | sMon h1 h2 hsub P1 P2 P3 =>
      intro h haΓ
      simp only [UsesRoot] at h
      rcases h with h | h
      · exact absurd (h ▸ h1) haΓ
      · exact Or.inr (Or.inr ⟨_, _, _, _, _, h1, h2, hsub, P1, P2, P3, rfl, h⟩)
  | sD1 h1 hsub P =>
      intro h haΓ
      simp only [UsesRoot] at h
      exact absurd (h ▸ h1) haΓ
  | sD2 h1 h2 hsub P1 P2 P3 =>
      intro h haΓ
      simp only [UsesRoot] at h
      rcases h with h | h
      · exact absurd (h ▸ h1) haΓ
      · exact absurd (h ▸ h2) haΓ
  | sCut hc u v =>
      intro h _
      exact h.elim

/-- **The right root-use census.**  Under `a ∉ Δ`, a root use of `a` at the
right premise is one of the five left introductions together with the `⊥L` leaf
(at which `a = ⊥` is possible with the witness in the left context). -/
theorem rootUse_right_shape {a : Formula} :
    ∀ {Γ Δ : List Formula} (R : SDer true (a :: Γ) Δ), UsesRoot a R → a ∉ Δ →
      RightRootShape a R := by
  intro Γ Δ R
  cases R with
  | ax hp hq =>
      intro h haΔ
      simp only [UsesRoot] at h
      exact absurd (h ▸ hq) haΔ
  | botL hb =>
      intro h _
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hb, rfl, h⟩))))
  | sImpL hm hsub Q1 Q2 =>
      intro h _
      exact Or.inl ⟨_, _, _, hm, hsub, Q1, Q2, rfl, h⟩
  | sImpR hm hsub Q =>
      intro h haΔ
      simp only [UsesRoot] at h
      exact absurd (h ▸ hm) haΔ
  | sFour hm hsub A =>
      intro h haΔ
      simp only [UsesRoot] at h
      exact absurd (h ▸ hm) haΔ
  | sT hm hsub B =>
      intro h _
      exact Or.inr (Or.inl ⟨_, _, hm, hsub, B, rfl, h⟩)
  | sMon h1 h2 hsub P1 P2 P3 =>
      intro h haΔ
      simp only [UsesRoot] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, h1, h2, hsub, P1, P2, P3, rfl, h⟩))
      · exact absurd (h ▸ h2) haΔ
  | sD1 h1 hsub P =>
      intro h _
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, h1, hsub, P, rfl, h⟩)))
  | sD2 h1 h2 hsub P1 P2 P3 =>
      intro h _
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, _, _, _, h1, h2, hsub, P1, P2, P3, rfl, h⟩))))
  | sCut hc u v =>
      intro h _
      exact h.elim

/-- **Both premises root-using `a` is not a residual shape.**  At `a ∉ Γ`,
`a ∉ Δ`, a two-sided root use forces the principal pair (at `a` an implication
or a box) or an obligation-root pair (at `a` an obligation), both closed
unconditionally elsewhere. -/
theorem both_rootUse_imp_pair {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hRL : UsesRoot a L) (hRR : UsesRoot a R) (haΓ : a ∉ Γ) (haΔ : a ∉ Δ) :
    PrincipalPairImpBox a L R ∨ ObligationRootPair Γ Δ a L R := by
  rcases rootUse_left_shape L hRL haΓ with
    ⟨Δ₁, x, y, hm, hsub, Q, rfl⟩
    | ⟨T, b, hm, hsub, A, rfl⟩
    | ⟨T, φ, ψ, θ, χ, h1, h2, hsub, P1, P2, P3, rfl, haL⟩
  · exact Or.inl ⟨hRL, hRR, Or.inl ⟨x, y, hRL⟩⟩
  · exact Or.inl ⟨hRL, hRR, Or.inr ⟨b, hRL⟩⟩
  · rcases rootUse_right_shape R hRR haΔ with
      ⟨T', x, y, hm, hsub, Q1, Q2, rfl, haR⟩
      | ⟨T', b, hm, hsub, B, rfl, haR⟩
      | ⟨T', φ₁, ψ₁, θ', χ', h1R, h2R, hsubR, R1, R2, R3, rfl, haR⟩
      | ⟨T', φ₁, ψ₁, h1R, hsubR, R1, rfl, haR⟩
      | ⟨T', φ₂, ψ₂, θ₂, χ₂, h1R, h2R, hsubR, R1, R2, R3, rfl, haR⟩
      | ⟨hb, rfl, haR⟩
    · exact absurd (haR.symm.trans haL) (by intro hh; cases hh)
    · exact absurd (haR.symm.trans haL) (by intro hh; cases hh)
    · exact Or.inr (Or.inl ⟨φ, ψ, θ, χ, φ₁, ψ₁, θ', χ', T, T',
        haL, haR.symm, h1, h2, hsub, P1, P2, P3, h1R, h2R, hsubR, R1, R2, R3, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨φ, ψ, θ, χ, φ₁, ψ₁, T, T',
        haL, h1, h2, hsub, P1, P2, P3, h1R, hsubR, R1, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨φ, ψ, θ, χ, φ₂, ψ₂, θ₂, χ₂, T, T',
        haL, h1, h2, hsub, P1, P2, P3, h1R, h2R, hsubR, R1, R2, R3, rfl, rfl⟩))
    · exact absurd (haR.symm.trans haL) (by intro hh; cases hh)

/-- The left nested-cut shape, without the sibling closure. -/
def NestedLeftShape (a : Formula) {Γ Δ : List Formula} (L : SDer true Γ (a :: Δ)) : Prop :=
  ∃ (b : Formula) (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ)),
    L = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v)

/-- The right nested-cut shape, without the sibling closure. -/
def NestedRightShape (a : Formula) {Γ Δ : List Formula} (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (b : Formula) (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ),
    R = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v)

/-- The left nested row with the sibling closure **failing** — the exact
`¬ CopyRowDisciplined` content at the nested shape. -/
def NestedLeftRowNoSibling (a : Formula) {Γ Δ : List Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (b : Formula) (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ)),
    L = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v) ∧ ¬ NoCopyAll (sub b) R

/-- The right nested row with the sibling closure **failing**. -/
def NestedRightRowNoSibling (a : Formula) {Γ Δ : List Formula}
    (R : SDer true (a :: Γ) Δ) (L : SDer true Γ (a :: Δ)) : Prop :=
  ∃ (b : Formula) (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ),
    R = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v) ∧ ¬ NoCopyAll (sub b) L

/-- The matrix complement at the left premise, in the shapes of §3. -/
theorem refireLeft_or_nestedLeftShape {a : Formula} :
    ∀ {Γ Δ : List Formula} (L : SDer true Γ (a :: Δ)), ¬ RectLeft a L →
      RefireLeft a L ∨ NestedLeftShape a L := by
  intro Γ Δ L h
  rcases leftCopyRow_census L h with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

/-- The matrix complement at the right premise, in the shapes of §3. -/
theorem refireRight_or_nestedRightShape {a : Formula} :
    ∀ {Γ Δ : List Formula} (R : SDer true (a :: Γ) Δ), ¬ RectRight a R →
      RefireRight a R ∨ NestedRightShape a R := by
  intro Γ Δ R h
  rcases rightCopyRow_census R h with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- `¬ DelCut` splits: the left side is not `(¬ UsesRoot, RectLeft)`. -/
theorem notDelCut_left {Γ Δ : List Formula} {a : Formula}
    {L : SDer true Γ (a :: Δ)} {R : SDer true (a :: Γ) Δ} (hd : ¬ DelCut L R) :
    ¬ (¬ UsesRoot a L ∧ RectLeft a L) :=
  fun h => hd (Or.inl h)

/-- `¬ DelCut` splits: the right side is not `(¬ UsesRoot, RectRight)`. -/
theorem notDelCut_right {Γ Δ : List Formula} {a : Formula}
    {L : SDer true Γ (a :: Δ)} {R : SDer true (a :: Γ) Δ} (hd : ¬ DelCut L R) :
    ¬ (¬ UsesRoot a R ∧ RectRight a R) :=
  fun h => hd (Or.inr h)

/-- **The left census at a non-deletable row**: the left premise is a live-use
copying row or a root use. -/
theorem notDelCut_census_left {Γ Δ : List Formula} {a : Formula}
    {L : SDer true Γ (a :: Δ)} {R : SDer true (a :: Γ) Δ} (hd : ¬ DelCut L R) :
    RefireLeft a L ∨ NestedLeftShape a L ∨ UsesRoot a L := by
  by_cases hroot : UsesRoot a L
  · exact Or.inr (Or.inr hroot)
  · by_cases hrect : RectLeft a L
    · exact absurd ⟨hroot, hrect⟩ (notDelCut_left hd)
    · rcases refireLeft_or_nestedLeftShape L hrect with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- **The right census at a non-deletable row**: the right premise is a live-use
copying row or a root use. -/
theorem notDelCut_census_right {Γ Δ : List Formula} {a : Formula}
    {L : SDer true Γ (a :: Δ)} {R : SDer true (a :: Γ) Δ} (hd : ¬ DelCut L R) :
    RefireRight a R ∨ NestedRightShape a R ∨ UsesRoot a R := by
  by_cases hroot : UsesRoot a R
  · exact Or.inr (Or.inr hroot)
  · by_cases hrect : RectRight a R
    · exact absurd ⟨hroot, hrect⟩ (notDelCut_right hd)
    · rcases refireRight_or_nestedRightShape R hrect with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

/-- A left nested shape at a row outside the disciplined class has its sibling
closure failing. -/
theorem nestedLeftRowNoSibling_of_shape {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} {L : SDer true Γ (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (h : NestedLeftShape a L) (hcd : ¬ CopyRowDisciplined S Γ Δ a L R) :
    NestedLeftRowNoSibling a L R := by
  obtain ⟨b, hc, u, v, rfl, huse⟩ := h
  refine ⟨b, hc, u, v, rfl, huse, ?_⟩
  intro hB
  exact hcd (Or.inr (Or.inr (Or.inl ⟨b, hc, u, v, rfl, huse, hB⟩)))

/-- A right nested shape at a row outside the disciplined class has its sibling
closure failing. -/
theorem nestedRightRowNoSibling_of_shape {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} {L : SDer true Γ (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (h : NestedRightShape a R) (hcd : ¬ CopyRowDisciplined S Γ Δ a L R) :
    NestedRightRowNoSibling a R L := by
  obtain ⟨b, hc, u, v, rfl, huse⟩ := h
  refine ⟨b, hc, u, v, rfl, huse, ?_⟩
  intro hB
  exact hcd (Or.inr (Or.inr (Or.inr ⟨b, hc, u, v, rfl, huse, hB⟩)))

/-- **The exact residual census.**  Every non-deletable both-premises-essential
row is one of: a left live-use re-fire with the tail discipline failing, a left
nested row with the sibling closure failing, a right live-use re-fire with
`¬ Avoid S Δ`, or a right nested row with the failing sibling.  The two
two-sided root-use combinations are excluded (`both_rootUse_imp_pair`). -/
theorem essRows_census {S : List Formula} {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (haΓ : a ∉ Γ) (haΔ : a ∉ Δ)
    (hpp : ¬ PrincipalPairImpBox a L R) (hob : ¬ ObligationRootPair Γ Δ a L R)
    (hcd : ¬ CopyRowDisciplined S Γ Δ a L R) (hd : ¬ DelCut L R) :
    (RefireLeft a L ∧ ¬ Avoid S Γ) ∨ NestedLeftRowNoSibling a L R
      ∨ (RefireRight a R ∧ ¬ Avoid S Δ) ∨ NestedRightRowNoSibling a R L := by
  rcases notDelCut_census_left hd with hLref | hLnest | hLroot
  · exact Or.inl ⟨hLref, fun hav => hcd (Or.inl ⟨hLref, hav⟩)⟩
  · exact Or.inr (Or.inl (nestedLeftRowNoSibling_of_shape hLnest hcd))
  · rcases notDelCut_census_right hd with hRref | hRnest | hRroot
    · exact Or.inr (Or.inr (Or.inl
        ⟨hRref, fun hav => hcd (Or.inr (Or.inl ⟨hRref, hav⟩))⟩))
    · exact Or.inr (Or.inr (Or.inr (nestedRightRowNoSibling_of_shape hRnest hcd)))
    · exact absurd (both_rootUse_imp_pair L R hLroot hRroot haΓ haΔ)
        (fun h => h.elim hpp hob)

/-! ## 4. The rank obstruction and the one-step relaxation -/

/-- **The one-step relaxation is automatic.**  At every row the cut node itself
is a reduct of cut rank at most `k + 1` carrying the pair — no construction is
needed.  So the frontier's content is exactly the *one-rank* descent, not the
existence of a `SatClS` derivation. -/
theorem rowReductSucc_of_rowData {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) : RowReductSucc S k Γ Δ :=
  ⟨SDer.sCut hc L R, by rw [scrk_sCut]; omega, hS⟩

/-- **Any re-cut on `a` pays exactly the successor rank.**  A cut on `a` between
two premises of cut rank `≤ k` has cut rank exactly `k + 1`, so no construction
that re-fires the cut on `a` can land at the row's own rank. -/
theorem recut_rank_succ {k : Nat} {Γ Δ : List Formula} {a : Formula}
    {U : SDer true Γ (a :: Δ)} {V : SDer true (a :: Γ) Δ}
    (hU : scrk U ≤ k) (hV : scrk V ≤ k) (hr : rank a = k + 1) :
    scrk (SDer.sCut rfl U V) = k + 1 :=
  copyRow_cut_rank_succ hU hV hr

/-- The same, as a non-membership: a re-cut on `a` is never a row reduct at the
row's rank. -/
theorem recut_not_rowReduct {k : Nat} {Γ Δ : List Formula} {a : Formula}
    {U : SDer true Γ (a :: Δ)} {V : SDer true (a :: Γ) Δ}
    (hU : scrk U ≤ k) (hV : scrk V ≤ k) (hr : rank a = k + 1) :
    ¬ scrk (SDer.sCut rfl U V) ≤ k := by
  rw [recut_rank_succ hU hV hr]
  omega

/-! ## 5. The disjoint-universe escape -/

/-- **The row closes when the component avoids the conclusion's universe.**  The
disjoint-universe fragment is settled outright by
`GbMDLEndgame.residualCut_of_avoid_univ`: no shape analysis, no discipline. -/
theorem rowReduct_of_avoid_univ {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    RowReduct S k Γ Δ :=
  residualCut_of_avoid_univ hc L R hS havoid

/-- **A failing frontier instance meets the conclusion's universe.**  If the row
has no reduct at rank `k`, some component formula occurs in `univ Γ Δ`.  So the
residual is confined to `∃ c ∈ S, c ∈ univ Γ Δ`. -/
theorem essRows_residual_meets_univ {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (h : ¬ RowReduct S k Γ Δ) :
    ∃ c, c ∈ S ∧ c ∈ univ Γ Δ := by
  exact Classical.byContradiction (fun hne =>
    h (rowReduct_of_avoid_univ hc L R hS (fun c hcS hcu => hne ⟨c, hcS, hcu⟩)))

/-! ## 6. The inhabited instance, placed exactly -/

/-- The second `→L` premise root-uses the cut formula `essA`. -/
theorem ess_uses_a_P2 : Uses essA essP2 := Or.inl rfl

/-- **The witness's left premise is a live-use `→L` re-fire.** -/
theorem ess_refireLeft : RefireLeft essA essL :=
  Or.inl ⟨essT, Formula.atom 2, Formula.atom 2, ess_z_mem_Γ, ess_sub, essP1, essP2, rfl,
    Or.inr ess_uses_a_P2⟩

/-- **The canonical commutant of the witness is not saturated.**  The component
`essZ` meets the cut's left context `essΓ`, so the re-fired `→L` at the merged
tail `essT ++ essΓ` copies it: the disciplined route is dead at the witness. -/
theorem ess_commutant_not_saturated :
    ¬ NoCopyAll essS (leftImpLComm ess_z_mem_Γ ess_sub essP1 essP2 essR) :=
  leftImpL_commutation_obstructed (z := essZ) ess_z_mem_Γ ess_sub essP1 essP2 essR
    (by simp [essS]) (by simp [essΓ])

/-- The witness satisfies the census's first disjunct. -/
theorem ess_census_first :
    RefireLeft essA essL ∧ ¬ Avoid essS essΓ :=
  ⟨ess_refireLeft, ess_discipline_fails⟩

/-- **The witness placed in the residual census.**  `essRows_census` applies to
the witness and yields one of §3's four residual shapes; the first one holds. -/
theorem ess_census :
    (RefireLeft essA essL ∧ ¬ Avoid essS essΓ) ∨ NestedLeftRowNoSibling essA essL essR
      ∨ (RefireRight essA essR ∧ ¬ Avoid essS essΔ)
      ∨ NestedRightRowNoSibling essA essR essL :=
  essRows_census essL essR ess_a_not_mem_Γ ess_a_not_mem_Δ ess_not_principalPair
    ess_not_obligationRootPair ess_not_copyRowDisciplined ess_not_delCut

/-- **Every named route fails at the witness.**  Both premises use the cut
formula (so the passive erasure is unavailable), the discipline fails, the
canonical commutant is not saturated, the row is outside the principal pair, the
deletion class and the disciplined class, and any re-cut on `essA` lands at rank
exactly `0 + 1`. -/
theorem ess_routes_fail :
    Uses essA essL ∧ Uses essA essR ∧
      ¬ (¬ Uses essA essL ∨ ¬ Uses essA essR) ∧
      ¬ Avoid essS essΓ ∧
      ¬ NoCopyAll essS (leftImpLComm ess_z_mem_Γ ess_sub essP1 essP2 essR) ∧
      ¬ PrincipalPairImpBox essA essL essR ∧
      ¬ DelCut essL essR ∧
      ¬ CopyRowDisciplined essS essΓ essΔ essA essL essR ∧
      (∀ (U : SDer true essΓ (essA :: essΔ)) (V : SDer true (essA :: essΓ) essΔ),
        scrk U ≤ 0 → scrk V ≤ 0 → ¬ scrk (SDer.sCut rfl U V) ≤ 0) :=
  ⟨ess_uses_a_L, ess_uses_a_R,
    fun h => h.elim (fun h => h ess_uses_a_L) (fun h => h ess_uses_a_R),
    ess_discipline_fails, ess_commutant_not_saturated, ess_not_principalPair,
    ess_not_delCut, ess_not_copyRowDisciplined,
    fun U V hU hV => recut_not_rowReduct hU hV ess_rank⟩

/-- **The reduced frontier's antecedent list is inhabited at the witness**, and
the row has a reduct.  Every hypothesis of `FrontierEssRows 0` holds at the
witness data (with `¬ DelCut` in place of the fail-rows deletion triple), so the
reduced frontier is non-vacuous. -/
theorem ess_frontierEss_antecedents :
    essA ∉ essΓ ∧ essA ∉ essΔ ∧ ¬ PrincipalPairImpBox essA essL essR ∧
      ¬ ObligationRootPair essΓ essΔ essA essL essR ∧
      ¬ CopyRowDisciplined essS essΓ essΔ essA essL essR ∧
      Uses essA essL ∧ Uses essA essR ∧ SatClS essS essCut ∧
      scrk essL ≤ 0 ∧ scrk essR ≤ 0 ∧ rank essA = 0 + 1 ∧
      ¬ DelCut essL essR ∧ RowReduct essS 0 essΓ essΔ :=
  ⟨ess_a_not_mem_Γ, ess_a_not_mem_Δ, ess_not_principalPair, ess_not_obligationRootPair,
    ess_not_copyRowDisciplined, ess_uses_a_L, ess_uses_a_R, ess_satClS, ess_scrk_L,
    ess_scrk_R, ess_rank, ess_not_delCut, ess_rowReduct⟩

/-- **The verdict at the inhabited instance.**  The witness is a non-deletable
both-premises-essential row (a §3 residual instance), every named construction
fails at it, and yet it has a reduct.  So the residual class is inhabited and
*not refuted*: what is missing is a uniform reduct at the census shapes. -/
theorem ess_verdict :
    Uses essA essL ∧ Uses essA essR ∧ ¬ DelCut essL essR ∧
      ¬ Avoid essS essΓ ∧ RefireLeft essA essL ∧ UsesRoot essA essR ∧
      (¬ NoCopyAll essS (leftImpLComm ess_z_mem_Γ ess_sub essP1 essP2 essR)) ∧
      SatClS essS essCut ∧ rank essA = 0 + 1 ∧
      (∀ (U : SDer true essΓ (essA :: essΔ)) (V : SDer true (essA :: essΓ) essΔ),
        scrk U ≤ 0 → scrk V ≤ 0 → ¬ scrk (SDer.sCut rfl U V) ≤ 0) ∧
      RowReduct essS 0 essΓ essΔ :=
  ⟨ess_uses_a_L, ess_uses_a_R, ess_not_delCut, ess_discipline_fails, ess_refireLeft,
    ess_rootUse_R, ess_commutant_not_saturated, ess_satClS, ess_rank,
    fun U V hU hV => recut_not_rowReduct hU hV ess_rank, ess_rowReduct⟩

/-- **The census-restricted frontier.**  The frontier statement taken only on the
four residual shapes of §3: a live-use re-fire with its discipline failing on
either side, or a nested row with its sibling closure failing. -/
def FrontierCensusRows (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      a ∉ Γ → a ∉ Δ → ¬ PrincipalPairImpBox a L R →
      ¬ ObligationRootPair Γ Δ a L R →
      ¬ CopyRowDisciplined S Γ Δ a L R →
      Uses a L → Uses a R → ¬ DelCut L R →
      ((RefireLeft a L ∧ ¬ Avoid S Γ) ∨ NestedLeftRowNoSibling a L R
        ∨ (RefireRight a R ∧ ¬ Avoid S Δ) ∨ NestedRightRowNoSibling a R L) →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The reduced frontier is exactly its census restriction.**  Every
`FrontierEssRows` instance satisfies the §3 census (`essRows_census`), so the
frontier is equivalent to the statement taken only on the four residual shapes. -/
theorem frontierEssRows_iff_censusRows (k : Nat) :
    FrontierEssRows k ↔ FrontierCensusRows k := by
  constructor
  · intro H S Γ Δ a hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd _
    exact H S hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd
  · intro H S Γ Δ a hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd
    exact H S hc L R hS hL hR hrank haΓ haΔ hpp hob hcd hUL hUR hd
      (essRows_census L R haΓ haΔ hpp hob hcd hd)

/-- **The rank step is equivalent to the census-restricted frontier.** -/
theorem satClSStep_all_iff_frontierCensusRows :
    (∀ k, SatClSStep k) ↔ (∀ k, FrontierCensusRows k) := by
  rw [satClSStep_all_iff_frontierEssRows]
  exact ⟨fun H k => (frontierEssRows_iff_censusRows k).mp (H k),
    fun H k => (frontierEssRows_iff_censusRows k).mpr (H k)⟩

/-- **At least one premise is a live-use copying row.**  A non-deletable
both-premises-essential row has a live-use copying premise: the two-sided
root-use case is excluded by `both_rootUse_imp_pair`. -/
theorem essRows_liveUse_exists {S : List Formula} {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (haΓ : a ∉ Γ) (haΔ : a ∉ Δ)
    (hpp : ¬ PrincipalPairImpBox a L R) (hob : ¬ ObligationRootPair Γ Δ a L R)
    (hcd : ¬ CopyRowDisciplined S Γ Δ a L R) (hd : ¬ DelCut L R) :
    RefireLeft a L ∨ NestedLeftShape a L ∨ RefireRight a R ∨ NestedRightShape a R := by
  rcases essRows_census L R haΓ haΔ hpp hob hcd hd with
    ⟨h, -⟩ | ⟨b, hc, u, v, rfl, huse, -⟩ | ⟨h, -⟩ | ⟨b, hc, u, v, rfl, huse, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨b, hc, u, v, rfl, huse⟩)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨b, hc, u, v, rfl, huse⟩))

end Scripture.Vedic.GbMDLEssRows
