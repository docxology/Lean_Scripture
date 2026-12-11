import Scripture.Vedic.GbMDLResidualRoot
import Scripture.Vedic.GbMDLInnermost

/-!
# Layer 3 — GbMDL: the escape fold at the root-use `→R` row

`GbMDLResidualRoot` isolates the root-use `→R` row of the residual and states its
`→R` root as the fold `ImpRFold S k Γ Δ z w` at an *escape* principal
`z → w ∈ Δ`: a derivation `z :: Γ ⊢ w :: Δ₁'` of the trimmed premise at cut rank
`≤ k`, with `Δ₁' ⊆ Δ` avoiding the component.  Its rank-`k + 1` half is
`impRFold_succ_of_escape` (cut the two weakened premises on `a`), and the module
diagnoses the gap as "exactly one rank step plus the `S`-avoiding tail".

This module re-opens that diagnosis with the erasure lemma of `GbMDLCbB`, and the
diagnosis turns out to be wrong about *where* the gap is.

## What is proved

### §1. The rank excess is created by the cut, and cannot be weakened away

* `escapeCut_scrk_eq` — with premises of cut rank `≤ k` and `rank a = k + 1`,
  the cut on `a` has cut rank **exactly** `k + 1`;
* `escapeCut_mono_scrk_eq` — every weakening of it has cut rank exactly `k + 1`
  as well.

So no derivation produced by `escapeReduct_at_succ`/`escapeReduct_cut` — which
are weakenings of such a cut — can ever be a rank-`k` fold: the rank excess is
*created* by the very step that derives the fold's sequent.  What the earlier
modules read as "the fold is one rank step away" is, at this shape, "the fold
cannot be obtained by weakening a cut on the cut formula": the rank is a lower
bound on any such derivation, not an increment that one could pay down.

### §2. The erasure descent closes the fold at the *same* rank

The fold's sequent is the erasure of the `→R` premise across the cut formula:
the premise is `R' : z :: a :: Γ ⊢ w :: Δ'` and the fold wants
`z :: Γ ⊢ w :: Δ'`.  `GbMDLCbB.erase_left` performs exactly this trim — keeping
the cut rank **and** every `NoCopy` obligation — whenever the erased formula is
passive and never sits in an explicit tail.  At the root-use row both fail only
on the premise's *essential* use of `a`:

* `mem_swap_cons` — `z :: a :: Γ` and `a :: z :: Γ` have the same members, so
  the premise can be congruenced to put `a` at the head;
* `impRFold_of_notUses` — **the descent**: at the `→R` root at an escape
  principal, if `¬ Uses a R'`, then `ImpRFold S k Γ Δ z w` holds at rank `k`,
  *at the same rank as the row*, with the premise's own tail `Δ'` and no cut.
  The proof consumes only `SatClS S (sCut L R)` (for `SatCl R'`, `NoCopy a R'`
  and the tail avoidance) and `scrk R ≤ k`; it does **not** consume the rank
  equation `rank a = k + 1`, the non-deletion hypothesis, or `scrk L ≤ k`;
* `rowReduct_of_impR_passive` — the row's reduct at that shape, directly;
* `impRFold_mono` — the fold is monotone in the rank bound (an *upper* bound);
* `impRFold_succ_of_notUses` — hence the passive case also gives the rank-`k + 1`
  fold, so `impRFold_succ_of_escape` is subsumed there: the `S`-avoiding tail of
  the whole `Δ` is not needed when the premise can be trimmed.

The rank index is an upper bound, so there is nothing to descend *to*: a fold at
a smaller rank is stronger, a fold at `k + 1` gives nothing at `k`.  The
well-founded measure of the earlier plan (cut rank) is therefore unusable, and
its sub-derivation form is unavailable too because the trimmed premise is not a
sub-derivation of the parent.

### §3. What the escape cut really is: the row at a grown left context

* `impRFold_of_rowReduct_grown` — a `RowReduct S k (z :: Γ) Δ` at the **grown**
  left context `z :: Γ` (the escape cut's own conclusion context) yields
  `ImpRFold S k Γ Δ z w` by right-weakening with `w` and the tail `Δ` itself,
  provided `Δ` avoids `S`.

Together with §1 this pins the shape of the descent: eliminating the escape cut
replaces the row instance at `Γ` by a row instance at `z :: Γ` — the left context
*strictly grows*, the cut formula and the rank are unchanged.  No measure
derived from the context, the derivation or the rank decreases along that step.

### §4. The leaf escape classes give the fold at **every** rank

* `impRFold_bot_imp` — the fold at `⊥ → ⊥` exists at every `k` (premise `⊥L`);
* `impRFold_selfImp` — the fold at `p → p` exists at every `k` when `atom p ∈ Γ`
  (premise `ax`);
* `impRFold_of_escape_eq_top`, `impRFold_of_escape_eq_selfImp` — the same at an
  escape principal of either shape.

These strengthen `escapePremise_of_top_mem`/`escapePremise_of_selfImp_mem` from a
reduct of the row to the fold itself, hence to the row's `HimpR` obligation.

### §5. The exact residual: the deep-use fold, and the composed row

* `DeepUseFold` — the only remaining shape of the `→R` root: the same data as
  `rootImpRRow_of_folds`' `HimpR` obligation, restricted to `Uses a R'`;
* `impRFold_of_deepUse` — `DeepUseFold` discharges that whole obligation, the
  passive part by §2 and the essential part by hypothesis;
* `rootImpRRow_of_cutFold_impL_deepUse` — **the reduced row**: `RootImpRRow`
  follows from `DeepUseFold`, the `Cut`-root fold `CutFold` and the direct reduct
  at the `→L`-at-the-cut-formula root.  The escape fold is no longer an
  independent obligation: only its deep-use shape is.

### §6. The deep-use shape is inhabited, and the row closes there

The instance `instΓ = [atom 2]`, `instΔ = [atom 0 → atom 2, atom 1 → atom 1]`,
`a = atom 1 → atom 2`, `R = →R` at the escape principal `atom 0 → atom 2` over
`R' = →L` **at `a`**:

* `inst_satClS`, `inst_scrk_L`, `inst_scrk_R`, `inst_rank`, `inst_not_del` — the
  full row hypothesis list holds;
* `inst_deepUse` — `Uses a R'`: the premise uses the cut formula essentially, so
  §2's erasure does not apply at this instance;
* `inst_impRFold` — the fold nevertheless exists (at rank `0`, by `ax`), so the
  deep-use shape is not refuted;
* `inst_rowReduct` — the row's reduct exists (`→R` at `atom 0 → atom 2` over
  `ax`), so the row is not refuted either;
* `inst_row_instance` — the conjunction of all of the above.

## What remains, exactly

Build-ordered.  The `→R` escape fold at rank `k` is **no longer open** as a
separate shape: it is a theorem whenever the premise is passive (§2) and at both
leaf escape classes at every rank (§4).  What replaces it is strictly narrower.

1. **`DeepUseFold` — the essential-use case at the `→R` root.**  The premise
   `R' : z :: a :: Γ ⊢ w :: Δ'` essentially uses `a` (`Uses a R'`), so the trim
   across `a` is not available (`erase_left` needs passivity at the head, and the
   congruence `z :: a :: Γ ≃ a :: z :: Γ` only moves `a`, it does not remove its
   use).  §6's instance inhabits this case with every row hypothesis and with the
   fold and the row reduct present, so the case is neither vacuous nor refuted.
   The open question is exactly: *does every inhabited instance of this shape
   admit the fold at rank `k`?*  No counterexample is exhibited here, and no
   general proof either.  Note the rank equation is not the blocker: §2 proves
   the fold at the **same** rank `k` in the passive case, so any failure must be
   traced to the essential use, not to the rank step.
2. **`CutFold` at the `Cut` root remains open.**  Nothing here changes it: the
   folded premises must carry the subformula closure of the re-fired cut
   formula, which `R`'s premises — being different derivations — cannot supply.
   `rootImpRRow_of_cutFold_impL_deepUse` keeps it as an explicit hypothesis.
3. **The `→L`-at-the-cut-formula root still needs a direct reduct.**  A `→L`
   node at `Γ ⊢ Δ` with principal `a` forces `a ∈ Γ`
   (`mem_left_of_sImpL_principal`), so no re-firing exists unless `a ∈ Γ`, which
   `rowReduct_of_mem_left` closes; below that, the classic principal reduction
   needs the merged contexts that the shared-context cut cannot supply.
4. **No row counterexample and no row closure.**  §6's instance closes the row,
   and it is a legitimate row instance, so nothing here refutes `RootImpRRow`;
   conversely the row is not proved.  What has changed relative to
   `GbMDLResidualRoot`: the `→R` root's "one rank step" is refuted as a
   diagnosis (§1, §2), the passive shape of that root is a theorem at the row's
   own rank (§2), the leaf escape classes give the fold at every rank (§4), and
   the single remaining `→R` obligation is the deep-use fold, composed in §5.

**Frontier sentence.**  `ResidualCut`'s root-use `→R` row is open exactly at
`DeepUseFold` (an escape principal `z → w ∈ Δ` whose `→R` premise essentially
uses the cut formula `a`), at `CutFold` (the `Cut` root), and at a direct reduct
for the `→L`-at-`a` root; the passive escape shape is closed at rank `k` by
erasure, the leaf escape classes (`⊥ → ⊥`, `p → p` with `atom p ∈ Γ`) give the
fold at every rank, the fold at the parent's principal is always available
(`impRFold_self`), the closed-conclusion case, both contraction cases, and every
other root of the right premise are kernel-checked theorems, and the escape
construction itself is rank-inadequate by a lower bound (`escapeCut_scrk_eq`).

## Build order

1. §1's `escapeCut_scrk_eq`, then `escapeCut_mono_scrk_eq`.
2. §2's `mem_swap_cons`, `impRFold_of_notUses`, its row corollary, and the rank
   monotonicity corollaries.
3. §3's grown-context correspondence.
4. §4's two leaf folds and their escape-principal forms.
5. §5's `DeepUseFold`, the obligation discharge, and the composed row.
6. §6's instance, in the order `SatCl`, the two rank bounds, the rank equation,
   non-deletion, deep use, the fold, the row reduct.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Quot.sound, Classical.choice]`; `Classical.choice`
enters only through the `Uses` case split in §5 (`by_cases` on an undecidable
structural predicate), and §1–§4 and §6 use at most `[propext, Quot.sound]`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLEscapeFold

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLResidualRoot

/-! ## 1. The rank excess is created by the cut -/

/-- **The escape cut is a maximal-rank cut.**  With premises of cut rank at most
`k` and `rank a = k + 1`, the cut on `a` has cut rank exactly `k + 1`: the cut
node is the unique source of the excess. -/
theorem escapeCut_scrk_eq {k : Nat} {Γ Δ : List Formula} {a z : Formula}
    {u : SDer true (z :: Γ) (a :: Δ)} {v : SDer true (a :: z :: Γ) Δ}
    (hu : scrk u ≤ k) (hv : scrk v ≤ k) (hrank : rank a = k + 1) :
    scrk (SDer.sCut rfl u v) = k + 1 := by
  rw [scrk_sCut]
  omega

/-- **Weakening cannot remove the excess.**  Every weakening of the escape cut
has cut rank exactly `k + 1`, so no derivation obtained from
`escapeReduct_at_succ`/`escapeReduct_cut` — both are weakenings of such a cut —
can satisfy the fold's `scrk ≤ k`. -/
theorem escapeCut_mono_scrk_eq {k : Nat} {Γ Δ Γ' Δ' : List Formula} {a z : Formula}
    {u : SDer true (z :: Γ) (a :: Δ)} {v : SDer true (a :: z :: Γ) Δ}
    (hu : scrk u ≤ k) (hv : scrk v ≤ k) (hrank : rank a = k + 1)
    (hΓ : ∀ x ∈ z :: Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    scrk (SDer.mono (SDer.sCut rfl u v) hΓ hΔ) = k + 1 := by
  rw [scrk_mono]
  exact escapeCut_scrk_eq hu hv hrank

/-! ## 2. The erasure descent -/

/-- The two orders of `z` and `a` in front of `Γ` have the same members.  This is
what lets the `→R` premise `R' : z :: a :: Γ ⊢ w :: Δ'` be congruenced so that
the erased formula `a` sits at the head, as `erase_left` requires. -/
theorem mem_swap_cons {a z : Formula} {Γ : List Formula} {v : Formula} :
    (v ∈ (z :: a :: Γ) ↔ v ∈ (a :: z :: Γ)) := by
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

/-- **The erasure descent: the escape fold at the row's own rank.**  At the
`→R` root of the right premise, at an escape principal `z → w ∈ Δ`, if the
premise `R'` does not essentially use the cut formula `a`, then the fold
`ImpRFold S k Γ Δ z w` holds **at rank `k`** — no rank step, no cut, and with the
premise's own tail `Δ'`.

The proof is `erase_left`: the row's `SatClS` supplies `SatCl R'`, `NoCopy a R'`
and the tail avoidance `∀ v ∈ S, v ∉ Δ'`; the congruence `z :: a :: Γ ≃ a :: z :: Γ`
moves `a` to the head; the erasure removes it, keeping the cut rank and every
`NoCopy` obligation.  Only `SatClS S (sCut L R)` and `scrk R ≤ k` are consumed. -/
theorem impRFold_of_notUses {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k)
    (hnot : ¬ Uses a R') :
    ImpRFold S k Γ Δ z w := by
  obtain ⟨-, hclR, -, hnR, -, -, hnaR, -⟩ := rootImpR_invariants hS
  have hcl' : SatCl R' := (satCl_sImpR).mp hclR
  have hnR' : NoCopyAll S R' := ((noCopyAll_sImpR_iff).mp hnR).2
  have hav : ∀ v ∈ S, v ∉ Δ' := ((noCopyAll_sImpR_iff).mp hnR).1
  have hna' : NoCopy a R' := ((noCopy_sImpR_iff).mp hnaR).2
  have hswap : ∀ v, v ∈ (z :: a :: Γ) ↔ v ∈ (a :: z :: Γ) := fun v => mem_swap_cons
  have hΔid : ∀ v, v ∈ (w :: Δ') ↔ v ∈ (w :: Δ') := fun _ => Iff.rfl
  have htnot : ¬ Uses a (SDer.congr R' hswap hΔid) :=
    fun h => hnot ((uses_congr_iff R' hswap hΔid).mp h)
  have htnc : NoCopy a (SDer.congr R' hswap hΔid) :=
    NoCopy_congr R' hna' hswap hΔid
  have htcl : SatCl (SDer.congr R' hswap hΔid) :=
    (satCl_congr_iff R' hswap hΔid).mpr hcl'
  obtain ⟨U', hscrk, hUcl, hUnc⟩ :=
    erase_left (SDer.congr R' hswap hΔid) htnot htnc htcl
  refine ⟨Δ', U', hsub', hav, ?_, hUcl, ?_⟩
  · rw [hscrk, scrk_congr R' hswap hΔid]
    exact hR
  · intro v hv
    exact hUnc v (NoCopy_congr R' (hnR' v hv) hswap hΔid)

/-- **The row's reduct at a passive `→R` premise root.**  Re-fire the `→R` at the
escape principal over the erased premise. -/
theorem rowReduct_of_impR_passive {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k)
    (hnot : ¬ Uses a R') :
    RowReduct S k Γ Δ :=
  rowReduct_of_impRFold (hm' := hm') (impRFold_of_notUses hS hR hnot)

/-- **The fold is monotone in the rank bound** (which is an upper bound, so a
smaller rank is a stronger statement). -/
theorem impRFold_mono {S : List Formula} {k k' : Nat} {Γ Δ : List Formula}
    {z w : Formula} (hkk : k ≤ k') (H : ImpRFold S k Γ Δ z w) :
    ImpRFold S k' Γ Δ z w := by
  obtain ⟨Δ₁', U', hsub, hav, hcrk, hcl, hn⟩ := H
  exact ⟨Δ₁', U', hsub, hav, Nat.le_trans hcrk hkk, hcl, hn⟩

/-- **The passive case already gives the rank-`k + 1` fold**, so
`impRFold_succ_of_escape` is subsumed there: the whole-tail construction and its
`S`-avoidance condition are not needed when the premise can be trimmed.  This is
the exact sense in which the earlier "one rank step" was not the obstruction. -/
theorem impRFold_succ_of_notUses {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Δ' : List Formula} {a x y z w : Formula}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k)
    (hnot : ¬ Uses a R') :
    ImpRFold S (k + 1) Γ Δ z w :=
  impRFold_mono (Nat.le_succ k) (impRFold_of_notUses hS hR hnot)

/-! ## 3. The grown-context correspondence

The escape cut's conclusion is `z :: Γ ⊢ Δ`: the row instance it creates lives at
the **grown** left context `z :: Γ`, with the same cut formula and the same rank.
The next theorem records that its reduct, right-weakened, is exactly the fold. -/

/-- **A row reduct at the grown context is the fold at the parent's context.**
From `RowReduct S k (z :: Γ) Δ` — a same-conclusion reduct of the escape cut at
the enlarged left context — the fold at `z → w` follows by weakening the right
context with `w`, keeping the whole tail `Δ`.  The measure along the descent
`Γ ↦ z :: Γ` therefore strictly grows, and no rank decreases. -/
theorem impRFold_of_rowReduct_grown {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {z w : Formula} (H : RowReduct S k (z :: Γ) Δ)
    (havΔ : ∀ v ∈ S, v ∉ Δ) : ImpRFold S k Γ Δ z w := by
  obtain ⟨t', hcrk, hcl, hn⟩ := H
  have hΓ : ∀ x ∈ (z :: Γ), x ∈ (z :: Γ) := fun _ hx => hx
  have hΔ : ∀ x ∈ Δ, x ∈ (w :: Δ) := fun _ hx => List.mem_cons_of_mem w hx
  refine ⟨Δ, SDer.mono t' hΓ hΔ, ?_, havΔ, ?_, ?_, ?_⟩
  · intro v hv; exact hv
  · rw [scrk_mono]; exact hcrk
  · exact (satCl_mono_iff t' hΓ hΔ).mpr hcl
  · exact (noCopyAll_mono_iff t' hΓ hΔ).mpr hn

/-! ## 4. The leaf escape classes give the fold at every rank -/

/-- **The `⊥ → ⊥` escape fold, at every rank.**  The fold's premise is `botL` at
the empty tail, so no rank step and no tail selection is needed at all. -/
theorem impRFold_bot_imp {S : List Formula} {k : Nat} {Γ Δ : List Formula} :
    ImpRFold S k Γ Δ Formula.bot Formula.bot := by
  let hU : SDer true (Formula.bot :: Γ) [Formula.bot] :=
    SDer.botL (Γ := Formula.bot :: Γ) (Δ := [Formula.bot]) (by simp)
  refine ⟨[], hU, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [hU]
  · simp [hU, SatCl]
  · intro z hz
    simp [hU, NoCopy]

/-- **The `p → p` escape fold, at every rank**, when `atom p` occurs in `Γ`: the
initial sequent at the empty tail. -/
theorem impRFold_selfImp {S : List Formula} {k : Nat} {Γ Δ : List Formula} {p : Nat}
    (hp : Formula.atom p ∈ Γ) :
    ImpRFold S k Γ Δ (Formula.atom p) (Formula.atom p) := by
  let hU : SDer true (Formula.atom p :: Γ) [Formula.atom p] :=
    SDer.ax (p := p) (Γ := Formula.atom p :: Γ) (Δ := [Formula.atom p])
      (by simp) (by simp)
  refine ⟨[], hU, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [hU]
  · simp [hU, SatCl]
  · intro z hz
    simp [hU, NoCopy]

/-- The `⊥ → ⊥` fold at an **arbitrary escape principal of that shape**, in the
form the `HimpR` obligation hands over (`⊤ = ⊥ → ⊥`). -/
theorem impRFold_of_escape_eq_top {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {z w : Formula} (hzw : Formula.imp z w = Formula.top) :
    ImpRFold S k Γ Δ z w := by
  have h : Formula.imp z w = Formula.imp Formula.bot Formula.bot := hzw
  injection h with hz hw
  subst hz
  subst hw
  exact impRFold_bot_imp

/-- The `p → p` fold at an arbitrary escape principal of that shape. -/
theorem impRFold_of_escape_eq_selfImp {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {z w : Formula} {p : Nat} (hzw : Formula.imp z w = Formula.imp (Formula.atom p) (Formula.atom p))
    (hp : Formula.atom p ∈ Γ) :
    ImpRFold S k Γ Δ z w := by
  injection hzw with hz hw
  subst hz
  subst hw
  exact impRFold_selfImp hp

/-! ## 5. The exact residual and the composed row -/

/-- **The remaining shape of the `→R` root**: the same data as
`rootImpRRow_of_folds`' `HimpR` obligation, restricted to the case where the
premise essentially uses the cut formula.  Everything else is §2 and §4. -/
def DeepUseFold : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ Δ' : List Formula}
    {a x y z w : Formula} (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ')),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
    scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
    Uses a R' → ImpRFold S k Γ Δ z w

/-- **`DeepUseFold` discharges the whole `→R` obligation of
`rootImpRRow_of_folds`**: the passive case is §2's erasure, the essential case is
the hypothesis. -/
theorem impRFold_of_deepUse (H : DeepUseFold) :
    ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ Δ' : List Formula}
      {a x y z w : Formula} (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
      (R' : SDer true (z :: a :: Γ) (w :: Δ')),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
      scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
      ImpRFold S k Γ Δ z w := by
  intro S k Γ Δ Δ₁ Δ' a x y z w ha hm hsub Q hm' hsub' R' hS hR
  by_cases hU : Uses a R'
  · exact H S k ha hm hsub Q hm' hsub' R' hS hR hU
  · exact impRFold_of_notUses hS hR hU

/-- **The reduced row.**  `RootImpRRow` follows from the deep-use fold, the
`Cut`-root fold, and the direct reduct at the `→L`-at-the-cut-formula root: the
escape fold at rank `k` is no longer an independent obligation.  The hypotheses
`Hcut` and `HimpL` are exactly `rootImpRRow_of_folds`' remaining two obligations,
unchanged. -/
theorem rootImpRRow_of_cutFold_impL_deepUse (Hdeep : DeepUseFold)
    (Hcut : ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
      (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sCut rfl R1 R2)) →
      scrk (SDer.sCut rfl R1 R2) ≤ k →
      CutFold S k Γ Δ c)
    (HimpL : ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula}
      {a x y z w : Formula} (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (hEq : Formula.imp z w = a) (Γ₁ : List Formula)
      (hm' : Formula.imp z w ∈ a :: Γ) (hsub' : ∀ v ∈ Γ₁, v ∈ a :: Γ)
      (R1 : SDer true Γ₁ (z :: Δ)) (R2 : SDer true (w :: Γ₁) Δ),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2)) →
      scrk (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2) ≤ k →
      RowReduct S k Γ Δ) :
    RootImpRRow :=
  rootImpRRow_of_folds (impRFold_of_deepUse Hdeep) Hcut HimpL

/-! ## 6. The inhabited deep-use instance

`Γ = [atom 2]`, `Δ = [atom 0 → atom 2, atom 1 → atom 1]`, `a = atom 1 → atom 2`;
the left premise is `→R` at `a` over `ax`, the right premise is `→R` at the escape
principal `atom 0 → atom 2` over `R' = →L` **at `a`** over two initial sequents
(the first of which is already a `→R` at `atom 1 → atom 1`).  Every row hypothesis
holds, the premise essentially uses `a`, and both the fold and the row's reduct
exist. -/

/-- The instance's left context. -/
abbrev instΓ : List Formula := [Formula.atom 2]

/-- The instance's cut formula `atom 1 → atom 2`. -/
abbrev instA : Formula := Formula.imp (Formula.atom 1) (Formula.atom 2)

/-- The reflexivity principal of the first `→L` premise. -/
abbrev instC : Formula := Formula.imp (Formula.atom 1) (Formula.atom 1)

/-- The `→R` premise's tail. -/
abbrev instΔ' : List Formula := [instC]

/-- The instance's right context. -/
abbrev instΔ : List Formula := [Formula.imp (Formula.atom 0) (Formula.atom 2), instC]

/-- The left `→R` premise at the empty tail: `atom 1 :: Γ ⊢ atom 2`, initial. -/
abbrev instQ : SDer true (Formula.atom 1 :: instΓ) (Formula.atom 2 :: []) :=
  SDer.ax (p := 2) (Γ := Formula.atom 1 :: instΓ) (Δ := [Formula.atom 2])
    (by simp [instΓ]) (by simp)

/-- The left premise: `→R` at the cut formula. -/
abbrev instL : SDer true instΓ (instA :: instΔ) :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 2)
    (Γ := instΓ) (Δ := instA :: instΔ) (Δ₁ := ([] : List Formula))
    (by simp [instA]) (by simp) instQ

/-- The first `→L` premise: `[] ⊢ atom 1, atom 2, atom 1 → atom 1`, by `→R` at the
reflexivity principal. -/
abbrev instP1 : SDer true ([] : List Formula) (Formula.atom 1 :: Formula.atom 2 :: instΔ') :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
    (Γ := ([] : List Formula)) (Δ := Formula.atom 1 :: Formula.atom 2 :: instΔ')
    (Δ₁ := ([] : List Formula))
    (by simp [instΔ']) (by simp)
    (SDer.ax (p := 1) (Γ := [Formula.atom 1]) (Δ := [Formula.atom 1])
      (by simp) (by simp))

/-- The second `→L` premise: `atom 2 ⊢ atom 2, atom 1 → atom 1`, initial. -/
abbrev instP2 : SDer true (Formula.atom 2 :: ([] : List Formula))
    (Formula.atom 2 :: instΔ') :=
  SDer.ax (p := 2) (Γ := [Formula.atom 2]) (Δ := Formula.atom 2 :: instΔ')
    (by simp) (by simp [instΔ'])

/-- The `→R` premise of the escape principal: `→L` **at `a`**, so it uses the cut
formula essentially at its root. -/
abbrev instR' : SDer true (Formula.atom 0 :: instA :: instΓ)
    (Formula.atom 2 :: instΔ') :=
  SDer.sImpL (x := Formula.atom 1) (y := Formula.atom 2)
    (Γ := Formula.atom 0 :: instA :: instΓ) (Δ := Formula.atom 2 :: instΔ')
    (Γ₁ := ([] : List Formula))
    (by simp [instA]) (by simp) instP1 instP2

/-- The right premise: `→R` at the escape principal `atom 0 → atom 2`. -/
abbrev instR : SDer true (instA :: instΓ) instΔ :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 2)
    (Γ := instA :: instΓ) (Δ := instΔ) (Δ₁ := instΔ')
    (by simp [instΔ]) (by simp [instΔ, instΔ']) instR'

/-- The cut node of the instance. -/
abbrev instCut : SDer true instΓ instΔ := SDer.sCut rfl instL instR

/-- The subformula universe of the cut formula, explicitly. -/
theorem sub_instA_eq : sub instA = [instA, Formula.atom 1, Formula.atom 2] := rfl

/-- The reflexivity principal is not a subformula of the cut formula, so it is a
legal `→R` tail for every component of the cut's `SatCl` obligation. -/
theorem not_instC_mem_sub_instA {b : Formula} (hb : b ∈ sub instA) : b ≠ instC := by
  rw [sub_instA_eq] at hb
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide

/-- Initial sequents carry no tails: every `NoCopy` obligation is trivial. -/
theorem noCopy_instQ {b : Formula} : NoCopy b instQ := by
  simp only [instQ, NoCopy]

/-- The left premise's only `NoCopy` obligation is its empty `→R` tail. -/
theorem noCopy_instL {b : Formula} : NoCopy b instL :=
  (noCopy_sImpR_iff (s := instQ)).mpr ⟨by simp, noCopy_instQ⟩

/-- The left premise is saturated. -/
theorem satCl_instL : SatCl instL :=
  (satCl_sImpR (s := instQ)).mpr (by simp [instQ, SatCl])

/-- The first `→L` premise's only tail is empty and its leaf is initial. -/
theorem noCopy_instP1 {b : Formula} : NoCopy b instP1 := by
  simp [instP1, NoCopy]

/-- The second `→L` premise is initial. -/
theorem noCopy_instP2 {b : Formula} : NoCopy b instP2 := by
  simp only [instP2, NoCopy]

/-- The `→R` premise of the escape principal: one empty tail and two leaves. -/
theorem noCopy_instR' {b : Formula} : NoCopy b instR' :=
  (noCopy_sImpL_iff (s1 := instP1) (s2 := instP2)).mpr
    ⟨by simp, noCopy_instP1, noCopy_instP2⟩

/-- The `→R` node's obligations: its own `→R` tail plus the premise's. -/
theorem noCopy_instR {b : Formula} (hb : b ∉ instΔ') : NoCopy b instR :=
  (noCopy_sImpR_iff (s := instR')).mpr ⟨hb, noCopy_instR'⟩

/-- The `→R` premise of the escape principal is saturated. -/
theorem satCl_instR' : SatCl instR' :=
  (satCl_sImpL (s1 := instP1) (s2 := instP2)).mpr
    ⟨by simp [instP1, SatCl], by simp [instP2, SatCl]⟩

/-- The right premise is saturated. -/
theorem satCl_instR : SatCl instR :=
  (satCl_sImpR (s := instR')).mpr satCl_instR'

theorem inst_satCl : SatCl instCut := by
  rw [instCut, satCl_cut]
  refine ⟨?_, satCl_instL, satCl_instR⟩
  · intro b hb
    exact ⟨noCopy_instL, noCopy_instR (by simpa [instΔ'] using not_instC_mem_sub_instA hb)⟩

theorem inst_satClS : SatClS [] instCut :=
  ⟨inst_satCl, fun z hz => by simp at hz⟩

theorem inst_scrk_L : scrk instL ≤ 0 := by
  have h : scrk instQ = 0 := scrk_ax
  show scrk instQ ≤ 0
  rw [h]
  omega

theorem inst_scrk_R : scrk instR ≤ 0 := by
  have h1 : scrk instP1 = 0 := scrk_ax
  have h2 : scrk instP2 = 0 := scrk_ax
  show max (scrk instP1) (scrk instP2) ≤ 0
  rw [h1, h2]
  omega

theorem inst_rank : rank instA = 0 + 1 := by
  simp [instA]

theorem inst_usesRoot_L : UsesRoot instA instL := rfl

theorem inst_notUsesRoot_R : ¬ UsesRoot instA instR := by
  show ¬ (Formula.imp (Formula.atom 1) (Formula.atom 2) =
    Formula.imp (Formula.atom 0) (Formula.atom 2))
  decide

theorem inst_deepUse : Uses instA instR' := Or.inl rfl

theorem inst_not_del : ¬ (DelCut instL instR ∧ AllDel instL ∧ AllDel instR) := by
  rintro ⟨hdel, -, -⟩
  rcases hdel with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact h1 inst_usesRoot_L
  · exact h2 inst_deepUse

/-- **The fold exists at the instance**: the initial sequent `atom 2` at the empty
tail.  So the deep-use shape is §5's residual obligation, not a counterexample. -/
theorem inst_impRFold : ImpRFold [] 0 instΓ instΔ (Formula.atom 0) (Formula.atom 2) := by
  let hU : SDer true (Formula.atom 0 :: instΓ) [Formula.atom 2] :=
    SDer.ax (p := 2) (Γ := Formula.atom 0 :: instΓ) (Δ := [Formula.atom 2])
      (by simp [instΓ]) (by simp)
  refine ⟨[], hU, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [hU]
  · simp [hU, SatCl]
  · intro z hz
    simp [hU, NoCopy]

/-- **The row's reduct at the instance**: `→R` at the escape principal over the
initial sequent `atom 2`. -/
theorem inst_rowReduct : RowReduct [] 0 instΓ instΔ := by
  let hU : SDer true (Formula.atom 0 :: instΓ) [Formula.atom 2] :=
    SDer.ax (p := 2) (Γ := Formula.atom 0 :: instΓ) (Δ := [Formula.atom 2])
      (by simp [instΓ]) (by simp)
  let ht : SDer true instΓ instΔ :=
    SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 2)
      (Γ := instΓ) (Δ := instΔ) (Δ₁ := ([] : List Formula))
      (by simp [instΔ]) (by simp) hU
  refine ⟨ht, ?_, ?_, ?_⟩
  · simp [ht, hU]
  · simp [ht, hU, SatCl]
  · intro z hz
    simp at hz

/-- The escape principal of the instance, and its distinction from the cut
formula. -/
theorem inst_escape :
    Formula.imp (Formula.atom 0) (Formula.atom 2) ∈ instΔ ∧
      Formula.imp (Formula.atom 0) (Formula.atom 2) ≠ instA :=
  ⟨by simp [instΔ], by simp [instA]⟩

/-- The instance's shapes, explicitly. -/
theorem instL_shape :
    instL = SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 2)
      (Γ := instΓ) (Δ := instA :: instΔ) (Δ₁ := ([] : List Formula))
      (by simp [instA]) (by simp) instQ := rfl

theorem instR_shape :
    instR = SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 2)
      (Γ := instA :: instΓ) (Δ := instΔ) (Δ₁ := instΔ')
      (by simp [instΔ]) (by simp [instΔ, instΔ']) instR' := rfl

/-- **The deep-use instance, assembled and kernel-checked.**  The full row
hypothesis list holds (`SatClS`, the two rank bounds, the rank equation, the
non-deletion condition), the escape principal exists and is not the cut formula,
the premise essentially uses the cut formula (so §2's erasure does not apply),
and yet both the fold and the row's reduct exist.  This is the exact sense in
which the residual of §5 is inhabited but neither vacuous nor refuted. -/
theorem inst_row_instance :
    SatClS [] instCut ∧ scrk instL ≤ 0 ∧ scrk instR ≤ 0 ∧ rank instA = 0 + 1 ∧
      ¬ (DelCut instL instR ∧ AllDel instL ∧ AllDel instR) ∧
      (Formula.imp (Formula.atom 0) (Formula.atom 2) ∈ instΔ ∧
        Formula.imp (Formula.atom 0) (Formula.atom 2) ≠ instA) ∧
      Uses instA instR' ∧ ImpRFold [] 0 instΓ instΔ (Formula.atom 0) (Formula.atom 2) ∧
      RowReduct [] 0 instΓ instΔ :=
  ⟨inst_satClS, inst_scrk_L, inst_scrk_R, inst_rank, inst_not_del, inst_escape,
    inst_deepUse, inst_impRFold, inst_rowReduct⟩

end Scripture.Vedic.GbMDLEscapeFold
