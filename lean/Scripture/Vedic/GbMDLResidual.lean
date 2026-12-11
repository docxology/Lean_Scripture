import Scripture.Vedic.GbMDLFullElim
import Scripture.Vedic.GbMDLImpRSplice

/-!
# Layer 3 — GbMDL: the residual cut — the `→R` splice is refuted at the live
non-leaf row

`GbMDLFullElim.ResidualCut k` is the rank step at a maximal-rank cut node and is
equivalent to full syntactic cut elimination (`satClSStep_all_iff_residualCut`).
This module records the exact mechanism at the live non-leaf `→R` row and the
kernel refutation of the standard sufficient condition for it.

## 1. The shared-context splice suffices for the row

`SharedSplice S k` is the same-conclusion reading of the literal splice at a
`→R` right premise `R = →R hm hsub Q`: given
`L : Γ ⊢ a :: Δ` and `Q : x :: a :: Γ ⊢ y :: Δ₁` with `Δ₁ ⊆ Δ`, it asks for a
reduct `x :: Γ ⊢ y :: Δ₁` at cut rank `≤ k` carrying `SatCl` and the component
`S` (with the parent cut's `NoCopy` data at `sub a`).  It is deliberately
stated for an *arbitrary* cut formula `a`, so it is exactly the side condition
the `→R` row needs.

* `spliceStep_of_sharedSplice` — **the row follows from the splice**: re-fire
  `→R` at the spliced premise.  The node's tail is `Δ₁`, which the parent's
  component already excludes.

## 2. The splice is false at the live non-leaf instance

`not_sharedSplice` refutes `SharedSplice [⊤] 1` on the `GbMDLImpRSplice`
counterexample re-read in the shared context:
`spliceL : [] ⊢ (⊤ → ⊥), ⊤` and `spliceQ : atom 4, (⊤ → ⊥) ⊢ atom 2`, with
`Δ = [⊤, c]` for `c = atom 4 → atom 2`.  The required spliced premise
`atom 4 ⊢ atom 2` is invalid (`counterVal`), and `SDer.sound` excludes it.
The instance satisfies the `→R` interface's hypotheses:

* `sharedL_satCl`, `spliceQ_satCl` — saturation is free (both derivations are
  cut-free);
* `sharedL_noCopyAll_top`, `sharedR_noCopyAll_top` — the component `[⊤]` is
  avoided; the only escape formula `⊤` sits in `Δ` and is not copied;
* `sharedL_noCopy` and `spliceQ_noCopy` — in fact every formula is avoided,
  since every explicit tail of the two derivations is empty;
* `sharedL_scrk`, `spliceQ_scrk` — both premises have cut rank `0`.

The instance is in the **all-deletable class** (`AllDel` holds of both cut-free
premises), so the row itself is closed there by
`GbMDLFullElim.cutDeletion_of_delCut`: this refutation is *not* a counterexample
to `ResidualCut`.  It shows that the shared splice is not a uniform sufficient
condition at the `→R` interface: a live cut-side use (`spliceQ` uses the cut
formula as the principal of its `→L` node) does not by itself force the spliced
premise.  The instance's conclusion `[] ⊢ ⊤, (atom 4 → atom 2)` has a
component-carrying cut-free reduct (`sharedSpliceCounter_reduct`), obtained by
re-firing `→R` at the *escape* principal `⊤ ∈ Δ` rather than at the parent's
principal.  The residual row is therefore strictly weaker than the splice.

## What remains, exactly

Build-ordered.

1. **The live row at the escape principal.**  `spliceStep_of_sharedSplice`
   shows that a reduct of the spliced premise `x :: Γ ⊢ y :: Δ₁` discharges the
   row.  The counterexample shows that this premise can be underivable even when
   the row's conclusion is derivable, but it lives in the deletable class.  The
   remaining live case is the one where the cut is not deletable, i.e. the cut
   formula `a` is the principal of the left `→R` node (`UsesRoot a L`).  Then
   `L` supplies a premise `u :: Γ ⊢ v :: Δ_L` with `a = u → v` and
   `NoCopy (u → v) L`, so every tail of that premise avoids `u` and `v`; a
   countervaluation that makes `u` true and `v` false cannot coexist with the
   component at the left premise without forcing the escape formula into the
   forbidden tail.  The exact remaining construction must produce, from `L` and
   `Q`, a *different* right context `Δ₁' ⊆ Δ` avoiding `S` together with a
   reduct `x :: Γ ⊢ y :: Δ₁'`, or a direct reduct of `Γ ⊢ Δ` using an escape
   formula of `Δ \ Δ₁`.  `SharedSplice` is the case `Δ₁' = Δ₁`.
2. **The full component at the closed rows.**  `ResidualCut k` also requires
   the rows in which the cut formula is passive in one premise; those are
   discharged in `GbMDLCbB` (`cut_elim_of_notUses_left/right`) and
   `GbMDLNonRoot`, and the principal and deletion rows in
   `GbMDLFullElim` and `GbMDLDeepUse`.  They are not re-proved here; this
   module's new content is the `→R` row's splice layer and its refutation.
-/

namespace Scripture.Vedic.GbMDLResidual

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLImpRSplice
open Scripture.Vedic.GbMDLCbB

/-! ## 1. The shared-context splice -/

/-- The (shared-context) `→R` splice: a reduct of the `→R` premise at cut rank
`≤ k`, carrying `SatCl` and the component `S`, with the parent cut's `NoCopy`
data at `sub a`. -/
def SharedSplice (S : List Formula) (k : Nat) : Prop :=
  ∀ {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (L : SDer true Γ (a :: Δ)) (Q : SDer true (x :: a :: Γ) (y :: Δ₁)),
    scrk L ≤ k -> scrk Q ≤ k ->
    NoCopyAll S L -> NoCopyAll S (SDer.sImpR hm hsub Q) ->
    (∀ b ∈ sub a, NoCopy b L) -> (∀ b ∈ sub a, NoCopy b Q) ->
    SatCl L -> SatCl Q ->
    ∃ U : SDer true (x :: Γ) (y :: Δ₁), scrk U ≤ k ∧ SatCl U ∧ NoCopyAll S U

/-- **The `→R` row follows from the shared splice.**  Re-fire `→R` at the cut's
conclusion `Γ ⊢ Δ`: the principal `x → y` is in `Δ`, the tail `Δ₁` is a
sub-context of `Δ`, and `Δ₁` avoids the component by the parent node's
`NoCopyAll`. -/
theorem spliceStep_of_sharedSplice {S : List Formula} {k : Nat}
    (H : SharedSplice S k) {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (L : SDer true Γ (a :: Δ)) (Q : SDer true (x :: a :: Γ) (y :: Δ₁))
    (hL : scrk L ≤ k) (hQ : scrk Q ≤ k)
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q))) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨hclCut, hncCut⟩ := hS
  obtain ⟨hSub, hclL, hclR⟩ :=
    (satCl_cut rfl L (SDer.sImpR hm hsub Q)).mp hclCut
  obtain ⟨hnL, hnR⟩ :=
    (noCopyAll_cut_iff rfl L (SDer.sImpR hm hsub Q)).mp hncCut
  have hclQ : SatCl Q := (satCl_sImpR).mp hclR
  obtain ⟨hav, hnQ⟩ := (noCopyAll_sImpR_iff).mp hnR
  obtain ⟨U, hUs, hUc, hUn⟩ :=
    H hm hsub L Q hL hQ hnL hnR
      (fun b hb => (hSub b hb).1)
      (fun b hb => ((noCopy_sImpR_iff).mp (hSub b hb).2).2) hclL hclQ
  refine ⟨SDer.sImpR hm hsub U, ?_, ?_, ?_⟩
  · simpa only [scrk_sImpR] using hUs
  · exact (satCl_sImpR).mpr hUc
  · exact (noCopyAll_sImpR_iff).mpr ⟨hav, hUn⟩

/-! ## 2. The refuting instance -/

/-- The left premise of the counterexample, widened to the shared right context
`⊤, (atom 4 → atom 2)`. -/
theorem sharedL_hΓ : ∀ z ∈ ([] : List Formula), z ∈ ([] : List Formula) :=
  fun _ hz => by simp at hz

/-- Right-context widening for the counterexample's left premise. -/
theorem sharedL_hΔ :
    ∀ z ∈ (Formula.neg Formula.top :: [Formula.top]),
      z ∈ (Formula.neg Formula.top ::
        [Formula.top, Formula.imp (Formula.atom 4) (Formula.atom 2)]) := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
  rcases hz with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

/-- The counterexample's left premise in the shared context:
`[] ⊢ (⊤ → ⊥), ⊤, (atom 4 → atom 2)`. -/
def sharedL : SDer true ([] : List Formula)
    (Formula.neg Formula.top ::
      [Formula.top, Formula.imp (Formula.atom 4) (Formula.atom 2)]) :=
  SDer.mono spliceL sharedL_hΓ sharedL_hΔ

theorem sharedL_scrk : scrk sharedL = 0 := by
  rw [sharedL, scrk_mono, spliceL_scrk]

theorem sharedL_satCl : SatCl sharedL := by
  rw [sharedL]
  exact (satCl_mono_iff spliceL sharedL_hΓ sharedL_hΔ).mpr spliceL_satCl

theorem sharedL_noCopyAll_top : NoCopyAll [Formula.top] sharedL := by
  intro z hz
  rw [List.mem_singleton] at hz
  subst hz
  rw [sharedL]
  exact (noCopy_mono_iff (a := Formula.top) spliceL sharedL_hΓ sharedL_hΔ).mpr
    (spliceL_noCopyAll Formula.top (by simp))

/-- Every formula is avoided by `sharedL`: every explicit tail is empty. -/
theorem sharedL_noCopy (b : Formula) : NoCopy b sharedL := by
  rw [sharedL]
  exact (noCopy_mono_iff (a := b) spliceL sharedL_hΓ sharedL_hΔ).mpr
    (by simp [spliceL, NoCopy])

/-- Every formula is avoided by `spliceQ`: every explicit tail is empty. -/
theorem spliceQ_noCopy (b : Formula) : NoCopy b spliceQ := by
  simp [spliceQ, NoCopy]

theorem sharedR_hm :
    Formula.imp (Formula.atom 4) (Formula.atom 2) ∈
      (Formula.top :: [Formula.imp (Formula.atom 4) (Formula.atom 2)]) := by
  simp

theorem sharedR_hsub :
    ∀ z ∈ ([] : List Formula),
      z ∈ (Formula.top :: [Formula.imp (Formula.atom 4) (Formula.atom 2)]) :=
  fun _ hz => by simp at hz

/-- The `→R` node over `spliceQ`, at the shared right context `⊤, c`. -/
def sharedR : SDer true (Formula.neg Formula.top :: ([] : List Formula))
    (Formula.top :: [Formula.imp (Formula.atom 4) (Formula.atom 2)]) :=
  SDer.sImpR sharedR_hm sharedR_hsub spliceQ

theorem sharedR_noCopyAll_top : NoCopyAll [Formula.top] sharedR := by
  rw [sharedR]
  exact (noCopyAll_sImpR_iff).mpr
    ⟨fun z hz => by
      rw [List.mem_singleton] at hz
      subst hz
      simp,
     fun z hz => spliceQ_noCopy z⟩

theorem sharedR_satCl : SatCl sharedR := by
  rw [sharedR]
  exact (satCl_sImpR).mpr spliceQ_satCl

theorem sharedR_scrk : scrk sharedR = 0 := by
  rw [sharedR, scrk_sImpR, spliceQ_scrk]

/-- `atom 4 ⊢ atom 2` is not derivable: the one-world countervaluation makes
`atom 4` true and `atom 2` false. -/
theorem not_sDeriv_atom4_atom2 :
    ¬ Nonempty (SDer true [Formula.atom 4] [Formula.atom 2]) := by
  rintro ⟨t⟩
  have hs := SDer.sound t
  have h := hs 1 counterFrame counterFrame_mFrame counterVal (0 : Fin 1)
  have hleft : ∀ γ ∈ [Formula.atom 4],
      counterFrame.eval counterVal γ (0 : Fin 1) = true := by
    intro γ hγ
    rw [List.mem_singleton] at hγ
    subst hγ
    exact counterVal_four
  rcases h hleft with ⟨δ, hδ, hval⟩
  rw [List.mem_singleton] at hδ
  subst hδ
  rw [counterVal_two] at hval
  exact Bool.false_ne_true hval

/-- **The shared splice is false at a live-use instance.**  The parent cut is on
`⊤ → ⊥`, its right premise is the `→R` node `sharedR` over `spliceQ` (which uses
the cut formula as the principal of its `→L` node), the component is `[⊤]`, and
both premises have cut rank `0`.  The splice would produce `atom 4 ⊢ atom 2`,
which is invalid.  The instance is in the all-deletable class, so this refutes
the splice, not the row. -/
theorem not_sharedSplice : ¬ SharedSplice [Formula.top] 1 := by
  intro H
  obtain ⟨U, hUs, hUc, hUn⟩ :=
    H (Γ := ([] : List Formula))
      (Δ := [Formula.top, Formula.imp (Formula.atom 4) (Formula.atom 2)])
      (Δ₁ := ([] : List Formula))
      (a := Formula.neg Formula.top) (x := Formula.atom 4) (y := Formula.atom 2)
      sharedR_hm sharedR_hsub sharedL spliceQ
      (by rw [sharedL_scrk]; omega)
      (by rw [spliceQ_scrk]; omega)
      sharedL_noCopyAll_top sharedR_noCopyAll_top
      (fun b hb => sharedL_noCopy b) (fun b hb => spliceQ_noCopy b)
      sharedL_satCl spliceQ_satCl
  exact not_sDeriv_atom4_atom2 ⟨U⟩

/-- The instance's row conclusion still has a component-carrying cut-free
reduct (re-fired at the escape principal `⊤ ∈ Δ`), so the refuted splice is
strictly stronger than the row. -/
theorem sharedSpliceCounter_reduct :
    ∃ t' : SDer true ([] : List Formula)
        (Formula.top :: [Formula.imp (Formula.atom 4) (Formula.atom 2)]),
      scrk t' ≤ 0 ∧ SatCl t' ∧ NoCopyAll [Formula.top] t' := by
  simpa using spliceCounter_reduct

end Scripture.Vedic.GbMDLResidual
