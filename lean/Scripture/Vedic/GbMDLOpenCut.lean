import Scripture.Vedic.GbMDLPromote

/-!
# Layer 3 — GbMDL: the repaired-cut class, and the open cut settled by reconstruction

`Scripture.Vedic.GbMDLInputSat` isolates `BadCutFree` — every cut has a *closed*
conclusion (`Nonempty (Discharge true Γ Δ)`), so the cut node is deleted and
replaced by the canonical tail-free derivation `Discharge.der` — and proves
unconditional syntactic cut elimination on that class (`gderiv_of_badCutFree`).
`Scripture.Vedic.GbMDLPromote` then pins down the exact boundary of that class at
`derOpenCut` / `sderOpenCut`: the cut conclusion `[] ⊢ [p → p]` is not closed
(`not_discharge_openCut`), the cut is not a one-premise parent shell
(`not_parentWrap_openCut`), no `CtxLe` holds at either premise
(`not_ctxLe_cut`, `not_ctxLe_sImpR`) — and yet `openCut_relocStep` rebuilds the
same conclusion as a *two-node* saturated derivation `derOpenCutSat`
(`ssize = 2`, `weight = 2 < 10`).

This module turns that reconstruction into a **class** and settles the open cut
inside it.  The class is the natural one suggested by `BadCutFree`: a cut node is
acceptable when it is either

* **closed** — a `Discharge` at the cut's conclusion (the `BadCutFree` cut case),
  or
* **rebuilt** — a `RelocStep` of the cut node (same conclusion, strictly smaller
  termination weight `weight`, `SatCl` and every `NoCopyAll` transported) whose
  *target* is itself accepted.

The second clause is recursive on the rebuild, which is exactly what makes
reconstruction iterate: a rebuilt cut hands the obligation to a lighter
derivation, and `weight` (the relocation measure of `GbMDLInputSat`) is the
termination witness.  The premises of an accepted cut node are deliberately
*not* required to be accepted: the rebuild replaces the node together with its
premises, so their cuts are discarded, not eliminated.  Every other rule keeps
its premises and passes the obligation down unchanged.

## What is proved

### §1. The class

`Settled` — the inductive class of variant derivations whose every cut node is
closed or rebuilt; one constructor per `SDer` rule (`ax`, `botL`, `sImpL`,
`sImpR`, `sFour`, `sT`, `sMon`, `sD1`, `sD2`), plus `Settled.sCut_closed` and
`Settled.sCut_rebuilt`.  The cut-node constructors are deliberately the only
two: every other constructor's conclusion is a different `SDer` node, so the
class is *exactly* the closed-or-rebuilt cut discipline.

* `relocStep_mono`, `settled_mono` — **closure under weakening**: a relocation
  step transports along context addition (`cutCount` and `ssize` are
  mono-invariant), and hence the class does.  Closed cuts reuse
  `discharge_mono`; the class is not an artifact of a particular context
  presentation.

### §2. The endgame

* `weight_ax` … `weight_sCut` — the recursion equations of the relocation
  measure `weight = 5 * cutCount + ssize` at every `SDer` rule (`weight_sCut`
  reads `w(u) + w(v) + 6`).  These are the laws the measured endgame and a
  weakening closure would consume.
* `cutfree_le_of_settled` — **the measured class endgame**: every `Settled`
  derivation has a same-conclusion cut-free variant derivation whose `weight` is
  *no larger* than the original.  A closed cut falls to weight at most `4`; a
  rebuilt cut lands strictly below its node (`RelocStep.weight_lt`).  This is
  where the class's carried measure is consumed.
* `cutfree_of_settled` — **syntactic cut elimination on the class**: every
  `Settled` derivation has a same-conclusion variant derivation of `cutCount 0`.
  Closed cuts are replaced by `Discharge.der`; rebuilt cuts continue at the
  carried rebuild (`RelocStep.der`), whose acceptance is the constructor's
  recursive argument.  The induction is structural on the class; the weight
  bound is the quantitative shadow of the same recursion.
* `satCl_of_settled`, `satCl_le_of_settled`, `gderiv_of_settled` — the
  saturated and `GbMDL` endforms (`sderToFalse` lowering, as in
  `gderiv_of_badCutFree`), the saturated one again with the measure bound.
* `settled_of_cutfree` — cut-free derivations are settled (there is no cut node
  to justify), so the class contains the entire cut-free fragment.
* `settled_of_badCutFree`, `gderiv_of_badCutFree_via_settled` — **the
  composition with the v0.2.17 endgame**: the `BadCutFree` class (closed cuts
  only) is a sub-class; `sder_cutfree_of_badCutFree` lands in `Settled`, and the
  class endgame re-derives the same cut-free output.

### §3. The open cut is settled

The two-node rebuild is verified against the class:
`cutfree_derOpenCutSat`, `settled_derOpenCutSat` (`derOpenCutSat` is the
two-node `.sImpR`-over-`.ax`, `ssize_derOpenCutSat : ssize = 2`), and

* `settled_sderOpenCut` — **`sderOpenCut` itself lies in the class**, via
  `Settled.sCut_rebuilt` applied to `openCut_relocStep` and the settled rebuild.
  Its cut node is *not* closed (`not_discharge_open` import), so this is the
  rebuilt clause doing the work; `weight_derOpenCutSat_lt_sderOpenCut` is the
  `2 < 10` decrease.
* `gderiv_openCut` — the open cut's sequent `⊢ p → p` is cut-free derivable by
  the class endgame; `cutfree_openCut_le` adds the measure bound `≤ 10`.
* `badCutFree_congr`, `badCutFree_openCut` — **the closed-only class cannot
  reject the open cut at the `Der` level, and this is structural**: `Der true Γ Δ`
  is a proposition, so any two derivations of a sequent are equal by proof
  irrelevance and `BadCutFree` transports (`badCutFree_congr`).  The cut-free
  rewrite `derOpenCutFree` is in `BadCutFree`, hence so is `derOpenCut` itself.
  `BadCutFree` is a property of the *sequent*, not of the node; the `SDer`-level
  class is the one that can see the difference between a closed cut and a rebuilt
  one (its index is a `Type`).

### §4. The exact boundary and the residual shape

* `settled_sCut_iff` — **the exact characterization of a cut node**: a cut node
  is settled iff its conclusion is closed or it has a `RelocStep` whose target is
  settled.  This is the class's boundary, one level down:
  `Settled (sCut hc u v) ↔ Nonempty (Discharge true Γ Δ) ∨ ∃ R, Settled R.der`.
* `CutResidual` — **the residual shape**, mirroring `relocation_gap`: a cut node
  whose conclusion is not closed and every lighter same-conclusion derivation is
  unsettled.  `CutResidual.not_settled`, `settled_or_residual`,
  `settled_iff_not_residual` — every cut node is settled or residual, and the
  residual is exactly the complement of the class at cut nodes.
* `openCut_settled_boundary` — the boundary of the open cut, assembled: the
  conclusion is not closed, the parent is not a `ParentWrap`, both `CtxLe`
  hypotheses fail, and the `Der`-level cut is in `BadCutFree` *only by
  transport* — and yet the `SDer` cut node is settled, with a strictly lighter
  settled rebuild, no `CutResidual`, and a cut-free `GbMDL` derivation of its
  sequent.

## What remains, exactly

1. **No residual witness is constructed.**  `CutResidual` is the exact form a
   cut node must have to escape the class (`settled_iff_not_residual`), and it is
   *empty at the open cut* (`openCut_settled_boundary`).  Exhibiting an inhabited
   residual would exhibit a derivable sequent all of whose lighter same-conclusion
   variants are unsettled, i.e. a lower bound on cut-free proofs; that is a
   strengthening of cut elimination and is not mechanized here.
2. **The rebuild must be supplied.**  `Settled.sCut_rebuilt` consumes a
   `RelocStep`; it does not construct one.  For the open cut the supplied step is
   `GbMDLPromote.openCut_relocStep`; the other shapes named in `GbMDLPromote` §4
   (`not_ctxLe_*`) are precisely the ones for which no promotion supplies it.
3. **Closure under weakening is mechanized, but unconsumed.**  `settled_mono`
   (via `relocStep_mono`) shows the class survives context addition; the
   endgame below never needs it, because it already produces a derivation of the
   same sequent.  The closure certifies that `Settled` is a property of the
   derivation shape, not of a particular context presentation.  Congruence
   (`SDer.congr`, a two-sided weakening) follows but is not stated separately.
4. **`BadCutFree` cannot be used as a node-level filter.**  §3's
   `badCutFree_congr` shows the closed-only class is invariant under proof
   irrelevance at the `Der` level, so no theorem of the form
   "`¬ BadCutFree derOpenCut`" holds; the recorded `badCutFree_openCut` is the
   positive, kernel-checked statement.  Any future node-level classification of
   `Der` must be built on `SDer` (or on a reified derivation), as `Settled` is.
   This is also why `settled_of_badCutFree` is stated as an existence of a
   settled `SDer`, not as a translation of `h`.

## Build order

1. The class `Settled` (§1), then its weakening closure `relocStep_mono`,
   `settled_mono` (§1.1).
2. The measure's rule laws `weight_ax` … `weight_sCut` (§2.1), then the measured
   endgame `cutfree_le_of_settled` and the cut-free endgame `cutfree_of_settled`
   with the saturated and `GbMDL` endforms (§2.2), then cut-free membership
   (`settled_of_cutfree`) and the `BadCutFree` composition.
3. The open-cut instances (§3): `settled_derOpenCutSat`, `settled_sderOpenCut`,
   the endgame applications `cutfree_openCut` / `cutfree_openCut_le` /
   `gderiv_openCut`, and the `BadCutFree` transport facts.
4. The cut-node characterization `settled_sCut_iff`, the residual `CutResidual`
   and its dichotomy (§4), then the boundary assembly
   `openCut_settled_boundary`.

No `sorry`/`admit`/`native_decide` occurs; the only axioms are the permitted
`propext`, `Quot.sound`, `Classical.choice` (through the classical case splits of
§4).

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLOpenCut

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLPromote

/-! ## 1. The class: closed or rebuilt cut nodes -/

/-- `Settled`: the **repaired-cut class**.  Every cut node of the derivation is
either closed — a `Discharge` at its conclusion, the `BadCutFree` case — or
**rebuilt** — a `RelocStep` at the cut node whose target is itself settled.  The
premises of a settled cut node are not constrained: the rebuild replaces the
node, so they are discarded.  Every non-cut rule keeps its premises in the
class, unchanged. -/
inductive Settled : {Γ Δ : List Formula} → SDer true Γ Δ → Prop where
  | ax {Γ Δ : List Formula} {p : Nat} (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ) :
      Settled (.ax hp hq)
  | botL {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) : Settled (.botL hb)
  | sImpL {Γ Δ Γ₁ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Γ)
      (hsub : ∀ z ∈ Γ₁, z ∈ Γ)
      {s1 : SDer true Γ₁ (x :: Δ)} {s2 : SDer true (y :: Γ₁) Δ}
      (f1 : Settled s1) (f2 : Settled s2) : Settled (.sImpL hm hsub s1 s2)
  | sImpR {Γ Δ Δ₁ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Δ)
      (hsub : ∀ z ∈ Δ₁, z ∈ Δ) {s : SDer true (x :: Γ) (y :: Δ₁)}
      (f : Settled s) : Settled (.sImpR hm hsub s)
  | sFour {Γ Δ Γ₁ : List Formula} {b : Formula} (hm : Formula.box b ∈ Δ)
      (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) {s : SDer true Γ₁ [b]}
      (f : Settled s) : Settled (.sFour hm hsub s)
  | sT {Γ Δ Γ₁ : List Formula} {b : Formula} (hm : Formula.box b ∈ Γ)
      (hsub : ∀ z ∈ Γ₁, z ∈ Γ) {s : SDer true (b :: Γ₁) Δ}
      (f : Settled s) : Settled (.sT hm hsub s)
  | sMon {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
      (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
      {s1 : SDer true (φ :: Γ₁) [θ]} {s2 : SDer true (ψ :: Γ₁) [χ]}
      {s3 : SDer true (χ :: Γ₁) [ψ]}
      (f1 : Settled s1) (f2 : Settled s2) (f3 : Settled s3) :
      Settled (.sMon h1 h2 hsub s1 s2 s3)
  | sD1 {Γ Δ Γ₁ : List Formula} {φ ψ : Formula} (h1 : Formula.ob φ ψ ∈ Γ)
      (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) {s : SDer true (φ :: Γ₁) []}
      (f : Settled s) : Settled (.sD1 h1 hsub s)
  | sD2 {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
      (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
      {s1 : SDer true (φ :: θ :: Γ₁) []} {s2 : SDer true (ψ :: Γ₁) [χ]}
      {s3 : SDer true (χ :: Γ₁) [ψ]}
      (f1 : Settled s1) (f2 : Settled s2) (f3 : Settled s3) :
      Settled (.sD2 h1 h2 hsub s1 s2 s3)
  /-- A cut whose conclusion is closed: the `BadCutFree` case. -/
  | sCut_closed {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
      (d : Discharge true Γ Δ)
      (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) : Settled (.sCut hc u v)
  /-- A cut whose premises are replaced by a settled reconstruction: the
  relocation step is `R` (`RelocStep` carries the same conclusion, the strict
  `weight` decrease and the `SatCl`/`NoCopyAll` transport), and the obligation
  moves to its target `R.der`. -/
  | sCut_rebuilt {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
      (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
      (R : RelocStep (SDer.sCut hc u v)) (f : Settled R.der) :
      Settled (.sCut hc u v)

/-! ### 1.1 Closure under weakening

Context addition is admissible for the class: rules re-fire their premises, a
closed cut transports its `Discharge` (`discharge_mono`), and a rebuilt cut
transports its relocation step (`relocStep_mono`).  The two components of the
measure are mono-invariant, so the strict decrease survives. -/

/-- A relocation step transports along weakening: weaken the target, and the
strict `weight` decrease is preserved because `cutCount` and `ssize` are. -/
def relocStep_mono {c : Bool} {Γ Δ Γ' Δ' : List Formula} {t : SDer c Γ Δ}
    (R : RelocStep t) (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    RelocStep (SDer.mono t hΓ hΔ) where
  der := SDer.mono R.der hΓ hΔ
  weight_lt := by
    simp only [weight, cutCount_mono R.der hΓ hΔ, ssize_mono R.der hΓ hΔ,
      cutCount_mono t hΓ hΔ, ssize_mono t hΓ hΔ]
    exact R.weight_lt
  satCl := fun h =>
    (satCl_mono_iff R.der hΓ hΔ).mpr (R.satCl ((satCl_mono_iff t hΓ hΔ).mp h))
  noCopyAll := fun S h =>
    (noCopyAll_mono_iff R.der hΓ hΔ).mpr
      (R.noCopyAll S ((noCopyAll_mono_iff t hΓ hΔ).mp h))

/-- **The class is closed under weakening.**  A settled derivation weakened to a
larger context is settled. -/
theorem settled_mono {Γ Δ : List Formula} {t : SDer true Γ Δ} (hs : Settled t) :
    ∀ {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
      Settled (SDer.mono t hΓ hΔ) := by
  induction hs with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; exact .ax (hΓ _ hp) (hΔ _ hq)
  | botL hb => intro Γ' Δ' hΓ hΔ; exact .botL (Γ := Γ') (Δ := Δ') (hΓ _ hb)
  | sImpL hm hsub f1 f2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      exact .sImpL (Γ := Γ') (Δ := Δ') (hΓ _ hm) (fun z hz => hΓ z (hsub z hz))
        (ih1 (fun z hz => hz) (sub_cons hΔ))
        (ih2 (sub_cons (fun z hz => hz)) hΔ)
  | sImpR hm hsub f ih =>
      intro Γ' Δ' hΓ hΔ
      exact .sImpR (Γ := Γ') (Δ := Δ') (hΔ _ hm) (fun z hz => hΔ z (hsub z hz))
        (ih (sub_cons hΓ) (fun z hz => hz))
  | sFour hm hsub f ih =>
      intro Γ' Δ' hΓ hΔ
      exact .sFour (Γ := Γ') (Δ := Δ') (hΔ _ hm) (fun z hz => boxes_sub hΓ z (hsub z hz))
        (ih (fun z hz => hz) (fun z hz => hz))
  | sT hm hsub f ih =>
      intro Γ' Δ' hΓ hΔ
      exact .sT (Γ := Γ') (Δ := Δ') (hΓ _ hm) (fun z hz => hΓ z (hsub z hz))
        (ih (sub_cons (fun z hz => hz)) hΔ)
  | sMon h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      exact .sMon (Γ := Γ') (Δ := Δ') (hΓ _ h1) (hΔ _ h2)
        (fun z hz => boxes_sub hΓ z (hsub z hz))
        (ih1 (fun z hz => hz) (fun z hz => hz))
        (ih2 (fun z hz => hz) (fun z hz => hz))
        (ih3 (fun z hz => hz) (fun z hz => hz))
  | sD1 h1 hsub f ih =>
      intro Γ' Δ' hΓ hΔ
      exact .sD1 (Γ := Γ') (Δ := Δ') (hΓ _ h1) (fun z hz => boxes_sub hΓ z (hsub z hz))
        (ih (fun z hz => hz) (fun z hz => hz))
  | sD2 h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      exact .sD2 (Γ := Γ') (Δ := Δ') (hΓ _ h1) (hΓ _ h2)
        (fun z hz => boxes_sub hΓ z (hsub z hz))
        (ih1 (fun z hz => hz) (fun z hz => hz))
        (ih2 (fun z hz => hz) (fun z hz => hz))
        (ih3 (fun z hz => hz) (fun z hz => hz))
  | sCut_closed hc d u v =>
      intro Γ' Δ' hΓ hΔ
      exact .sCut_closed hc (discharge_mono ⟨hΓ, hΔ⟩ d) _ _
  | sCut_rebuilt hc u v R f ih =>
      intro Γ' Δ' hΓ hΔ
      exact .sCut_rebuilt hc _ _ (relocStep_mono R hΓ hΔ) (ih hΓ hΔ)

/-! ## 2. The endgame: cut elimination on the class -/

/-! ### 2.1 The rule laws of the termination measure

`weight` is `GbMDLInputSat`'s relocation measure `5 * cutCount + ssize`.  These
are its recursion equations, used by the measured endgame below (they are also
the laws a weakening closure would need, see "What remains"). -/

theorem weight_ax {Γ Δ : List Formula} {p : Nat} {h1 : Formula.atom p ∈ Γ}
    {h2 : Formula.atom p ∈ Δ} {c : Bool} :
    weight (SDer.ax h1 h2 : SDer c Γ Δ) = 1 := by
  simp [weight]

theorem weight_botL {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} {c : Bool} :
    weight (SDer.botL hb : SDer c Γ Δ) = 1 := by
  simp [weight]

theorem weight_sImpL {c : Bool} {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ} :
    weight (SDer.sImpL hm hsub s1 s2 : SDer c Γ Δ) = weight s1 + weight s2 + 1 := by
  simp only [weight, cutCount_sImpL, ssize_sImpL]
  omega

theorem weight_sImpR {c : Bool} {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)} :
    weight (SDer.sImpR hm hsub s : SDer c Γ Δ) = weight s + 1 := by
  simp only [weight, cutCount_sImpR, ssize_sImpR]
  omega

theorem weight_sFour {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c Γ₁ [b]} :
    weight (SDer.sFour hm hsub s : SDer c Γ Δ) = weight s + 1 := by
  simp only [weight, cutCount_sFour, ssize_sFour]
  omega

theorem weight_sT {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ} :
    weight (SDer.sT hm hsub s : SDer c Γ Δ) = weight s + 1 := by
  simp only [weight, cutCount_sT, ssize_sT]
  omega

theorem weight_sMon {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    weight (SDer.sMon h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) =
      weight s1 + weight s2 + weight s3 + 1 := by
  simp only [weight, cutCount_sMon, ssize_sMon]
  omega

theorem weight_sD1 {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []} :
    weight (SDer.sD1 (Δ := Δ) h1 hsub s : SDer c Γ Δ) = weight s + 1 := by
  simp only [weight, cutCount_sD1, ssize_sD1]
  omega

theorem weight_sD2 {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    weight (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) =
      weight s1 + weight s2 + weight s3 + 1 := by
  simp only [weight, cutCount_sD2, ssize_sD2]
  omega

theorem weight_sCut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} :
    weight (SDer.sCut hc u v) = weight u + weight v + 6 := by
  simp only [weight, cutCount_sCut hc, ssize_sCut]
  omega

/-! ### 2.2 The measured endgame -/

/-- **The measured class endgame.**  Every settled derivation has a
same-conclusion cut-free variant derivation that is no heavier than the original:
a closed cut falls to weight at most `4` (`Discharge` derivations have size at
most `4`), while a rebuilt cut lands strictly below its node by
`RelocStep.weight_lt`.  This is where the relocation measure carried by the
class is consumed. -/
theorem cutfree_le_of_settled {Γ Δ : List Formula} {t : SDer true Γ Δ} (hs : Settled t) :
    ∃ s : SDer true Γ Δ, cutCount s = 0 ∧ weight s ≤ weight t := by
  induction hs with
  | ax hp hq => exact ⟨.ax hp hq, rfl, by simp [weight]⟩
  | botL hb => exact ⟨.botL hb, rfl, by simp [weight]⟩
  | sImpL hm hsub f1 f2 ih1 ih2 =>
      obtain ⟨s1, hc1, hw1⟩ := ih1
      obtain ⟨s2, hc2, hw2⟩ := ih2
      refine ⟨.sImpL hm hsub s1 s2, by simp [hc1, hc2], ?_⟩
      simp only [weight, cutCount_sImpL, ssize_sImpL] at hw1 hw2 ⊢
      omega
  | sImpR hm hsub f ih =>
      obtain ⟨s, hc, hw⟩ := ih
      refine ⟨.sImpR hm hsub s, by simp [hc], ?_⟩
      simp only [weight, cutCount_sImpR, ssize_sImpR] at hw ⊢
      omega
  | sFour hm hsub f ih =>
      obtain ⟨s, hc, hw⟩ := ih
      refine ⟨.sFour hm hsub s, by simp [hc], ?_⟩
      simp only [weight, cutCount_sFour, ssize_sFour] at hw ⊢
      omega
  | sT hm hsub f ih =>
      obtain ⟨s, hc, hw⟩ := ih
      refine ⟨.sT hm hsub s, by simp [hc], ?_⟩
      simp only [weight, cutCount_sT, ssize_sT] at hw ⊢
      omega
  | sMon h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      obtain ⟨s1, hc1, hw1⟩ := ih1
      obtain ⟨s2, hc2, hw2⟩ := ih2
      obtain ⟨s3, hc3, hw3⟩ := ih3
      refine ⟨.sMon h1 h2 hsub s1 s2 s3, by simp [hc1, hc2, hc3], ?_⟩
      simp only [weight, cutCount_sMon, ssize_sMon] at hw1 hw2 hw3 ⊢
      omega
  | sD1 h1 hsub f ih =>
      obtain ⟨s, hc, hw⟩ := ih
      refine ⟨.sD1 h1 hsub s, by simp [hc], ?_⟩
      simp only [weight, cutCount_sD1, ssize_sD1] at hw ⊢
      omega
  | sD2 h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      obtain ⟨s1, hc1, hw1⟩ := ih1
      obtain ⟨s2, hc2, hw2⟩ := ih2
      obtain ⟨s3, hc3, hw3⟩ := ih3
      refine ⟨.sD2 h1 h2 hsub s1 s2 s3, by simp [hc1, hc2, hc3], ?_⟩
      simp only [weight, cutCount_sD2, ssize_sD2] at hw1 hw2 hw3 ⊢
      omega
  | sCut_closed hc d u v =>
      refine ⟨d.der, cutCount_discharge d, ?_⟩
      have h1 : weight d.der ≤ 4 := by
        have hle := ssize_discharge_le d
        simp only [weight, cutCount_discharge d]
        omega
      have h2 : 8 ≤ weight (SDer.sCut hc u v) := by
        have h3 := ssize_pos u
        have h4 := ssize_pos v
        simp only [weight, cutCount_sCut hc, ssize_sCut]
        omega
      omega
  | sCut_rebuilt hc u v R f ih =>
      obtain ⟨s, hc', hw⟩ := ih
      exact ⟨s, hc', by have := R.weight_lt; omega⟩

/-- **Syntactic cut elimination on the repaired-cut class.**  Every `Settled`
derivation has a same-conclusion variant derivation with no cut node.  Closed
cuts become `Discharge.der`; rebuilt cuts continue at the carried `RelocStep.der`
(accepted by hypothesis); every other rule is re-fired with its identity tail.
No semantic ingredient is used. -/
theorem cutfree_of_settled {Γ Δ : List Formula} {t : SDer true Γ Δ} (hs : Settled t) :
    ∃ s : SDer true Γ Δ, cutCount s = 0 := by
  obtain ⟨s, hc, _⟩ := cutfree_le_of_settled hs
  exact ⟨s, hc⟩

/-- The saturated endform of the class: every settled derivation has a
same-conclusion `SatCl` variant derivation. -/
theorem satCl_of_settled {Γ Δ : List Formula} {t : SDer true Γ Δ} (hs : Settled t) :
    ∃ s : SDer true Γ Δ, SatCl s := by
  obtain ⟨s, h⟩ := cutfree_of_settled hs
  exact ⟨s, satCl_of_cutfree s h⟩

/-- The `GbMDL` endform of the class: every settled derivation is cut-free
derivable in the cumulative calculus.  The lowering is `sderToFalse`, exactly as
in `gderiv_of_badCutFree`. -/
theorem gderiv_of_settled {Γ Δ : List Formula} {t : SDer true Γ Δ} (hs : Settled t) :
    GDeriv Γ Δ := by
  obtain ⟨s, h⟩ := cutfree_of_settled hs
  exact (sderToFalse s h).toDer

/-- Cut-free derivations are settled: there is no cut node to justify, so the
class contains the whole cut-free fragment. -/
theorem settled_of_cutfree : {Γ Δ : List Formula} → (t : SDer true Γ Δ) →
    cutCount t = 0 → Settled t
  | _, _, .ax hp hq, _ => .ax hp hq
  | Γ, Δ, .botL hb, _ => .botL (Γ := Γ) (Δ := Δ) hb
  | _, _, .sImpL hm hsub s1 s2, h =>
      .sImpL hm hsub
        (settled_of_cutfree s1 (by have h' := h; rw [cutCount_sImpL] at h'; omega))
        (settled_of_cutfree s2 (by have h' := h; rw [cutCount_sImpL] at h'; omega))
  | _, _, .sImpR hm hsub s, h =>
      .sImpR hm hsub
        (settled_of_cutfree s (by have h' := h; rw [cutCount_sImpR] at h'; omega))
  | _, _, .sFour hm hsub s, h =>
      .sFour hm hsub
        (settled_of_cutfree s (by have h' := h; rw [cutCount_sFour] at h'; omega))
  | _, _, .sT hm hsub s, h =>
      .sT hm hsub
        (settled_of_cutfree s (by have h' := h; rw [cutCount_sT] at h'; omega))
  | _, _, .sMon h1 h2 hsub s1 s2 s3, h =>
      .sMon h1 h2 hsub
        (settled_of_cutfree s1 (by have h' := h; rw [cutCount_sMon] at h'; omega))
        (settled_of_cutfree s2 (by have h' := h; rw [cutCount_sMon] at h'; omega))
        (settled_of_cutfree s3 (by have h' := h; rw [cutCount_sMon] at h'; omega))
  | Γ, Δ, .sD1 h1 hsub s, h =>
      .sD1 (Γ := Γ) (Δ := Δ) h1 hsub
        (settled_of_cutfree s (by have h' := h; rw [cutCount_sD1] at h'; omega))
  | Γ, Δ, .sD2 h1 h2 hsub s1 s2 s3, h =>
      .sD2 (Γ := Γ) (Δ := Δ) h1 h2 hsub
        (settled_of_cutfree s1 (by have h' := h; rw [cutCount_sD2] at h'; omega))
        (settled_of_cutfree s2 (by have h' := h; rw [cutCount_sD2] at h'; omega))
        (settled_of_cutfree s3 (by have h' := h; rw [cutCount_sD2] at h'; omega))
  | _, _, .sCut hc s1 s2, h => by
      rw [cutCount_sCut hc] at h
      omega

/-- **The v0.2.17 endgame composes with the class.**  A `BadCutFree` derivation
(closed cuts only) is cut-free by `sder_cutfree_of_badCutFree`, and its cut-free
output is settled by `settled_of_cutfree`.  So the closed-only class is a
sub-class of the repaired-cut class, and the same endgame reaches it. -/
theorem settled_of_badCutFree {Γ Δ : List Formula} {h : Der true Γ Δ}
    (hb : BadCutFree h) : ∃ s : SDer true Γ Δ, Settled s := by
  obtain ⟨s, hs⟩ := sder_cutfree_of_badCutFree hb
  exact ⟨s, settled_of_cutfree s hs⟩

/-- **The v0.2.17 endgame re-derived through the class**: a `BadCutFree`
derivation is settled by `settled_of_badCutFree`, and the class endgame produces
the cut-free `GbMDL` derivation. -/
theorem gderiv_of_badCutFree_via_settled {Γ Δ : List Formula} {h : Der true Γ Δ}
    (hb : BadCutFree h) : GDeriv Γ Δ := by
  obtain ⟨s, hs⟩ := settled_of_badCutFree hb
  exact gderiv_of_settled hs

/-- The measured saturated endform: a settled derivation has a same-conclusion
`SatCl` variant derivation that is no heavier. -/
theorem satCl_le_of_settled {Γ Δ : List Formula} {t : SDer true Γ Δ} (hs : Settled t) :
    ∃ s : SDer true Γ Δ, SatCl s ∧ weight s ≤ weight t := by
  obtain ⟨s, hcut, hw⟩ := cutfree_le_of_settled hs
  exact ⟨s, satCl_of_cutfree s hcut, hw⟩

/-! ## 3. The open cut, settled by reconstruction -/

/-- The two-node rebuild `derOpenCutSat` (`→R` over `ax`) has size two — the
"two-node" shape of the reconstruction. -/
theorem ssize_derOpenCutSat : ssize derOpenCutSat = 2 := by
  simp [derOpenCutSat]

/-- The rebuild is cut-free: `cutCount derOpenCutSat = 0`. -/
theorem cutfree_derOpenCutSat : cutCount derOpenCutSat = 0 := by
  simp [derOpenCutSat]

/-- Hence the rebuild is settled (the cut-free clause of §2). -/
theorem settled_derOpenCutSat : Settled derOpenCutSat :=
  settled_of_cutfree derOpenCutSat cutfree_derOpenCutSat

/-- The weight decrease carried by the reconstruction: `2 < 10`. -/
theorem weight_derOpenCutSat_lt_sderOpenCut :
    weight derOpenCutSat < weight sderOpenCut := by
  rw [weight_sderOpenCut, weight_derOpenCutSat]
  omega

/-- **The open cut lies in the repaired-cut class.**  Its conclusion is not
closed (`not_discharge_openCut`), so the closed clause is unavailable; the
rebuilt clause applies with the supplied `openCut_relocStep` and the settled
two-node rebuild `derOpenCutSat`. -/
theorem settled_sderOpenCut : Settled sderOpenCut :=
  Settled.sCut_rebuilt rfl sderOpenCutLeft sderOpenCutRight openCut_relocStep
    (show Settled openCut_relocStep.der from settled_derOpenCutSat)

/-- The class endgame applied to the open cut: its sequent has a cut-free
variant derivation. -/
theorem cutfree_openCut : ∃ s : SDer true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)],
    cutCount s = 0 :=
  cutfree_of_settled settled_sderOpenCut

/-- The open cut's sequent `⊢ p → p` is cut-free derivable in `GbMDL`. -/
theorem gderiv_openCut : GDeriv [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  gderiv_of_settled settled_sderOpenCut

/-- The measured form at the open cut: the extraction is cut-free and no heavier
than `10 = weight sderOpenCut`. -/
theorem cutfree_openCut_le :
    ∃ s : SDer true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)],
      cutCount s = 0 ∧ weight s ≤ 10 := by
  obtain ⟨s, hc, hw⟩ := cutfree_le_of_settled settled_sderOpenCut
  exact ⟨s, hc, by have := weight_sderOpenCut; omega⟩

/-- A cut-free cumulative derivation of the open cut's sequent: `→R` over `ax`
at the `Der` level. -/
abbrev derOpenCutFree : Der true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  .impR (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
    (a := Formula.atom 0) (b := Formula.atom 0) (by decide)
    (.ax (p := 0) (Γ := [Formula.atom 0])
      (Δ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)]) (by decide) (by decide))

/-- The cut-free rewrite lies in the closed-only class, by its two leaf
constructors. -/
theorem badCutFree_derOpenCutFree : BadCutFree derOpenCutFree :=
  .impR (x := Formula.atom 0) (y := Formula.atom 0) (by decide)
    (.ax (p := 0) (by decide) (by decide))

/-- **`BadCutFree` is a property of the sequent, not of the derivation.**  Its
index is a proof of the proposition `Der true Γ Δ`, so any two derivations of
`[Γ Δ]` are equal by proof irrelevance and the class transports.  This is the
structural reason the closed-only class cannot exclude a specific cut *node*:
the `SDer` class below is the level at which nodes are distinguishable. -/
theorem badCutFree_congr {Γ Δ : List Formula} (d d' : Der true Γ Δ) :
    BadCutFree d ↔ BadCutFree d' := by
  rw [Subsingleton.elim d d']

/-- **The open cut is in the closed-only class — by transport, not by shape.**
`derOpenCut`'s own cut node is not closed, but `BadCutFree` sees only the
sequent (whose cut-free rewrite `derOpenCutFree` is in the class).  This is why
the extended class is built over `SDer`, where `Settled.sCut_rebuilt` genuinely
distinguishes the open cut's node from a closed one. -/
theorem badCutFree_openCut : BadCutFree derOpenCut :=
  (badCutFree_congr derOpenCut derOpenCutFree).mpr badCutFree_derOpenCutFree

/-! ## 4. The exact boundary and the residual shape -/

/-- **The exact boundary of a cut node.**  A cut node is settled precisely when
its conclusion is closed or it carries a relocation step to a settled derivation.
The two disjuncts are the two constructors; the other nine constructors cannot
conclude a cut node. -/
theorem settled_sCut_iff {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    Settled (SDer.sCut hc u v) ↔
      Nonempty (Discharge true Γ Δ) ∨
        ∃ R : RelocStep (SDer.sCut hc u v), Settled R.der := by
  constructor
  · intro hs
    cases hs with
    | sCut_closed hc' d u' v' => exact Or.inl ⟨d⟩
    | sCut_rebuilt hc' u' v' R f => exact Or.inr ⟨R, f⟩
  · rintro (hd | ⟨R, f⟩)
    · obtain ⟨d⟩ := hd
      exact .sCut_closed hc d u v
    · exact .sCut_rebuilt hc u v R f

/-- **The residual shape**, mirroring `relocation_gap`: a cut node whose
conclusion is not closed and none of whose lighter same-conclusion relocations is
settled.  This is the exact form a cut must have to escape the class
(`settled_iff_not_residual`); it is empty at the open cut
(`openCut_settled_boundary`). -/
structure CutResidual {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) : Prop where
  /-- The cut conclusion is not closed. -/
  not_closed : ¬ Nonempty (Discharge true Γ Δ)
  /-- No relocation of the cut node has a settled target. -/
  no_rebuild : ∀ R : RelocStep (SDer.sCut hc u v), ¬ Settled R.der

/-- A residual cut node is not settled. -/
theorem CutResidual.not_settled {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (h : CutResidual hc u v) : ¬ Settled (SDer.sCut hc u v) := by
  intro hs
  rcases (settled_sCut_iff hc u v).mp hs with hd | ⟨R, hR⟩
  · exact h.not_closed hd
  · exact h.no_rebuild R hR

/-- **Dichotomy at a cut node**: every cut node is settled or of the residual
shape.  This is the class's exact coverage statement, one cut at a time. -/
theorem settled_or_residual {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    Settled (SDer.sCut hc u v) ∨ CutResidual hc u v := by
  by_cases hd : Nonempty (Discharge true Γ Δ)
  · exact Or.inl ((settled_sCut_iff hc u v).mpr (Or.inl hd))
  · by_cases hr : ∃ R : RelocStep (SDer.sCut hc u v), Settled R.der
    · exact Or.inl ((settled_sCut_iff hc u v).mpr (Or.inr hr))
    · exact Or.inr ⟨hd, fun R hS => hr ⟨R, hS⟩⟩

/-- **The class is exactly the complement of the residual at cut nodes**: a cut
node is settled iff it is not in the residual shape. -/
theorem settled_iff_not_residual {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    Settled (SDer.sCut hc u v) ↔ ¬ CutResidual hc u v := by
  constructor
  · intro hs hR
    exact hR.not_settled hs
  · intro h
    by_cases hd : Nonempty (Discharge true Γ Δ)
    · exact (settled_sCut_iff hc u v).mpr (Or.inl hd)
    · by_cases hr : ∃ R : RelocStep (SDer.sCut hc u v), Settled R.der
      · exact (settled_sCut_iff hc u v).mpr (Or.inr hr)
      · exact absurd ⟨hd, fun R hS => hr ⟨R, hS⟩⟩ h

/-- The open cut carries no residual: the rebuilt disjunct holds. -/
theorem not_residual_openCut :
    ¬ CutResidual (a := Formula.atom 0) rfl sderOpenCutLeft sderOpenCutRight :=
  fun hR => hR.not_settled settled_sderOpenCut

/-- **The boundary of the open cut, kernel-checked.**  Everything that fails —
closedness, promotion, both context relations, membership in the closed-only
class — and everything that holds — membership in the repaired-cut class, a
strictly lighter settled rebuild, the absence of a residual, and the cut-free
`GbMDL` derivation of the sequent.  This mirrors `GbMDLPromote.openCut_boundary`,
with the new class providing the positive half. -/
theorem openCut_settled_boundary :
    (¬ Nonempty (Discharge true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)])) ∧
      BadCutFree derOpenCut ∧
      (¬ ParentWrap (fun u : SDer true []
          [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] =>
        SDer.sCut (Γ := []) (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
          (a := Formula.atom 0) rfl u sderOpenCutRight)) ∧
      (¬ CtxLe [] [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] []
        [Formula.imp (Formula.atom 0) (Formula.atom 0)]) ∧
      (¬ CtxLe [Formula.atom 0] [Formula.atom 0] []
        [Formula.imp (Formula.atom 0) (Formula.atom 0)]) ∧
      Settled sderOpenCut ∧
      (∃ R : RelocStep sderOpenCut, Settled R.der) ∧
      (¬ CutResidual (a := Formula.atom 0) rfl sderOpenCutLeft sderOpenCutRight) ∧
      GDeriv [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  ⟨not_discharge_open, badCutFree_openCut, not_parentWrap_openCut, not_ctxLe_cut,
    not_ctxLe_sImpR, settled_sderOpenCut,
    ⟨openCut_relocStep,
      (show Settled openCut_relocStep.der from settled_derOpenCutSat)⟩,
    not_residual_openCut, gderiv_openCut⟩

end Scripture.Vedic.GbMDLOpenCut
