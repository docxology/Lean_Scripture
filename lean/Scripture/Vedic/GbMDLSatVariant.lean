import Scripture.Vedic.GbMDLCutRank

/-!
# Layer 3 — GbMDL: the saturated (context-parametric) variant

`Scripture.Vedic.GbMDLCutRank` closes the reified rank-zero base, every
obligation principal clash, and the rank-step assembly of syntactic cut
elimination for `GbMDL`, and then isolates two commutation principles —
principal copying (`principal_copy_blocks`) and boxed-context erasure
(`tder_strengthening_false`, `box_context_erasure_false`) — which are both
*false* as stated.  The cumulative calculus cannot permute a cut past its
copying rules without a strengthening step.

This module takes the Lellmann–Pattinson exit at the level of the calculus:
instead of permuting cuts through the *cumulative* rules, it defines a
**saturated context-parametric variant** `SDer` in which

* every conclusion context is a parameter governed by a membership hypothesis
  (so the conclusion is never forced to be a cons);
* every premiss is stated over an explicit *tail* context related to the
  conclusion by a subset hypothesis;
* the `→L`, `→R`, `T` rules are therefore **non-cumulative**: they do not copy
  their principal formula into the premiss.

With the principal no longer sitting in the premisses, both obstructions
recorded in `GbMDLCutRank` disappear *at the level of the rule statements*:
`SDer.mono`/`SDer.congr` are structural, and a cut never has to recover a copied
principal from a premiss.

## What is proved

* `SDer` — the saturated variant (rules `sImpL`, `sImpR`, `sFour`, `sT`,
  `sMon`, `sD1`, `sD2`, `sCut`, `ax`, `botL`), `Type`-valued so that the
  structural measures are ordinary functions: `ssize`, `scrk`, the recursion
  equations `ssize_*`/`scrk_*`, `ssize_pos` and the subderivation bounds
  `ssize_*_lt`.

* `SDer.mono`, `SDer.congr` — weakening and context congruence are
  **structural** (conclusions are parameters), with the invariance lemmas
  `ssize_mono`, `scrk_mono`, `ssize_congr`, `scrk_congr`.

* `SDer.toDer`, `der_to_sder`, `deriv_iff`, `SDer.sound` — the variant is
  **equivalent** to the cumulative calculus at the level of derivability
  (`Der c Γ Δ ↔ Nonempty (SDer c Γ Δ)`) and is sound (`SValid`).  The forward
  map weakens each premiss along its tail inclusion; the backward map realises
  each cumulative rule with the conclusion context as its own tail.  So the
  variant is not a restriction.

* `NoCopy`, `NoCopy_mono`, `NoCopy_congr` — the *saturation* condition: every
  explicit tail avoids the cut formula.  This is the "principal formulae are
  not copied into the premisses" criterion, stable under weakening and
  congruence.

* `SDer.merge` (`ssize_merge`, `scrk_merge`) — the **context-merging
  multicut**: from `Γ₁ ⇒ a, Δ₁` and `a, Γ₂ ⇒ Δ₂` obtain `Γ₁ Γ₂ ⇒ Δ₁ Δ₂`, with
  cut rank `max (max (scrk s₁) (scrk s₂)) (rank a)`.  This is the multicut
  reduction that removes the size-increase problem of the naive same-context
  permutation.  `smonMerged`, `sd1Merged`, `sd2Merged` re-fire the obligation
  rules at the merged boxed context (with `scrk_*` equations).

* `smon_mon_clash`, `smon_d1_clash`, `smon_d2_clash_of_mem`,
  `smon_d2_clash_of_second_eq`, `smon_d2_clash_of_eq` — **every obligation
  principal clash**, ported to the variant at cut rank `k+1`.  They are closed
  by *retained* subformula cuts: `rank θ ≤ k` whenever `rank O(θ/χ) = k+1`, so
  the resulting cut rank stays `≤ k` without any further elimination.

* `sfour_st_clash` — the `4`/`T` principal clash: one retained cut on the
  subformula `b` (`SDer.merge`) plus weakening into the merged sequent, with
  cut rank `max (max (scrk A) (scrk B)) (rank b)`.  Since `rank b ≤ k` when
  `rank (□b) = k+1`, this is the rank-preserving reduction of the `4`/`T` pair.

* The permutation toolkit the clashes use: `subset_cons_append_cons`,
  `subset_cons_append_dup`, `subset_cons_append_self`, `mem_cons_append_cons`
  (membership-form context permutations) and `mem_of_sub_cons_of_not_mem`
  (saturation drops the principal from a tail inclusion).

## What remains, build-ordered, and why the refuted principles force this route

1. **The full rank step for `SDer`** (an analogue of `CutElim (k+1)`: a cut of
   rank `k+1` between derivations of cut rank `≤ k` and saturated tails
   eliminates into the merged sequent at cut rank `≤ k`).  All the ingredients
   are present in this module and the case closure is designed as follows:
   `imp`/`imp` is two retained subformula cuts `x`, `y` (their ranks are `≤ k`
   by `rank_imp`); `4`/`4` and `4`/`O` are **re-firings**: saturation gives
   `□b ∉ T` and `T ⊆ □b :: boxes Γ₂`, hence `T ⊆ boxes Γ₂`
   (`mem_of_sub_cons_of_not_mem`), so rule `4` is re-fired at the merged boxed
   context `boxes Γ₁ ++ boxes Γ₂` instead of cutting; `4`/`T` is one retained
   cut on the subformula `b`; the obligations are the five clashes above; and a
   cut past a *nested* cut is commuted with `SDer.merge` and a retained cut on
   the inner formula.  What is missing is the assembly of the full rule-pair
   case matrix and the corresponding size induction.

2. **Iterating the rank step.**  Full elimination additionally needs
   saturation (`NoCopy`) to be *preserved* by the transformation, since the
   transformed derivations must again lie in the fragment where the rank step
   applies.  The transformed derivations are built from premisses of the input,
   but the preservation argument itself is not mechanised here.

3. **Why the route is forced.**  The bridge from arbitrary cumulative
   derivations to the saturated fragment cannot be a weakening: `deriv_iff`
   produces variant derivations whose tails are the full (copied) contexts, and
   removing such a copy is *strengthening*, which is refuted already at
   `principal_copy_blocks` and `tder_strengthening_false`.  Likewise the
   boxed-context erasure that the cumulative `4`-permutation would need is
   false (`box_context_erasure_false`).  Hence the LP-style saturated subcalculus
   is not a convenience but the exact place where the commutation lemmas are
   replaced by a rule-level discipline: the variant's equivalence is
   derivability-level (no strengthening), its multicut absorbs context merging,
   and the obligation clashes are genuine theorems in the fragment.

No `sorry`/`admit`/`axiom` is used; every declaration below is kernel-checked
and uses only the permitted axioms through the imported modules.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLSatVariant

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL

/-! ## 1. The saturated context-parametric variant -/

/-- Reified derivations of the saturated variant.  Every rule is
*context-parametric*: its conclusion contexts are parameters, each premiss is
stated over an explicit tail related to the conclusion by membership, and the
non-cumulative `sImpL`, `sImpR`, `sT` rules do **not** copy their principal into
the premiss. -/
inductive SDer (c : Bool) : List Formula → List Formula → Type where
  /-- Atomic initial sequent. -/
  | ax {Γ Δ : List Formula} {p : Nat} :
      Formula.atom p ∈ Γ → Formula.atom p ∈ Δ → SDer c Γ Δ
  /-- `⊥` on the left. -/
  | botL {Γ Δ : List Formula} : Formula.bot ∈ Γ → SDer c Γ Δ
  /-- Non-cumulative `→L`: premisses over the tail `Γ₁`, which need not contain
  the principal `x → y`. -/
  | sImpL {Γ Δ Γ₁ : List Formula} {x y : Formula} :
      Formula.imp x y ∈ Γ → (∀ z ∈ Γ₁, z ∈ Γ) →
      SDer c Γ₁ (x :: Δ) → SDer c (y :: Γ₁) Δ → SDer c Γ Δ
  /-- Non-cumulative `→R`. -/
  | sImpR {Γ Δ Δ₁ : List Formula} {x y : Formula} :
      Formula.imp x y ∈ Δ → (∀ z ∈ Δ₁, z ∈ Δ) →
      SDer c (x :: Γ) (y :: Δ₁) → SDer c Γ Δ
  /-- Rule `4`: the premiss lives over a tail of the boxed conclusion context. -/
  | sFour {Γ Δ Γ₁ : List Formula} {b : Formula} :
      Formula.box b ∈ Δ → (∀ z ∈ Γ₁, z ∈ boxes Γ) →
      SDer c Γ₁ [b] → SDer c Γ Δ
  /-- Non-cumulative `T`. -/
  | sT {Γ Δ Γ₁ : List Formula} {b : Formula} :
      Formula.box b ∈ Γ → (∀ z ∈ Γ₁, z ∈ Γ) →
      SDer c (b :: Γ₁) Δ → SDer c Γ Δ
  /-- `Mon` at a boxed tail. -/
  | sMon {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula} :
      Formula.ob φ ψ ∈ Γ → Formula.ob θ χ ∈ Δ → (∀ z ∈ Γ₁, z ∈ boxes Γ) →
      SDer c (φ :: Γ₁) [θ] → SDer c (ψ :: Γ₁) [χ] → SDer c (χ :: Γ₁) [ψ] →
      SDer c Γ Δ
  /-- `D₁` at a boxed tail. -/
  | sD1 {Γ Δ Γ₁ : List Formula} {φ ψ : Formula} :
      Formula.ob φ ψ ∈ Γ → (∀ z ∈ Γ₁, z ∈ boxes Γ) →
      SDer c (φ :: Γ₁) [] → SDer c Γ Δ
  /-- `D₂` at a boxed tail. -/
  | sD2 {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula} :
      Formula.ob φ ψ ∈ Γ → Formula.ob θ χ ∈ Γ → (∀ z ∈ Γ₁, z ∈ boxes Γ) →
      SDer c (φ :: θ :: Γ₁) [] → SDer c (ψ :: Γ₁) [χ] → SDer c (χ :: Γ₁) [ψ] →
      SDer c Γ Δ
  /-- The cut rule, with shared contexts. -/
  | sCut {Γ Δ : List Formula} {a : Formula} : c = true →
      SDer c Γ (a :: Δ) → SDer c (a :: Γ) Δ → SDer c Γ Δ

/-- Number of rule nodes of a variant derivation. -/
def ssize {c : Bool} : {Γ Δ : List Formula} → SDer c Γ Δ → Nat
  | _, _, .ax _ _ => 1
  | _, _, .botL _ => 1
  | _, _, .sImpL _ _ s1 s2 => ssize s1 + ssize s2 + 1
  | _, _, .sImpR _ _ s => ssize s + 1
  | _, _, .sFour _ _ s => ssize s + 1
  | _, _, .sT _ _ s => ssize s + 1
  | _, _, .sMon _ _ _ s1 s2 s3 => ssize s1 + ssize s2 + ssize s3 + 1
  | _, _, .sD1 _ _ s => ssize s + 1
  | _, _, .sD2 _ _ _ s1 s2 s3 => ssize s1 + ssize s2 + ssize s3 + 1
  | _, _, .sCut _ s1 s2 => ssize s1 + ssize s2 + 1

/-- Cut rank: the maximum of `rank a` over the cut nodes, `0` if there are
none. -/
def scrk : {Γ Δ : List Formula} → SDer true Γ Δ → Nat
  | _, _, .ax _ _ => 0
  | _, _, .botL _ => 0
  | _, _, .sImpL _ _ s1 s2 => max (scrk s1) (scrk s2)
  | _, _, .sImpR _ _ s => scrk s
  | _, _, .sFour _ _ s => scrk s
  | _, _, .sT _ _ s => scrk s
  | _, _, .sMon _ _ _ s1 s2 s3 => max (scrk s1) (max (scrk s2) (scrk s3))
  | _, _, .sD1 _ _ s => scrk s
  | _, _, .sD2 _ _ _ s1 s2 s3 => max (scrk s1) (max (scrk s2) (scrk s3))
  | _, _, @SDer.sCut _ _ _ a _ s1 s2 => max (max (scrk s1) (scrk s2)) (rank a)

/-! ### Recursion equations for the measures -/

variable {c : Bool}

@[simp] theorem ssize_ax {Γ Δ : List Formula} {p : Nat} {h1 : Formula.atom p ∈ Γ}
    {h2 : Formula.atom p ∈ Δ} : ssize (SDer.ax h1 h2 : SDer c Γ Δ) = 1 := rfl

@[simp] theorem ssize_botL {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} :
    ssize (SDer.botL hb : SDer c Γ Δ) = 1 := rfl

@[simp] theorem ssize_sImpL {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ} :
    ssize (SDer.sImpL hm hsub s1 s2 : SDer c Γ Δ) = ssize s1 + ssize s2 + 1 := rfl

@[simp] theorem ssize_sImpR {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)} :
    ssize (SDer.sImpR hm hsub s : SDer c Γ Δ) = ssize s + 1 := rfl

@[simp] theorem ssize_sFour {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c Γ₁ [b]} :
    ssize (SDer.sFour hm hsub s : SDer c Γ Δ) = ssize s + 1 := rfl

@[simp] theorem ssize_sT {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ} :
    ssize (SDer.sT hm hsub s : SDer c Γ Δ) = ssize s + 1 := rfl

@[simp] theorem ssize_sMon {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize (SDer.sMon h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) =
      ssize s1 + ssize s2 + ssize s3 + 1 := rfl

@[simp] theorem ssize_sD1 {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []} :
    ssize (SDer.sD1 h1 hsub s : SDer c Γ Δ) = ssize s + 1 := rfl

@[simp] theorem ssize_sD2 {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize (SDer.sD2 h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) =
      ssize s1 + ssize s2 + ssize s3 + 1 := rfl

@[simp] theorem ssize_sCut {c : Bool} {Γ Δ : List Formula} {a : Formula} (hc : c = true)
    {s1 : SDer c Γ (a :: Δ)} {s2 : SDer c (a :: Γ) Δ} :
    ssize (SDer.sCut hc s1 s2) = ssize s1 + ssize s2 + 1 := rfl

@[simp] theorem scrk_ax {Γ Δ : List Formula} {p : Nat} {h1 : Formula.atom p ∈ Γ}
    {h2 : Formula.atom p ∈ Δ} : scrk (SDer.ax h1 h2 : SDer true Γ Δ) = 0 := rfl

@[simp] theorem scrk_botL {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} :
    scrk (SDer.botL hb : SDer true Γ Δ) = 0 := rfl

@[simp] theorem scrk_sImpL {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer true Γ₁ (x :: Δ)} {s2 : SDer true (y :: Γ₁) Δ} :
    scrk (SDer.sImpL hm hsub s1 s2 : SDer true Γ Δ) = max (scrk s1) (scrk s2) := rfl

@[simp] theorem scrk_sImpR {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer true (x :: Γ) (y :: Δ₁)} :
    scrk (SDer.sImpR hm hsub s : SDer true Γ Δ) = scrk s := rfl

@[simp] theorem scrk_sFour {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer true Γ₁ [b]} :
    scrk (SDer.sFour hm hsub s : SDer true Γ Δ) = scrk s := rfl

@[simp] theorem scrk_sT {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer true (b :: Γ₁) Δ} :
    scrk (SDer.sT hm hsub s : SDer true Γ Δ) = scrk s := rfl

@[simp] theorem scrk_sMon {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: Γ₁) [θ]} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    scrk (SDer.sMon h1 h2 hsub s1 s2 s3 : SDer true Γ Δ) =
      max (scrk s1) (max (scrk s2) (scrk s3)) := rfl

@[simp] theorem scrk_sD1 {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer true (φ :: Γ₁) []} :
    scrk (SDer.sD1 h1 hsub s : SDer true Γ Δ) = scrk s := rfl

@[simp] theorem scrk_sD2 {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: θ :: Γ₁) []} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    scrk (SDer.sD2 h1 h2 hsub s1 s2 s3 : SDer true Γ Δ) =
      max (scrk s1) (max (scrk s2) (scrk s3)) := rfl

@[simp] theorem scrk_sCut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : SDer true Γ (a :: Δ)} {s2 : SDer true (a :: Γ) Δ} :
    scrk (SDer.sCut hc s1 s2) = max (max (scrk s1) (scrk s2)) (rank a) := rfl

/-! ### Positivity and subderivation bounds -/

theorem ssize_pos {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) : 0 < ssize t := by
  cases t <;> simp [ssize] <;> omega

theorem ssize_sImpL_left_lt {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ} :
    ssize s1 < ssize (SDer.sImpL hm hsub s1 s2 : SDer c Γ Δ) := by
  rw [ssize_sImpL]; omega

theorem ssize_sImpL_right_lt {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ} :
    ssize s2 < ssize (SDer.sImpL hm hsub s1 s2 : SDer c Γ Δ) := by
  rw [ssize_sImpL]; omega

theorem ssize_sImpR_lt {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)} :
    ssize s < ssize (SDer.sImpR hm hsub s : SDer c Γ Δ) := by
  rw [ssize_sImpR]; omega

theorem ssize_sFour_lt {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c Γ₁ [b]} :
    ssize s < ssize (SDer.sFour hm hsub s : SDer c Γ Δ) := by
  rw [ssize_sFour]; omega

theorem ssize_sT_lt {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ} :
    ssize s < ssize (SDer.sT hm hsub s : SDer c Γ Δ) := by
  rw [ssize_sT]; omega

theorem ssize_sMon_left_lt {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize s1 < ssize (SDer.sMon h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) := by
  rw [ssize_sMon]; omega

theorem ssize_sMon_mid_lt {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize s2 < ssize (SDer.sMon h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) := by
  rw [ssize_sMon]; omega

theorem ssize_sMon_right_lt {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize s3 < ssize (SDer.sMon h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) := by
  rw [ssize_sMon]; omega

theorem ssize_sD1_lt {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []} :
    ssize s < ssize (SDer.sD1 h1 hsub s : SDer c Γ Δ) := by
  rw [ssize_sD1]; omega

theorem ssize_sD2_left_lt {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize s1 < ssize (SDer.sD2 h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) := by
  rw [ssize_sD2]; omega

theorem ssize_sD2_mid_lt {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize s2 < ssize (SDer.sD2 h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) := by
  rw [ssize_sD2]; omega

theorem ssize_sD2_right_lt {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    ssize s3 < ssize (SDer.sD2 h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) := by
  rw [ssize_sD2]; omega

theorem ssize_sCut_left_lt {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : SDer true Γ (a :: Δ)} {s2 : SDer true (a :: Γ) Δ} :
    ssize s1 < ssize (SDer.sCut hc s1 s2) := by
  rw [ssize_sCut]; omega

theorem ssize_sCut_right_lt {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : SDer true Γ (a :: Δ)} {s2 : SDer true (a :: Γ) Δ} :
    ssize s2 < ssize (SDer.sCut hc s1 s2) := by
  rw [ssize_sCut]; omega

/-! ## 2. Context manipulation is structural -/

/-- Weakening for the saturated variant: because the conclusion contexts are
parameters, the same rule structure is re-fired with the same tails. -/
def SDer.mono {c : Bool} : {Γ Δ : List Formula} → SDer c Γ Δ →
    ∀ {Γ' Δ' : List Formula}, (∀ x ∈ Γ, x ∈ Γ') → (∀ x ∈ Δ, x ∈ Δ') → SDer c Γ' Δ'
  | _, _, .ax hp hq => fun hΓ hΔ => .ax (hΓ _ hp) (hΔ _ hq)
  | _, _, .botL hb => fun hΓ _ => .botL (hΓ _ hb)
  | _, _, .sImpL hm hsub s1 s2 => fun hΓ hΔ =>
      .sImpL (hΓ _ hm) (fun z hz => hΓ z (hsub z hz))
        (SDer.mono s1 (fun z hz => hz) (sub_cons hΔ))
        (SDer.mono s2 (sub_cons (fun z hz => hz)) hΔ)
  | _, _, .sImpR hm hsub s => fun hΓ hΔ =>
      .sImpR (hΔ _ hm) (fun z hz => hΔ z (hsub z hz))
        (SDer.mono s (sub_cons hΓ) (fun z hz => hz))
  | _, _, .sFour hm hsub s => fun hΓ hΔ =>
      .sFour (hΔ _ hm) (fun z hz => boxes_sub hΓ z (hsub z hz))
        (SDer.mono s (fun z hz => hz) (fun z hz => hz))
  | _, _, .sT hm hsub s => fun hΓ hΔ =>
      .sT (hΓ _ hm) (fun z hz => hΓ z (hsub z hz))
        (SDer.mono s (sub_cons (fun z hz => hz)) hΔ)
  | _, _, .sMon hm1 hm2 hsub s1 s2 s3 => fun hΓ hΔ =>
      .sMon (hΓ _ hm1) (hΔ _ hm2) (fun z hz => boxes_sub hΓ z (hsub z hz))
        (SDer.mono s1 (fun z hz => hz) (fun z hz => hz))
        (SDer.mono s2 (fun z hz => hz) (fun z hz => hz))
        (SDer.mono s3 (fun z hz => hz) (fun z hz => hz))
  | _, _, .sD1 hm hsub s => fun hΓ hΔ =>
      .sD1 (hΓ _ hm) (fun z hz => boxes_sub hΓ z (hsub z hz))
        (SDer.mono s (fun z hz => hz) (fun z hz => hz))
  | _, _, .sD2 hm1 hm2 hsub s1 s2 s3 => fun hΓ hΔ =>
      .sD2 (hΓ _ hm1) (hΓ _ hm2) (fun z hz => boxes_sub hΓ z (hsub z hz))
        (SDer.mono s1 (fun z hz => hz) (fun z hz => hz))
        (SDer.mono s2 (fun z hz => hz) (fun z hz => hz))
        (SDer.mono s3 (fun z hz => hz) (fun z hz => hz))
  | _, _, .sCut hc s1 s2 => fun hΓ hΔ =>
      .sCut hc (SDer.mono s1 hΓ (sub_cons hΔ)) (SDer.mono s2 (sub_cons hΓ) hΔ)

/-- Context congruence: derivability only depends on the membership of the
contexts, and the variant's parametric rules make the transport structural. -/
def SDer.congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') : SDer c Γ' Δ' :=
  SDer.mono t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem ssize_mono : ∀ {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
    ssize (SDer.mono t hΓ hΔ) = ssize t := by
  intro c Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; rfl
  | botL hb => intro Γ' Δ' hΓ hΔ; rfl
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sImpL]
      rw [ih1, ih2]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sImpR]
      rw [ih]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sFour]
      rw [ih]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sT]
      rw [ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sMon]
      rw [ih1, ih2, ih3]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sD1]
      rw [ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sD2]
      rw [ih1, ih2, ih3]
  | sCut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, ssize_sCut]
      rw [ih1, ih2]

theorem scrk_mono : ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
    scrk (SDer.mono t hΓ hΔ) = scrk t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; rfl
  | botL hb => intro Γ' Δ' hΓ hΔ; rfl
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sImpL]
      rw [ih1, ih2]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sImpR]
      rw [ih]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sFour]
      rw [ih]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sT]
      rw [ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sMon]
      rw [ih1, ih2, ih3]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sD1]
      rw [ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sD2]
      rw [ih1, ih2, ih3]
  | sCut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, scrk_sCut]
      rw [ih1, ih2]

theorem ssize_congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    ssize (SDer.congr t hΓ hΔ) = ssize t :=
  ssize_mono t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem scrk_congr {Γ Δ Γ' Δ' : List Formula} (t : SDer true Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    scrk (SDer.congr t hΓ hΔ) = scrk t :=
  scrk_mono t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

/-! ## 3. The saturation condition and its stability -/

/-- `NoCopy a t`: every explicit tail of `t` avoids the formula `a`.  This is
the Lellmann–Pattinson saturation condition specialised to a cut on `a`: the
principal of a rule is never copied into the premiss contexts. -/
def NoCopy (a : Formula) : {c : Bool} → {Γ Δ : List Formula} → SDer c Γ Δ → Prop
  | _, _, _, .ax _ _ => True
  | _, _, _, .botL _ => True
  | _, _, _, .sImpL (Γ₁ := Γ₁) _ _ s1 s2 => a ∉ Γ₁ ∧ NoCopy a s1 ∧ NoCopy a s2
  | _, _, _, .sImpR (Δ₁ := Δ₁) _ _ s => a ∉ Δ₁ ∧ NoCopy a s
  | _, _, _, .sFour (Γ₁ := Γ₁) _ _ s => a ∉ Γ₁ ∧ NoCopy a s
  | _, _, _, .sT (Γ₁ := Γ₁) _ _ s => a ∉ Γ₁ ∧ NoCopy a s
  | _, _, _, .sMon (Γ₁ := Γ₁) _ _ _ s1 s2 s3 =>
      a ∉ Γ₁ ∧ NoCopy a s1 ∧ NoCopy a s2 ∧ NoCopy a s3
  | _, _, _, .sD1 (Γ₁ := Γ₁) _ _ s => a ∉ Γ₁ ∧ NoCopy a s
  | _, _, _, .sD2 (Γ₁ := Γ₁) _ _ _ s1 s2 s3 =>
      a ∉ Γ₁ ∧ NoCopy a s1 ∧ NoCopy a s2 ∧ NoCopy a s3
  | _, _, _, .sCut _ s1 s2 => NoCopy a s1 ∧ NoCopy a s2

theorem NoCopy_mono : ∀ {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) {a : Formula},
    NoCopy a t → ∀ {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ')
      (hΔ : ∀ x ∈ Δ, x ∈ Δ'), NoCopy a (SDer.mono t hΓ hΔ) := by
  intro c Γ Δ t
  induction t with
  | ax hp hq => intro a hn Γ' Δ' hΓ hΔ; simp only [SDer.mono, NoCopy]
  | botL hb => intro a hn Γ' Δ' hΓ hΔ; simp only [SDer.mono, NoCopy]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨hn.1, ih1 hn.2.1 _ _, ih2 hn.2.2 _ _⟩
  | sImpR hm hsub s ih =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨hn.1, ih hn.2 _ _⟩
  | sFour hm hsub s ih =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨hn.1, ih hn.2 _ _⟩
  | sT hm hsub s ih =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨hn.1, ih hn.2 _ _⟩
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨hn.1, ih1 hn.2.1 _ _, ih2 hn.2.2.1 _ _, ih3 hn.2.2.2 _ _⟩
  | sD1 h1 hsub s ih =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨hn.1, ih hn.2 _ _⟩
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨hn.1, ih1 hn.2.1 _ _, ih2 hn.2.2.1 _ _, ih3 hn.2.2.2 _ _⟩
  | sCut hc s1 s2 ih1 ih2 =>
      intro a hn Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy] at hn ⊢
      exact ⟨ih1 hn.1 _ _, ih2 hn.2 _ _⟩

theorem NoCopy_congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ) {a : Formula}
    (hn : NoCopy a t) (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    NoCopy a (SDer.congr t hΓ hΔ) :=
  NoCopy_mono t hn (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

/-! ## 4. The merged cut and merged rule instances -/

/-- The context-merging cut on the variant. -/
def SDer.merge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂) :=
  .sCut rfl
    (SDer.mono s1 (fun x hx => List.mem_append_left _ hx)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)))
    (SDer.mono s2 (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx))
      (fun x hx => List.mem_append_right _ hx))

theorem ssize_merge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    ssize (SDer.merge s1 s2) = ssize s1 + ssize s2 + 1 := by
  simp only [SDer.merge, ssize_sCut, ssize_mono]

theorem scrk_merge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    scrk (SDer.merge s1 s2) = max (max (scrk s1) (scrk s2)) (rank a) := by
  simp only [SDer.merge, scrk_sCut, scrk_mono]

/-- Weakening the third `Mon` premiss to the distributed boxed context. -/
def smonL3Weaken {Γ₁ Γ₂ : List Formula} {ψ χ : Formula}
    (L3 : SDer true (χ :: boxes Γ₁) [ψ]) :
    SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ] :=
  SDer.mono L3
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    (fun _ hx => hx)

theorem scrk_smonL3Weaken {Γ₁ Γ₂ : List Formula} {ψ χ : Formula}
    (L3 : SDer true (χ :: boxes Γ₁) [ψ]) :
    scrk (smonL3Weaken (Γ₂ := Γ₂) L3) = scrk L3 :=
  scrk_mono L3 _ _

/-- Rule `Mon` at the merged context `Γ₁ ++ Γ₂`, premisses over the distributed
boxed context `boxes Γ₁ ++ boxes Γ₂`. -/
def smonMerged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Δ)
    (P1 : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) [θ])
    (P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    SDer true (Γ₁ ++ Γ₂) Δ :=
  SDer.sMon (Γ₁ := boxes Γ₁ ++ boxes Γ₂) h1 h2
    (fun z hz => by rw [boxes_append]; exact hz) P1 P2 P3

theorem scrk_smonMerged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Δ)
    (P1 : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) [θ])
    (P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    scrk (smonMerged (Δ := Δ) h1 h2 P1 P2 P3) =
      max (scrk P1) (max (scrk P2) (scrk P3)) := by
  simp only [smonMerged, scrk_sMon]

/-- Rule `D₁` at the merged context. -/
def sd1Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (P : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []) :
    SDer true (Γ₁ ++ Γ₂) Δ :=
  SDer.sD1 (Γ₁ := boxes Γ₁ ++ boxes Γ₂) h1
    (fun z hz => by rw [boxes_append]; exact hz) P

theorem scrk_sd1Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (P : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []) :
    scrk (sd1Merged (Δ := Δ) h1 P) = scrk P := by
  simp only [sd1Merged, scrk_sD1]

/-- Rule `D₂` at the merged context. -/
def sd2Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Γ₁ ++ Γ₂)
    (P1 : SDer true (φ :: θ :: boxes Γ₁ ++ boxes Γ₂) [])
    (P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    SDer true (Γ₁ ++ Γ₂) Δ :=
  SDer.sD2 (Γ₁ := boxes Γ₁ ++ boxes Γ₂) h1 h2
    (fun z hz => by rw [boxes_append]; exact hz) P1 P2 P3

theorem scrk_sd2Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Γ₁ ++ Γ₂)
    (P1 : SDer true (φ :: θ :: boxes Γ₁ ++ boxes Γ₂) [])
    (P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    scrk (sd2Merged (Δ := Δ) h1 h2 P1 P2 P3) =
      max (scrk P1) (max (scrk P2) (scrk P3)) := by
  simp only [sd2Merged, scrk_sD2]

/-! ## 5. Subset helpers used by the clashes

The clash construictions below cut one premiss into another and then must
present the result over the distributed boxed context.  The list order of the
merged context is irrelevant (contexts are sets), so these are one-directional
subset facts, discharged by explicit membership reasoning. -/

/-- `d :: (A ++ c :: B) ⊆ d :: (c :: (A ++ B))`. -/
theorem subset_cons_append_cons {A B : List Formula} {c d : Formula} :
    ∀ x ∈ d :: (A ++ c :: B), x ∈ d :: (c :: (A ++ B)) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))

/-- `c :: (B ++ (A ++ B)) ⊆ c :: (A ++ B)`. -/
theorem subset_cons_append_dup {A B : List Formula} {c : Formula} :
    ∀ x ∈ c :: (B ++ (A ++ B)), x ∈ c :: (A ++ B) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)

/-- `c :: (A ++ (c :: (A ++ B))) ⊆ c :: (A ++ B)`. -/
theorem subset_cons_append_self {A B : List Formula} {c : Formula} :
    ∀ x ∈ c :: (A ++ (c :: (A ++ B))), x ∈ c :: (A ++ B) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_self
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)

/-- The membership permutation `c :: (A ++ d :: B) ~ d :: (c :: (A ++ B))`. -/
theorem mem_cons_append_cons {A B : List Formula} {c d : Formula} (x : Formula) :
    x ∈ c :: (A ++ (d :: B)) ↔ x ∈ d :: (c :: (A ++ B)) := by
  simp [List.mem_cons, List.mem_append, or_left_comm]

/-- Membership helper: a tail contained in `a :: Γ` and avoiding `a` lies in
`Γ`. -/
theorem mem_of_sub_cons_of_not_mem {T Γ : List Formula} {a : Formula}
    (h1 : ∀ x ∈ T, x ∈ a :: Γ) (h2 : a ∉ T) : ∀ x ∈ T, x ∈ Γ := by
  intro x hx
  rcases List.mem_cons.mp (h1 x hx) with rfl | hx'
  · exact absurd hx h2
  · exact hx'

/-! ## 6. The obligation principal clashes -/

/-- The `Mon`/`Mon` principal clash at cut rank `k+1`. -/
theorem smon_mon_clash {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ' χ' : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΔ₂ : Formula.ob θ' χ' ∈ Δ)
    (R1 : SDer true (θ :: boxes Γ₂) [θ'])
    (R2 : SDer true (χ :: boxes Γ₂) [χ'])
    (R3 : SDer true (χ' :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hL1 : scrk L1 ≤ k) (hL2 : scrk L2 ≤ k) (hL3 : scrk L3 ≤ k)
    (hR1 : scrk R1 ≤ k) (hR2 : scrk R2 ≤ k) (hR3 : scrk R3 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k := by
  have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
  have hχ : rank χ ≤ k := by rw [rank_ob] at hk; omega
  refine ⟨smonMerged (Δ := Δ) (List.mem_append_left _ hΓ₁) hΔ₂
    (SDer.merge L1 R1) (SDer.merge L2 R2)
    (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
      (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx)), ?_⟩
  rw [scrk_smonMerged]
  simp only [scrk_mono, scrk_merge, scrk_smonL3Weaken]
  omega

/-- The `Mon`/`D₁` principal clash. -/
theorem smon_d1_clash {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (R1 : SDer true (θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hL1 : scrk L1 ≤ k) (hR1 : scrk R1 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k := by
  have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
  refine ⟨sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁) (SDer.merge L1 R1), ?_⟩
  rw [scrk_sd1Merged, scrk_merge]
  omega

/-- The `Mon`/`D₂` principal clash when the second principal lies in the tail. -/
theorem smon_d2_clash_of_mem {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ₂ χ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob θ₂ χ₂ ∈ Γ₂)
    (R1 : SDer true (θ :: θ₂ :: boxes Γ₂) [])
    (R2 : SDer true (χ :: boxes Γ₂) [χ₂])
    (R3 : SDer true (χ₂ :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hL1 : scrk L1 ≤ k) (hL2 : scrk L2 ≤ k) (hL3 : scrk L3 ≤ k)
    (hR1 : scrk R1 ≤ k) (hR2 : scrk R2 ≤ k) (hR3 : scrk R3 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k := by
  have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
  have hχ : rank χ ≤ k := by rw [rank_ob] at hk; omega
  refine ⟨sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
    (List.mem_append_right _ hΓ₂)
    (SDer.mono (SDer.merge L1 R1)
      (subset_cons_append_cons (A := boxes Γ₁) (c := θ₂) (d := φ))
      (fun _ hx => hx))
    (SDer.merge L2 R2)
    (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
      (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx)), ?_⟩
  rw [scrk_sd2Merged]
  simp only [scrk_mono, scrk_merge, scrk_smonL3Weaken]
  omega

/-- The `Mon`/`D₂` principal clash when the cut formula is the second principal. -/
theorem smon_d2_clash_of_second_eq {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ φ₂ ψ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob φ₂ ψ₂ ∈ Γ₂)
    (R1 : SDer true (φ₂ :: θ :: boxes Γ₂) [])
    (R2 : SDer true (ψ₂ :: boxes Γ₂) [χ])
    (R3 : SDer true (χ :: boxes Γ₂) [ψ₂])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hL1 : scrk L1 ≤ k) (hL2 : scrk L2 ≤ k) (hL3 : scrk L3 ≤ k)
    (hR1 : scrk R1 ≤ k) (hR2 : scrk R2 ≤ k) (hR3 : scrk R3 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k := by
  have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
  have hχ : rank χ ≤ k := by rw [rank_ob] at hk; omega
  refine ⟨sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
    (List.mem_append_right _ hΓ₂)
    (SDer.mono
      (SDer.merge L1
        (SDer.congr R1 (fun x => mem_cons_swap φ₂ θ (boxes Γ₂) x) (fun _ => Iff.rfl)))
      (subset_cons_append_cons (A := boxes Γ₁) (c := φ₂) (d := φ))
      (fun _ hx => hx))
    (SDer.merge L2 R3)
    (SDer.mono (SDer.merge R2 (smonL3Weaken (Γ₂ := Γ₂) L3))
      (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx)), ?_⟩
  rw [scrk_sd2Merged]
  simp only [scrk_congr, scrk_mono, scrk_merge, scrk_smonL3Weaken]
  omega

/-- The `Mon`/`D₂` principal clash when both principals are the cut formula. -/
theorem smon_d2_clash_of_eq {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (R1 : SDer true (θ :: θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hL1 : scrk L1 ≤ k) (hR1 : scrk R1 ≤ k) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k := by
  have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
  refine ⟨sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
    (SDer.mono
      (SDer.merge L1
        (SDer.congr (SDer.merge L1 R1)
          (fun x => mem_cons_append_cons (A := boxes Γ₁) (B := boxes Γ₂)
            (c := φ) (d := θ) x)
          (fun _ => Iff.rfl)))
      (subset_cons_append_self (A := boxes Γ₁) (c := φ)) (fun _ hx => hx)), ?_⟩
  rw [scrk_sd1Merged]
  simp only [scrk_congr, scrk_mono, scrk_merge]
  omega

/-- The `4`/`T` principal clash in the saturated variant.  The cut is on the
box `□b`: the left premiss is a `4`-premiss over `boxes Γ₁`, the right premiss
is a `T`-premiss over `b :: T₂`.  One *retained* cut on the subformula `b`
(`SDer.merge`), followed by weakening into the merged sequent, eliminates it;
the cut rank is `max (max (scrk A) (scrk B)) (rank b)`, and `rank b ≤ k` when
`rank (□b) = k+1`. -/
theorem sfour_st_clash {Γ₁ Γ₂ Δ₁ Δ₂ T₂ : List Formula} {b : Formula}
    (A : SDer true (boxes Γ₁) [b]) (B : SDer true (b :: T₂) Δ₂)
    (hT : ∀ z ∈ T₂, z ∈ Γ₂) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
      scrk t ≤ max (max (scrk A) (scrk B)) (rank b) := by
  refine ⟨SDer.mono (SDer.merge A B) ?_ ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ (mem_boxes.mp hz).1
    · exact List.mem_append_right _ (hT z hz)
  · intro z hz
    exact List.mem_append_right _ hz
  · rw [scrk_mono, scrk_merge]
    omega

/-! ## 7. Soundness and equivalence with the cumulative calculus -/

/-- Every saturated derivation is a `GbMDL` derivation: each rule instance is
obtained by weakening the premisses along the explicit tail inclusions. -/
theorem SDer.toDer {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) : Der c Γ Δ := by
  induction t with
  | ax hp hq => exact .ax hp hq
  | botL hb => exact .botL hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      exact .impL hm
        (ih1.mono (fun z hz => hsub z hz) (fun _ hx => hx))
        (ih2.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sImpR hm hsub s ih =>
      exact .impR hm
        (ih.mono (fun _ hx => hx) (fun z hz => sub_cons hsub z hz))
  | sFour hm hsub s ih =>
      exact .four hm
        (ih.mono (fun z hz => hsub z hz) (fun _ hx => hx))
  | sT hm hsub s ih =>
      exact .t hm
        (ih.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sMon hm1 hm2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      exact .mon hm1 hm2
        (ih1.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
        (ih2.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
        (ih3.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sD1 hm hsub s ih =>
      exact .d1 hm
        (ih.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sD2 hm1 hm2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      exact .d2 hm1 hm2
        (ih1.mono (fun z hz => sub_cons (sub_cons hsub) z hz) (fun _ hx => hx))
        (ih2.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
        (ih3.mono (fun z hz => sub_cons hsub z hz) (fun _ hx => hx))
  | sCut hc s1 s2 ih1 ih2 => exact .cut hc ih1 ih2

/-- Every cumulative derivation has a saturated counterpart: the cumulative
rule instances are variant instances with the conclusion context as their own
tail (reflexive subset hypotheses). -/
theorem der_to_sder {c : Bool} {Γ Δ : List Formula} (h : Der c Γ Δ) :
    Nonempty (SDer c Γ Δ) := by
  induction h with
  | ax hp hq => exact ⟨SDer.ax hp hq⟩
  | botL hb => exact ⟨SDer.botL hb⟩
  | impL hm _ _ ih1 ih2 =>
      obtain ⟨s1⟩ := ih1
      obtain ⟨s2⟩ := ih2
      exact ⟨SDer.sImpL hm (fun z hz => hz) s1 s2⟩
  | impR hm _ ih =>
      obtain ⟨s⟩ := ih
      exact ⟨SDer.sImpR hm (fun z hz => hz) s⟩
  | four hm _ ih =>
      obtain ⟨s⟩ := ih
      exact ⟨SDer.sFour hm (fun z hz => hz) s⟩
  | t hm _ ih =>
      obtain ⟨s⟩ := ih
      exact ⟨SDer.sT hm (fun z hz => hz) s⟩
  | mon hm1 hm2 _ _ _ ih1 ih2 ih3 =>
      obtain ⟨s1⟩ := ih1
      obtain ⟨s2⟩ := ih2
      obtain ⟨s3⟩ := ih3
      exact ⟨SDer.sMon hm1 hm2 (fun z hz => hz) s1 s2 s3⟩
  | d1 hm _ ih =>
      obtain ⟨s⟩ := ih
      exact ⟨SDer.sD1 hm (fun z hz => hz) s⟩
  | d2 hm1 hm2 _ _ _ ih1 ih2 ih3 =>
      obtain ⟨s1⟩ := ih1
      obtain ⟨s2⟩ := ih2
      obtain ⟨s3⟩ := ih3
      exact ⟨SDer.sD2 hm1 hm2 (fun z hz => hz) s1 s2 s3⟩
  | cut hc _ _ ih1 ih2 =>
      obtain ⟨s1⟩ := ih1
      obtain ⟨s2⟩ := ih2
      exact ⟨SDer.sCut hc s1 s2⟩

/-- The saturated variant and `GbMDL` agree on derivability. -/
theorem deriv_iff {c : Bool} {Γ Δ : List Formula} :
    Der c Γ Δ ↔ Nonempty (SDer c Γ Δ) :=
  ⟨der_to_sder, fun ⟨t⟩ => t.toDer⟩

/-- Soundness of the saturated variant. -/
theorem SDer.sound {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) : SValid Γ Δ :=
  Der.sound t.toDer

end Scripture.Vedic.GbMDLSatVariant
