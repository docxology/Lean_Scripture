import Scripture.Vedic.GbMDLStripeFour

/-!
# Layer 3 — GbMDL: the `⊥`-head shapes are settled, and the `(2,2)` family
shrinks to its redundancy-free boundary

`Scripture.Vedic.GbMDLStripeFour` classifies every cut of premise weight sum at
most four as settled or `Obstructed`, and names the exact surviving family: the
`(2,2)` pair (`pairTwoTwo`) and the three `⊥`-head `(3,1)` shapes (`botImpL`,
`botT`, `botImpR`).  This module decides as much of that family as the leaf
structure of light derivations allows, restates the rung with the family shrunk,
and pins the rest.

## §1. The device: leaves are rebuildable, `SDer.mono` is not enough

Every premise of the surviving family is light, and a light premise is a unary
rule over a *leaf*: weight two forces `ssize = 2` and `cutCount = 0`, and the
unary roots are `→R`, `4`, `T`, `D₁`.  A leaf is an initial sequent (`ax`,
which keeps its atom witness in the left context) or an explosive one (`botL`,
which ignores its right context entirely), so a leaf can be **rebuilt** at a
smaller context.  Weakening (`SDer.mono`, and hence the `CtxLe`-relative
promotion of `GbMDLPromote`) only ever *adds* context and can never delete the
cut formula from a premise tail; leaf reconstruction can.  The fifth rung runs
on exactly that difference:

* `refitRight` — a weight-`≤ 2` derivation refits to any right context that
  keeps all of its non-`⊥` material (`RightFit`: same left context, no heavier,
  cut-free, every `NoCopy` obligation preserved).  `⊥` may be dropped because
  no atom is `⊥`.
* `refitLeft` — dually, for a left context that keeps every element
  (`LeftFit`).  There is no `⊥` slack here, and none is needed.
* `stripTail` / `stripHead` — the two deletions
  `Γ ⊢ c, ⊥, Δ ↦ Γ ⊢ c, stripBot Δ` and `Γ ⊢ ⊥, Δ ↦ Γ ⊢ Δ`.
* `trimLeft` / `trimRight` — deleting a *redundant* occurrence of the cut
  formula from the left or the right conclusion context.

The refits are complete at weight two because each of the four unary roots either
keeps the right context (`T`), introduces its principal into it (`→R`, `4`), or
ignores it (`D₁`).  The remaining rules are excluded by their weights:
`→L ≥ 3`, `Mon ≥ 4`, `D₂ ≥ 4`, `Cut ≥ 8`.

## §2. The three `⊥`-head shapes are settled

There the cut is `u = →L` (or `T`, or `→R`) over `v = ⊥L`: `u : Γ ⊢ ⊥, Δ`, and
the cut's conclusion is `Γ ⊢ Δ`.  The `⊥` that the cut's right context injects
into the premise tails is deleted and the premise is rebuilt:

* `settled_of_sCut_botImpL` — `→L` over two leaves re-fires at `Γ ⊢ Δ`; both
  leaves are refitted (`x, ⊥, Δ ↦ x, Δ` and `⊥, Δ ↦ Δ`);
* `settled_of_sCut_botT` — the `T` premise refits (`⊥, Δ ↦ Δ`) and `T` re-fires;
* `settled_of_sCut_botImpR` — the `→R` premise refits at `y, stripBot Δ₁`; the
  `⊥`-tail case of `GbMDLStripeFour.botImpR` closes here *without using the
  tail's `⊥` at all*.

Each reduct is cut-free, no heavier than the premise it replaces, and carries
every `NoCopy` obligation, so `settled_of_sCut_rebuilt_left` packages it into the
repaired-cut class.  **The `(3,1)` half of `Obstructed` is gone.**

## §3. The `(2,2)` pair at the redundancy boundary

`settled_of_pairTwoTwo_of_cut_in_left` / `..._of_cut_in_right`: if the cut
formula occurs in `Γ` (resp. `Δ`), the right (resp. left) premise refits to
`Γ ⊢ Δ` by deleting one occurrence of the cut formula (`trimLeft` /
`trimRight`), and the cut is settled.  Neither direction needs a `CtxLe`: the
premise is not weakened but rebuilt.  `settled_of_pairTwoTwo_of_cut_redundant`
combines the two.

A further sub-shape closes unconditionally: `settled_of_pairTwoTwo_of_sD1_left`
— when the left premise's root is `D₁`, its conclusion right context is a rule
parameter, so the same `D₁` node re-fires at the cut's own conclusion.

## §4. The shrunk family

`ObstructedFive` names what survives: the `(2,2)` pair with the cut formula in
neither conclusion context (`a ∉ Γ`, `a ∉ Δ`).  It is a proper sub-family of
`Obstructed` (`obstructedFive_to_obstructed`), every member has premise weights
`(2,2)` (`obstructedFive_weights`), it is inhabited by the open cut
(`obstructedFive_openCut`), the fourth rung's `botImpL` witness lies outside it
(`botImpL_witness_not_obstructedFive`, its left premise weighing three), and
that witness is now *settled* (`botImpL_witness_settled`).

The rung is restated at the shrunk family, in the shape of
`GbMDLCutStripe.cutResidual_weight_ge_of_stripe`:

* `obstructedFive_iff` — the family is exactly the `(2,2)` pairs with
  `a ∉ Γ` and `a ∉ Δ`;
* `settled_or_obstructedFive_of_premise_sum_le_four` — premise sum `≤ 4` is
  settled or in `ObstructedFive`, and its weight form
  `settled_or_obstructedFive_of_weight_le_ten`;
* `settled_of_premise_sum_le_four_of_not_obstructedFive` and the weight form
  `settled_of_weight_le_ten_of_not_obstructedFive`;
* `cutResidual_obstructedFive_of_weight_le_ten`, the floor
  `cutResidual_weight_ge_eleven_of_not_obstructedFive`, and the sharpened
  boundary `cutResidual_weights_at_ten_five`: a residual of weight at most ten
  has premise weights exactly `(2,2)` — the `(3,1)` shape is gone (this sharpens
  `GbMDLStripeFour.cutResidual_weights_at_ten`);
* `cutResidual_not_mem_of_weight_le_ten`: at such a residual the cut formula is
  in neither conclusion context.

## §5. Pinning the obstruction

`weight_two_cases` states the `(2,2)` shape exactly: a weight-two derivation is
`→R`, `4`, `T` or `D₁` over a weight-one leaf.  Each shell introduces its own
principal into its own premise context, which is why no re-firing consumes the
cut formula when it is not redundant: `not_ctxLe_of_not_mem_left` /
`..._right` refute the promotion hypothesis (`CtxLe (a, Γ) Δ Γ Δ` and
`CtxLe Γ (a, Δ) Γ Δ`) exactly when `a ∉ Γ` resp. `a ∉ Δ`, and
`botImpR_tail_not_subset` names the tail containment that fails in the `⊥`-tail
case.  `openCut_reduct_cutfree` checks the status of the open cut's supplied
step: `openCut_relocStep`'s target `derOpenCutSat` *is* a cut-free reduct of
weight `2` of the same conclusion — a genuine reduct, but a reconstruction, not
a re-firing of either premise.

## What remains, exactly?

Build-ordered.

1. **`ObstructedFive` at the redundancy-free boundary.**  The `(2,2)` pair with
   `a ∉ Γ` and `a ∉ Δ` is not closed.  Both premises are unary over a leaf
   (`weight_two_cases`), the cut formula is the principal the root introduces
   (or the leaf witness), so neither premise's last rule re-fires at the cut's
   conclusion, and no `CtxLe` is available
   (`not_ctxLe_of_not_mem_left` / `..._right`).  Some members *are* settled: the
   `D₁`-rooted left premise (`settled_of_pairTwoTwo_of_sD1_left`) and the open
   cut, whose `derOpenCutSat` is an independent two-node reconstruction.  A
   uniform closure needs a device that inspects below the premise roots (the
   `GbMDLCbB` / `GbMDLNestedCut` route) or a general reconstruction principle
   for the conclusion — the leaf refit of §1 stops exactly one level above where
   the principal is introduced.  Consequently the unconditional `k = 4`
   instance of `cutResidual_weight_ge_of_stripe` is still not claimed.
2. **The family is not proven to be exactly the residual set.**  The
   classification's second disjunct is `ObstructedFive u v`, a superset of the
   residuals by construction; §3's extra settlement of the `D₁`-left shape shows
   the containment is strict.  Pinning the residual set itself needs (1).
3. **The three `⊥`-head shapes are settled only under the weight bound `≤ 3`**
   (premise sum `≤ 4`), because the refits are complete only for weight-`≤ 2`
   derivations.  That is exactly the weight the rung consumes; higher-weight
   instances of the same shapes are not addressed here, and
   `Obstructed`'s (weight-free) constructors remain inhabited there.

## Build order

1. §1's `stripBot` algebra (`mem_stripBot`, `mem_stripBot_of_ne`,
   `not_mem_stripBot_bot`, `atom_mem_cons_stripBot`), then the refit structures
   `RightFit`, `LeftFit`, `LeafFit`, `LeafFitLeft` and the leaf theorems
   `leaf_refit` / `leaf_refit_left`, then `refitRight` / `refitLeft`, then their
   instances `stripTail`, `stripHead`, `trimLeft`, `trimRight`.
2. §3's `settled_of_pairTwoTwo_of_cut_in_left` / `..._of_cut_in_right` /
   `..._of_cut_redundant` and `settled_of_pairTwoTwo_of_sD1_left`.
3. §2's `settled_of_sCut_botImpL`, `settled_of_sCut_botT`,
   `settled_of_sCut_botImpR`.
4. §4's family `ObstructedFive`, its inclusion, weights, inhabitation and the
   `botImpL` witness, then the classification
   `settled_or_obstructedFive_of_premise_sum_le_four`, the rung on the closed
   part, the residual boundary, the floor, the `(2,2)`-only boundary and the
   redundancy-free boundary theorem, then the assembly `stripe_five_exact`.
5. §5's pins `weight_two_cases`, `not_ctxLe_of_not_mem_left` / `..._right`,
   `botImpR_tail_not_subset`, and the two witness checks
   `botImpL_witness_settled` / `openCut_reduct_cutfree`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile
(probe-checked with `#print axioms` for every declaration): each uses only a
subset of `[propext, Quot.sound, Classical.choice]`; the context and tail pins
`not_ctxLe_of_not_mem_left`, `not_ctxLe_of_not_mem_right` and
`botImpR_tail_not_subset` use no axioms at all.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLStripeFive

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLPromote
open Scripture.Vedic.GbMDLOpenCut
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLCutStripe
open Scripture.Vedic.GbMDLStripeFour

/-! ## 1. Removing `⊥` from a context -/

/-- `stripBot Δ` is `Δ` with every occurrence of `⊥` deleted. -/
def stripBot (Δ : List Formula) : List Formula := Δ.filter (fun z => z != Formula.bot)

theorem mem_stripBot {z : Formula} {Δ : List Formula} (h : z ∈ stripBot Δ) : z ∈ Δ :=
  (List.mem_filter.mp h).1

theorem mem_stripBot_of_ne {z : Formula} {Δ : List Formula} (h : z ∈ Δ)
    (hz : z ≠ Formula.bot) : z ∈ stripBot Δ := by
  rw [stripBot, List.mem_filter]
  exact ⟨h, (bne_iff_ne).mpr hz⟩

theorem not_mem_stripBot_bot (Δ : List Formula) : Formula.bot ∉ stripBot Δ := by
  intro h
  have h' := (List.mem_filter.mp h).2
  rw [bne_iff_ne] at h'
  exact h' rfl

theorem stripBot_sub {Δ : List Formula} : ∀ z ∈ stripBot Δ, z ∈ Δ :=
  fun _ h => mem_stripBot h

/-- An atom in a context is still an atom after the `⊥`s are deleted. -/
theorem atom_mem_cons_stripBot {p : Nat} {c : Formula} {Δ : List Formula}
    (h : Formula.atom p ∈ c :: Δ) : Formula.atom p ∈ c :: stripBot Δ := by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (mem_stripBot_of_ne h atom_ne_bot)

/-! ## 2. Context refits

A *refit* rebuilds a derivation at a new conclusion context.  The two operations
below are the ones the strip and redundancy constructions need: `refitRight`
changes the right context given that every non-`⊥` element survives, and
`refitLeft` changes the left context given that every element survives.  Both
are complete at weight at most two, because a weight-two derivation is a unary
rule over a *leaf*, and a leaf can be rebuilt at any context that still contains
its witnesses.  This is the device `SDer.mono` cannot provide: weakening never
deletes the cut formula, while a leaf reconstruction does. -/

/-- The outcome of a right-context refit: the derivation at the new right
context, no heavier, cut-free, and carrying every `NoCopy` obligation. -/
structure RightFit {Γ Ψ : List Formula} (t : SDer true Γ Ψ) (Ψ' : List Formula) where
  /-- The refitted derivation. -/
  der : SDer true Γ Ψ'
  /-- It is no heavier than the original. -/
  weight_le : weight der ≤ weight t
  /-- It avoids every formula the original avoids. -/
  noCopy : ∀ a, NoCopy a t → NoCopy a der
  /-- It is cut-free. -/
  cutfree : cutCount der = 0

/-- The outcome of a left-context refit. -/
structure LeftFit {Γ Ψ : List Formula} (t : SDer true Γ Ψ) (Γ' : List Formula) where
  /-- The refitted derivation. -/
  der : SDer true Γ' Ψ
  /-- It is no heavier than the original. -/
  weight_le : weight der ≤ weight t
  /-- It avoids every formula the original avoids. -/
  noCopy : ∀ a, NoCopy a t → NoCopy a der
  /-- It is cut-free. -/
  cutfree : cutCount der = 0

/-- A leaf rebuilt at a right context that contains all its atom witnesses. -/
structure LeafFit {Γ Ψ : List Formula} (s : SDer true Γ Ψ) (Ψ' : List Formula) where
  /-- The rebuilt leaf. -/
  der : SDer true Γ Ψ'
  /-- It is no heavier. -/
  weight_le : weight der ≤ weight s
  /-- It avoids every formula the original avoids. -/
  noCopy : ∀ a, NoCopy a der
  /-- It is cut-free. -/
  cutfree : cutCount der = 0

def leaf_refit {Γ Ψ : List Formula} (s : SDer true Γ Ψ) (h : weight s ≤ 1)
    {Ψ' : List Formula} (hsub : ∀ p, Formula.atom p ∈ Ψ → Formula.atom p ∈ Ψ') :
    LeafFit s Ψ' := by
  cases s with
  | ax hp hq =>
      exact ⟨.ax hp (hsub _ hq), by simp [weight], fun a => by simp only [NoCopy], rfl⟩
  | botL hb =>
      exact ⟨.botL hb, by simp [weight], fun a => by simp only [NoCopy], rfl⟩
  | sImpL hm hs s1 s2 =>
      rw [weight_sImpL] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega
  | sImpR hm hs s0 =>
      rw [weight_sImpR] at h
      have := weight_ge_one s0
      omega
  | sFour hm hs s0 =>
      rw [weight_sFour] at h
      have := weight_ge_one s0
      omega
  | sT hm hs s0 =>
      rw [weight_sT] at h
      have := weight_ge_one s0
      omega
  | sMon h1 h2 hs s1 s2 s3 =>
      rw [weight_sMon] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sD1 h1 hs s0 =>
      rw [weight_sD1] at h
      have := weight_ge_one s0
      omega
  | sD2 h1 h2 hs s1 s2 s3 =>
      rw [weight_sD2] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sCut hc s1 s2 =>
      rw [weight_sCut] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      omega

/-- A leaf rebuilt at a left context that contains its whole left context. -/
structure LeafFitLeft {Γ Ψ : List Formula} (s : SDer true Γ Ψ) (Γ' : List Formula) where
  /-- The rebuilt leaf. -/
  der : SDer true Γ' Ψ
  /-- It is no heavier. -/
  weight_le : weight der ≤ weight s
  /-- It avoids every formula the original avoids. -/
  noCopy : ∀ a, NoCopy a der
  /-- It is cut-free. -/
  cutfree : cutCount der = 0

def leaf_refit_left {Γ Ψ : List Formula} (s : SDer true Γ Ψ) (h : weight s ≤ 1)
    {Γ' : List Formula} (hsub : ∀ z ∈ Γ, z ∈ Γ') : LeafFitLeft s Γ' := by
  cases s with
  | ax hp hq =>
      exact ⟨.ax (hsub _ hp) hq, by simp [weight], fun a => by simp only [NoCopy], rfl⟩
  | botL hb =>
      exact ⟨.botL (hsub _ hb), by simp [weight], fun a => by simp only [NoCopy], rfl⟩
  | sImpL hm hs s1 s2 =>
      rw [weight_sImpL] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega
  | sImpR hm hs s0 =>
      rw [weight_sImpR] at h
      have := weight_ge_one s0
      omega
  | sFour hm hs s0 =>
      rw [weight_sFour] at h
      have := weight_ge_one s0
      omega
  | sT hm hs s0 =>
      rw [weight_sT] at h
      have := weight_ge_one s0
      omega
  | sMon h1 h2 hs s1 s2 s3 =>
      rw [weight_sMon] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sD1 h1 hs s0 =>
      rw [weight_sD1] at h
      have := weight_ge_one s0
      omega
  | sD2 h1 h2 hs s1 s2 s3 =>
      rw [weight_sD2] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sCut hc s1 s2 =>
      rw [weight_sCut] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      omega

theorem cutCount_eq_zero_of_weight_le_two {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : weight t ≤ 2) : cutCount t = 0 :=
  cutCount_eq_zero_of_weight_le_three (by omega)

/-- **Right-context refit at weight at most two.**  A derivation of weight at most
two is rebuilt at any right context containing all of its non-`⊥` material, with
the same left context, cut-free, no heavier, and preserving every `NoCopy`
proof.  The `⊥`s are dropped because no atom is `⊥`: this is what lets the two
`⊥`-headed rows below delete the cut formula from the premise tails. -/
def refitRight {Γ Ψ : List Formula} (s : SDer true Γ Ψ) (h : weight s ≤ 2)
    {Ψ' : List Formula} (hsub : ∀ z ∈ Ψ, z ≠ Formula.bot → z ∈ Ψ') : RightFit s Ψ' := by
  cases s with
  | ax hp hq =>
      exact ⟨.ax hp (hsub _ hq atom_ne_bot), by simp [weight], fun a _ => by simp only [NoCopy], rfl⟩
  | botL hb => exact ⟨.botL hb, by simp [weight], fun a _ => by simp only [NoCopy], rfl⟩
  | sImpL hm hs s1 s2 =>
      rw [weight_sImpL] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega
  | sImpR hm hs s0 =>
      rename_i Δ₀ x y
      have h0 : weight s0 ≤ 1 := by rw [weight_sImpR] at h; omega
      obtain ⟨s0', hw0, hn0, hc0⟩ :=
        leaf_refit s0 h0 (Ψ' := y :: stripBot Δ₀) (fun p hp => atom_mem_cons_stripBot hp)
      refine ⟨.sImpR (hsub _ hm imp_ne_bot) ?_ s0', ?_, ?_, ?_⟩
      · intro z hz
        exact hsub z (hs z (mem_stripBot hz))
          (fun he => not_mem_stripBot_bot Δ₀ (he ▸ hz))
      · rw [weight_sImpR, weight_sImpR]; omega
      · intro a hno
        simp only [NoCopy] at hno ⊢
        exact ⟨fun hz => hno.1 (mem_stripBot hz), hn0 a⟩
      · rw [cutCount_sImpR]; exact hc0
  | sFour hm hs s0 =>
      rename_i Γ₁ b
      exact ⟨.sFour (hsub _ hm box_ne_bot) hs s0,
        by rw [weight_sFour, weight_sFour]; omega,
        fun a hno => by simpa only [NoCopy] using hno,
        by
          rw [cutCount_sFour]
          exact cutCount_eq_zero_of_weight_le_two (by rw [weight_sFour] at h; omega)⟩
  | sT hm hs s0 =>
      rename_i Γ₁ b
      have h0 : weight s0 ≤ 1 := by rw [weight_sT] at h; omega
      obtain ⟨s0', hw0, hn0, hc0⟩ :=
        leaf_refit s0 h0 (Ψ' := Ψ') (fun p hp => hsub _ hp atom_ne_bot)
      exact ⟨.sT hm hs s0',
        by rw [weight_sT, weight_sT]; omega,
        fun a hno => by
          simp only [NoCopy] at hno ⊢
          exact ⟨hno.1, hn0 a⟩,
        by rw [cutCount_sT]; exact hc0⟩
  | sD1 h1 hs s0 =>
      rename_i Γ₁ φ ψ
      exact ⟨.sD1 (Δ := Ψ') h1 hs s0,
        by rw [weight_sD1, weight_sD1]; omega,
        fun a hno => by simpa only [NoCopy] using hno,
        by
          rw [cutCount_sD1]
          exact cutCount_eq_zero_of_weight_le_two (by rw [weight_sD1] at h; omega)⟩
  | sMon h1 h2 hs s1 s2 s3 =>
      rw [weight_sMon] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sD2 h1 h2 hs s1 s2 s3 =>
      rw [weight_sD2] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sCut hc s1 s2 =>
      rw [weight_sCut] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      omega

/-- **Left-context refit at weight at most two.**  Dual to `refitRight`: every
element of the premise's left context survives.  There is no `⊥` slack here —
`⊥` carries no witness of its own, but a left `⊥` can always be kept
(`botL` never reads its right context). -/
def refitLeft {Γ Ψ : List Formula} (s : SDer true Γ Ψ) (h : weight s ≤ 2)
    {Γ' : List Formula} (hsub : ∀ z ∈ Γ, z ∈ Γ') : LeftFit s Γ' := by
  cases s with
  | ax hp hq =>
      exact ⟨.ax (hsub _ hp) hq, by simp [weight], fun a _ => by simp only [NoCopy], rfl⟩
  | botL hb => exact ⟨.botL (hsub _ hb), by simp [weight], fun a _ => by simp only [NoCopy], rfl⟩
  | sImpL hm hs s1 s2 =>
      rw [weight_sImpL] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega
  | sImpR hm hs s0 =>
      rename_i Δ₀ x y
      have h0 : weight s0 ≤ 1 := by rw [weight_sImpR] at h; omega
      obtain ⟨s0', hw0, hn0, hc0⟩ :=
        leaf_refit_left s0 h0 (Γ' := x :: Γ') (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub z hz))
      exact ⟨.sImpR hm hs s0',
        by rw [weight_sImpR, weight_sImpR]; omega,
        fun a hno => by
          simp only [NoCopy] at hno ⊢
          exact ⟨hno.1, hn0 a⟩,
        by rw [cutCount_sImpR]; exact hc0⟩
  | sFour hm hs s0 =>
      rename_i Γ₁ b
      exact ⟨.sFour hm (fun z hz => boxes_sub hsub z (hs z hz)) s0,
        by rw [weight_sFour, weight_sFour]; omega,
        fun a hno => by simpa only [NoCopy] using hno,
        by
          rw [cutCount_sFour]
          exact cutCount_eq_zero_of_weight_le_two (by rw [weight_sFour] at h; omega)⟩
  | sT hm hs s0 =>
      rename_i Γ₁ b
      exact ⟨.sT (hsub _ hm) (fun z hz => hsub z (hs z hz)) s0,
        by rw [weight_sT, weight_sT]; omega,
        fun a hno => by simpa only [NoCopy] using hno,
        by
          rw [cutCount_sT]
          exact cutCount_eq_zero_of_weight_le_two (by rw [weight_sT] at h; omega)⟩
  | sD1 h1 hs s0 =>
      rename_i Γ₁ φ ψ
      exact ⟨.sD1 (Δ := Ψ) (hsub _ h1) (fun z hz => boxes_sub hsub z (hs z hz)) s0,
        by rw [weight_sD1, weight_sD1]; omega,
        fun a hno => by simpa only [NoCopy] using hno,
        by
          rw [cutCount_sD1]
          exact cutCount_eq_zero_of_weight_le_two (by rw [weight_sD1] at h; omega)⟩
  | sMon h1 h2 hs s1 s2 s3 =>
      rw [weight_sMon] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sD2 h1 h2 hs s1 s2 s3 =>
      rw [weight_sD2] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sCut hc s1 s2 =>
      rw [weight_sCut] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      omega

/-- **`⊥`-head strip of a right context.**  `Γ ⊢ c, ⊥, Δ` refits to
`Γ ⊢ c, stripBot Δ` when every non-`⊥` element of `⊥, Δ` survives. -/
def stripTail {Γ Δ Δ' : List Formula} {c : Formula} (s : SDer true Γ (c :: Δ))
    (h : weight s ≤ 2) (hsub : ∀ z ∈ Δ, z ≠ Formula.bot → z ∈ c :: Δ') :
    RightFit s (c :: Δ') :=
  refitRight s h (fun z hz hne => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact hsub z hz hne)

/-- **Deleting the head `⊥` of a right context.**  `Γ ⊢ ⊥, Δ` refits to `Γ ⊢ Δ'`
when every non-`⊥` element of `⊥, Δ` survives. -/
def stripHead {Γ Δ Δ' : List Formula} (s : SDer true Γ (Formula.bot :: Δ))
    (h : weight s ≤ 2) (hmem : ∀ z ∈ Formula.bot :: Δ, z ≠ Formula.bot → z ∈ Δ') :
    RightFit s Δ' :=
  refitRight s h hmem

/-- Deleting a redundant formula from the left context (weight at most two). -/
def trimLeft {Γ Ψ : List Formula} {a : Formula} (s : SDer true (a :: Γ) Ψ)
    (h : weight s ≤ 2) (ha : a ∈ Γ) : LeftFit s Γ :=
  refitLeft s h (fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · exact hz)

/-- Deleting a redundant formula from the right context (weight at most two). -/
def trimRight {Γ Ψ : List Formula} {a : Formula} (s : SDer true Γ (a :: Ψ))
    (h : weight s ≤ 2) (ha : a ∈ Ψ) : RightFit s Ψ :=
  refitRight s h (fun z hz _ => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ha
    · exact hz)

/-! ## 3. The `(2,2)` pair at the redundancy boundary -/

/-- **The `(2,2)` pair is settled when the cut formula is redundant on the left.**
The right premise `v : a, Γ ⊢ Δ` refits to `Γ ⊢ Δ` (weight two, hence unary over
a leaf) because the cut formula is in `Γ`: the leaf reconstruction removes `a`
from the premise contexts, which `SDer.mono` cannot do. -/
theorem settled_of_pairTwoTwo_of_cut_in_left {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hu : weight u = 2) (hv : weight v = 2) (ha : a ∈ Γ) :
    Settled (SDer.sCut hc u v) := by
  obtain ⟨v', hw, hnc, hc'⟩ := trimLeft v (by omega) ha
  exact settled_of_sCut_rebuilt_right (w := v') hw (fun _ => satCl_of_cutfree v' hc')
    (fun S hS a ha' => hnc a (hS a ha')) hc'

/-- **The `(2,2)` pair is settled when the cut formula is redundant on the
right.**  The left premise `u : Γ ⊢ a, Δ` refits to `Γ ⊢ Δ`, dually. -/
theorem settled_of_pairTwoTwo_of_cut_in_right {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hu : weight u = 2) (hv : weight v = 2) (ha : a ∈ Δ) :
    Settled (SDer.sCut hc u v) := by
  obtain ⟨u', hw, hnc, hc'⟩ := trimRight u (by omega) ha
  exact settled_of_sCut_rebuilt_left (w := u') hw (fun _ => satCl_of_cutfree u' hc')
    (fun S hS a ha' => hnc a (hS a ha')) hc'

/-- The `(2,2)` pair is settled whenever the cut formula occurs in either
conclusion context. -/
theorem settled_of_pairTwoTwo_of_cut_redundant {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hu : weight u = 2) (hv : weight v = 2) (ha : a ∈ Γ ∨ a ∈ Δ) :
    Settled (SDer.sCut hc u v) := by
  rcases ha with h | h
  · exact settled_of_pairTwoTwo_of_cut_in_left hu hv h
  · exact settled_of_pairTwoTwo_of_cut_in_right hu hv h

/-- **A further `(2,2)` sub-shape is settled**: when the left premise's root is
`D₁`, its conclusion right context is a parameter, so `D₁` re-fires at the cut's
own conclusion with the same premise — no redundancy is needed. -/
theorem settled_of_pairTwoTwo_of_sD1_left {Γ Δ : List Formula} {a : Formula}
    {Γ₁ : List Formula} {φ ψ : Formula}
    {hc : (true : Bool) = true} {h1 : Formula.ob φ ψ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ} {s : SDer true (φ :: Γ₁) []}
    {v : SDer true (a :: Γ) Δ}
    (hu : weight (SDer.sD1 (Δ := a :: Δ) h1 hsub s) = 2) (hv : weight v = 2) :
    Settled (SDer.sCut hc (SDer.sD1 (Δ := a :: Δ) h1 hsub s) v) := by
  have hw : weight (SDer.sD1 (Δ := Δ) h1 hsub s) ≤
      weight (SDer.sD1 (Δ := a :: Δ) h1 hsub s) := by
    rw [weight_sD1, weight_sD1]; omega
  have hcw : cutCount (SDer.sD1 (Δ := Δ) h1 hsub s) = 0 := by
    rw [cutCount_sD1]
    exact cutCount_eq_zero_of_weight_le_two (by rw [weight_sD1] at hu; omega)
  refine settled_of_sCut_rebuilt_left (v := v) (w := SDer.sD1 (Δ := Δ) h1 hsub s) hw
    (fun _ => satCl_of_cutfree _ hcw) ?_ hcw
  intro S hS b hb
  simp only [NoCopyAll] at hS ⊢
  have h := hS b hb
  simp only [NoCopy] at h ⊢
  exact h

/-! ## 4. The three `⊥`-head shapes are settled -/

/-- **`botImpL` is settled.**  The cut is `→L` over two leaves against `⊥L`.  Both
leaves are rebuilt after deleting the `⊥` the cut injects into their right
contexts: the atom witnesses never equal `⊥`, and `botL` ignores its right
context.  The reduct is the same `→L` node, at the cut's own conclusion. -/
theorem settled_of_sCut_botImpL {Γ Δ : List Formula} {x y : Formula} {Γ₁ : List Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer true Γ₁ (x :: Formula.bot :: Δ)}
    {s2 : SDer true (y :: Γ₁) (Formula.bot :: Δ)}
    {hb : Formula.bot ∈ Formula.bot :: Γ}
    (hu : weight (SDer.sImpL hm hsub s1 s2) ≤ 3) :
    Settled (SDer.sCut (a := Formula.bot) rfl (SDer.sImpL hm hsub s1 s2) (SDer.botL hb)) := by
  have h1 : weight s1 ≤ 2 := by
    rw [weight_sImpL] at hu
    have := weight_ge_one s2
    omega
  have h2 : weight s2 ≤ 2 := by
    rw [weight_sImpL] at hu
    have := weight_ge_one s1
    omega
  obtain ⟨s1', hw1, hn1, hc1⟩ :=
    stripTail (c := x) s1 h1 (Δ' := Δ) (fun z hz hne => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl hne
      · exact List.mem_cons_of_mem _ hz)
  obtain ⟨s2', hw2, hn2, hc2⟩ :=
    stripHead s2 h2 (Δ' := Δ) (fun z hz hne => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl hne
      · exact hz)
  refine settled_of_sCut_rebuilt_left (v := .botL hb) (w := .sImpL hm hsub s1' s2')
    ?_ ?_ ?_ ?_
  · rw [weight_sImpL, weight_sImpL]; omega
  · intro _; exact satCl_of_cutfree _ (by rw [cutCount_sImpL]; omega)
  · intro S hS b hb'
    simp only [NoCopyAll] at hS ⊢
    have h := hS b hb'
    simp only [NoCopy] at h ⊢
    exact ⟨h.1, hn1 b h.2.1, hn2 b h.2.2⟩
  · rw [cutCount_sImpL]; omega

/-- **`botT` is settled.**  The cut is `T` against `⊥L`.  The `T` premise at
weight at most two is rebuilt after deleting the head `⊥` of its right context,
and `T` re-fires at the cut's conclusion with its left context untouched. -/
theorem settled_of_sCut_botT {Γ Δ : List Formula} {b : Formula} {Γ₁ : List Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer true (b :: Γ₁) (Formula.bot :: Δ)}
    {hb : Formula.bot ∈ Formula.bot :: Γ}
    (hu : weight (SDer.sT hm hsub s) ≤ 3) :
    Settled (SDer.sCut (a := Formula.bot) rfl (SDer.sT hm hsub s) (SDer.botL hb)) := by
  have h0 : weight s ≤ 2 := by rw [weight_sT] at hu; omega
  obtain ⟨s', hw, hn, hc⟩ :=
    stripHead s h0 (Δ' := Δ) (fun z hz hne => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact absurd rfl hne
      · exact hz)
  refine settled_of_sCut_rebuilt_left (v := .botL hb) (w := .sT hm hsub s') ?_ ?_ ?_ ?_
  · rw [weight_sT, weight_sT]; omega
  · intro _; exact satCl_of_cutfree _ (by rw [cutCount_sT]; exact hc)
  · intro S hS b' hb'
    simp only [NoCopyAll] at hS ⊢
    have h := hS b' hb'
    simp only [NoCopy] at h ⊢
    exact ⟨h.1, hn b' h.2⟩
  · rw [cutCount_sT]; exact hc

/-- **`botImpR` is settled — including the `⊥`-tail case.**  The cut is `→R`
against `⊥L`; the `→R` premise at weight at most two is rebuilt at
`y, stripBot Δ₁`, deleting the `⊥` that the cut injects into the premise tail
while keeping every other element.  The `→R` principal is never `⊥`, so it lands
in `Δ`.  This is the shape `GbMDLStripeFour.botImpR` left open, and it closes
without using the tail's `⊥` at all. -/
theorem settled_of_sCut_botImpR {Γ Δ : List Formula} {x y : Formula} {Δ₁ : List Formula}
    {hm : Formula.imp x y ∈ Formula.bot :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Formula.bot :: Δ}
    {s : SDer true (x :: Γ) (y :: Δ₁)}
    {hb : Formula.bot ∈ Formula.bot :: Γ}
    (hu : weight (SDer.sImpR hm hsub s) ≤ 3) :
    Settled (SDer.sCut (a := Formula.bot) rfl (SDer.sImpR hm hsub s) (SDer.botL hb)) := by
  have h0 : weight s ≤ 2 := by rw [weight_sImpR] at hu; omega
  obtain ⟨s', hw, hn, hc⟩ :=
    stripTail (c := y) s h0 (Δ' := stripBot Δ₁) (fun z hz hne =>
      List.mem_cons_of_mem _ (mem_stripBot_of_ne hz hne))
  have hm' : Formula.imp x y ∈ Δ := GbMDL.mem_of_mem_cons_of_ne hm imp_ne_bot
  have hsub' : ∀ z ∈ stripBot Δ₁, z ∈ Δ := fun z hz =>
    GbMDL.mem_of_mem_cons_of_ne (hsub z (mem_stripBot hz))
      (fun he => not_mem_stripBot_bot Δ₁ (he ▸ hz))
  refine settled_of_sCut_rebuilt_left (v := .botL hb) (w := .sImpR hm' hsub' s')
    ?_ ?_ ?_ ?_
  · rw [weight_sImpR, weight_sImpR]; omega
  · intro _; exact satCl_of_cutfree _ (by rw [cutCount_sImpR]; exact hc)
  · intro S hS b hb'
    simp only [NoCopyAll] at hS ⊢
    have h := hS b hb'
    simp only [NoCopy] at h ⊢
    exact ⟨fun hz => h.1 (mem_stripBot hz), hn b h.2⟩
  · rw [cutCount_sImpR]; exact hc

/-! ## 5. The shrunk family -/

/-- **The residual family after the fifth rung.**  Only the `(2,2)` pair survives,
and only at the redundancy-free boundary: the cut formula occurs in neither
conclusion context.  The three `⊥`-head shapes of `GbMDLStripeFour.Obstructed`
are *gone* — they are settled unconditionally at premise sum at most four
(§4).  The `(2,2)` pairs with the cut formula in `Γ` or in `Δ` are settled too
(§3); what remains is the zone where the re-firing has no redundancy to consume
and the open cut lives. -/
inductive ObstructedFive : {Γ Δ : List Formula} → {a : Formula} →
    SDer true Γ (a :: Δ) → SDer true (a :: Γ) Δ → Prop where
  /-- The `(2,2)` pair with the cut formula in neither conclusion context. -/
  | pairTwoTwo {Γ Δ : List Formula} {a : Formula} (u : SDer true Γ (a :: Δ))
      (v : SDer true (a :: Γ) Δ) (hu : weight u = 2) (hv : weight v = 2)
      (hΓ : a ∉ Γ) (hΔ : a ∉ Δ) : ObstructedFive u v

/-- **The shrunk family, characterized exactly**: its members are precisely the
`(2,2)` pairs whose cut formula occurs in neither conclusion context. -/
theorem obstructedFive_iff {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} :
    ObstructedFive u v ↔ weight u = 2 ∧ weight v = 2 ∧ a ∉ Γ ∧ a ∉ Δ := by
  constructor
  · intro h
    cases h with
    | pairTwoTwo hu hv hΓ hΔ => exact ⟨hu, hv, hΓ, hΔ⟩
  · rintro ⟨hu, hv, hΓ, hΔ⟩
    exact .pairTwoTwo u v hu hv hΓ hΔ

/-- The shrunk family is contained in the fourth rung's family. -/
theorem obstructedFive_to_obstructed {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (h : ObstructedFive u v) :
    Obstructed u v := by
  cases h with
  | pairTwoTwo hu hv _ _ => exact .pairTwoTwo u v hu hv

/-- Every member of the shrunk family has premise weights `(2,2)`. -/
theorem obstructedFive_weights {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (h : ObstructedFive u v) :
    weight u = 2 ∧ weight v = 2 := by
  cases h with
  | pairTwoTwo hu hv _ _ => exact ⟨hu, hv⟩

/-- The shrunk family is inhabited: the open cut is in it. -/
theorem obstructedFive_openCut :
    ObstructedFive (a := Formula.atom 0) sderOpenCutLeft sderOpenCutRight := by
  refine .pairTwoTwo _ _ openCut_premise_weights.1 openCut_premise_weights.2 ?_ ?_
  · intro h
    simp at h
  · intro h
    simp at h

/-- The shrunk family is a *proper* sub-family of the fourth rung's: the
kernel-inhabited `botImpL` witness lies outside it (its left premise weighs
three). -/
theorem botImpL_witness_not_obstructedFive :
    ¬ ObstructedFive
      (a := Formula.bot)
      (SDer.sImpL (Γ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
        (Δ := Formula.bot :: [Formula.atom 4]) (Γ₁ := [Formula.atom 0])
        (x := Formula.atom 0) (y := Formula.atom 4)
        (by decide)
        (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · simp at hz)
        (SDer.ax (p := 0) (Γ := [Formula.atom 0])
          (Δ := Formula.atom 0 :: Formula.bot :: [Formula.atom 4]) (by decide) (by decide))
        (SDer.ax (p := 4) (Γ := Formula.atom 4 :: [Formula.atom 0])
          (Δ := Formula.bot :: [Formula.atom 4]) (by decide) (by decide)))
      (SDer.botL
        (Γ := Formula.bot :: [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
        (Δ := [Formula.atom 4]) (by decide)) := by
  intro h
  have hw := (obstructedFive_weights h).1
  rw [weight_sImpL, weight_ax, weight_ax] at hw
  omega

/-! ## 6. The rung on the shrunk family -/

/-- **The rung with the family shrunk**: every cut whose premise weights sum to at
most four is settled, except for the `(2,2)` pairs with the cut formula in
neither conclusion context. -/
theorem settled_or_obstructedFive_of_premise_sum_le_four {Γ Δ : List Formula}
    {a : Formula} {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ))
    (v : SDer true (a :: Γ) Δ) (h : weight u + weight v ≤ 4) :
    Settled (SDer.sCut hc u v) ∨ ObstructedFive u v := by
  have hu1 := weight_ge_one u
  have hv1 := weight_ge_one v
  rcases Nat.lt_or_ge (weight u) 2 with hu | hu
  · exact Or.inl (settled_of_sCut_of_left_light_of_right_three u v (by omega) (by omega))
  · rcases Nat.lt_or_ge (weight v) 2 with hv | hv
    · rcases eq_ax_or_botL_of_weight_le_one v (by omega) with ⟨q, h1, h2, rfl⟩ | ⟨hb, rfl⟩
      · exact Or.inl (settled_of_sCut_of_left_three_of_right_ax u (by omega))
      · by_cases hbot : Formula.bot ∈ Γ
        · exact Or.inl (.sCut_closed hc (.botL hbot) u _)
        · have ha : a = Formula.bot := by
            rcases List.mem_cons.mp hb with h' | h'
            · exact h'.symm
            · exact absurd h' hbot
          subst ha
          rcases settled_or_obstructed_of_sCut_botL u (by omega) with hs | ho
          · exact Or.inl hs
          · cases ho with
            | pairTwoTwo hu hv' _ _ => omega
            | botImpL hm hsub s1 s2 hb =>
                exact Or.inl (settled_of_sCut_botImpL (hu := by omega))
            | botT hm hsub s hb =>
                exact Or.inl (settled_of_sCut_botT (hu := by omega))
            | botImpR hm hsub htail s hb =>
                exact Or.inl (settled_of_sCut_botImpR (hu := by omega))
    · have hu2 : weight u = 2 := by omega
      have hv2 : weight v = 2 := by omega
      by_cases hΓ : a ∈ Γ
      · exact Or.inl (settled_of_pairTwoTwo_of_cut_in_left hu2 hv2 hΓ)
      · by_cases hΔ : a ∈ Δ
        · exact Or.inl (settled_of_pairTwoTwo_of_cut_in_right hu2 hv2 hΔ)
        · exact Or.inr (.pairTwoTwo u v hu2 hv2 hΓ hΔ)

/-- The weight form of the shrunk classification: every cut of weight at most ten
is settled or in the shrunk family. -/
theorem settled_or_obstructedFive_of_weight_le_ten {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 10) : Settled (SDer.sCut hc u v) ∨ ObstructedFive u v := by
  refine settled_or_obstructedFive_of_premise_sum_le_four u v ?_
  rw [weight_sCut] at hw
  omega

/-- **The rung on the closable family of the shrunk boundary**: a cut of premise
sum at most four outside `ObstructedFive` is settled. -/
theorem settled_of_premise_sum_le_four_of_not_obstructedFive {Γ Δ : List Formula}
    {a : Formula} {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ))
    (v : SDer true (a :: Γ) Δ) (h : weight u + weight v ≤ 4)
    (hno : ¬ ObstructedFive u v) : Settled (SDer.sCut hc u v) :=
  (settled_or_obstructedFive_of_premise_sum_le_four u v h).resolve_right hno

/-- **The weight form**: every cut of weight at most ten outside the shrunk
family is settled. -/
theorem settled_of_weight_le_ten_of_not_obstructedFive {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 10) (hno : ¬ ObstructedFive u v) :
    Settled (SDer.sCut hc u v) := by
  refine settled_of_premise_sum_le_four_of_not_obstructedFive u v ?_ hno
  rw [weight_sCut] at hw
  omega

/-! ## 7. The residual boundary and the floor -/

/-- A residual of weight at most ten lies in the shrunk family. -/
theorem cutResidual_obstructedFive_of_weight_le_ten {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (hw : weight (SDer.sCut hc u v) ≤ 10) :
    ObstructedFive u v := by
  have hw' := hw
  rw [weight_sCut] at hw'
  rcases settled_or_obstructedFive_of_premise_sum_le_four u v (by omega) with hs | ho
  · exact absurd hs hR.not_settled
  · exact ho

/-- **The floor moves on the shrunk family**: a residual outside `ObstructedFive`
weighs at least eleven. -/
theorem cutResidual_weight_ge_eleven_of_not_obstructedFive {Γ Δ : List Formula}
    {a : Formula} {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)}
    {v : SDer true (a :: Γ) Δ} (hR : CutResidual hc u v) (hno : ¬ ObstructedFive u v) :
    11 ≤ weight (SDer.sCut hc u v) :=
  Nat.le_of_not_lt fun hlt =>
    hR.not_settled (settled_of_weight_le_ten_of_not_obstructedFive (by omega) hno)

/-- **The `(3,1)` shape is gone from the weight-ten boundary**: a residual of
weight at most ten has premise weights exactly `(2,2)`.  This sharpens
`GbMDLStripeFour.cutResidual_weights_at_ten`, which still allowed `(3,1)`. -/
theorem cutResidual_weights_at_ten_five {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (hw : weight (SDer.sCut hc u v) ≤ 10) :
    weight u = 2 ∧ weight v = 2 :=
  obstructedFive_weights (cutResidual_obstructedFive_of_weight_le_ten hR hw)

/-- At a weight-ten residual of the shrunk family the cut formula is in neither
conclusion context: the redundancy cases are settled, so a residual cannot be
one of them. -/
theorem cutResidual_not_mem_of_weight_le_ten {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (hw : weight (SDer.sCut hc u v) ≤ 10) :
    a ∉ Γ ∧ a ∉ Δ := by
  cases cutResidual_obstructedFive_of_weight_le_ten hR hw with
  | pairTwoTwo _ _ hΓ hΔ => exact ⟨hΓ, hΔ⟩

/-! ## 8. Pinning the obstruction -/

/-- **The `(2,2)` shape, exactly**: a weight-two derivation is a unary rule over
a weight-one leaf.  This is why the `(2,2)` pair carries no reduct by re-firing:
both premises introduce their own principal into their own premise context, and
neither supplies the redundancy. -/
theorem weight_two_cases {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : weight t = 2) :
    (∃ (Γ₁ : List Formula) (Δ₁ : List Formula) (x y : Formula)
        (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
        (s : SDer true (x :: Γ) (y :: Δ₁)),
        weight s = 1 ∧ t = SDer.sImpR hm hsub s) ∨
      (∃ (Γ₁ : List Formula) (b : Formula) (hm : Formula.box b ∈ Δ)
        (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) (s : SDer true Γ₁ [b]),
        weight s = 1 ∧ t = SDer.sFour hm hsub s) ∨
      (∃ (Γ₁ : List Formula) (b : Formula) (hm : Formula.box b ∈ Γ)
        (hsub : ∀ z ∈ Γ₁, z ∈ Γ) (s : SDer true (b :: Γ₁) Δ),
        weight s = 1 ∧ t = SDer.sT hm hsub s) ∨
      (∃ (Γ₁ : List Formula) (φ ψ : Formula) (h1 : Formula.ob φ ψ ∈ Γ)
        (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) (s : SDer true (φ :: Γ₁) []),
        weight s = 1 ∧ t = SDer.sD1 (Δ := Δ) h1 hsub s) := by
  cases t with
  | ax hp hq => simp [weight] at h
  | botL hb => simp [weight] at h
  | sImpL hm hs s1 s2 =>
      rw [weight_sImpL] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega
  | sImpR hm hs s0 =>
      rename_i Δ₀ x y
      have h0 : weight s0 = 1 := by
        rw [weight_sImpR] at h
        have := weight_ge_one s0
        omega
      exact Or.inl ⟨Γ, Δ₀, x, y, hm, hs, s0, h0, rfl⟩
  | sFour hm hs s0 =>
      rename_i Γ₁ b
      have h0 : weight s0 = 1 := by
        rw [weight_sFour] at h
        have := weight_ge_one s0
        omega
      exact Or.inr (Or.inl ⟨Γ₁, b, hm, hs, s0, h0, rfl⟩)
  | sT hm hs s0 =>
      rename_i Γ₁ b
      have h0 : weight s0 = 1 := by
        rw [weight_sT] at h
        have := weight_ge_one s0
        omega
      exact Or.inr (Or.inr (Or.inl ⟨Γ₁, b, hm, hs, s0, h0, rfl⟩))
  | sD1 h1 hs s0 =>
      rename_i Γ₁ φ ψ
      have h0 : weight s0 = 1 := by
        rw [weight_sD1] at h
        have := weight_ge_one s0
        omega
      exact Or.inr (Or.inr (Or.inr ⟨Γ₁, φ, ψ, h1, hs, s0, h0, rfl⟩))
  | sMon h1 h2 hs s1 s2 s3 =>
      rw [weight_sMon] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sD2 h1 h2 hs s1 s2 s3 =>
      rw [weight_sD2] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      have h3' := weight_ge_one s3
      omega
  | sCut hc s1 s2 =>
      rw [weight_sCut] at h
      have h1' := weight_ge_one s1
      have h2' := weight_ge_one s2
      omega

/-- **The failing `CtxLe` at the cut's left premise**: if the cut formula is not
already in `Γ`, no weakening promotion can re-fire a rule at the cut's conclusion
`Γ ⊢ Δ`, because the premise context `a, Γ` is not contained in `Γ`.  This is the
precise hypothesis `GbMDLPromote` needs and no shell supplies. -/
theorem not_ctxLe_of_not_mem_left {a : Formula} {Γ Δ : List Formula} (ha : a ∉ Γ) :
    ¬ CtxLe (a :: Γ) Δ Γ Δ := by
  intro h
  exact ha (h.left a List.mem_cons_self)

/-- Dually on the right: `a, Δ` is not contained in `Δ`. -/
theorem not_ctxLe_of_not_mem_right {a : Formula} {Γ Δ : List Formula} (ha : a ∉ Δ) :
    ¬ CtxLe Γ (a :: Δ) Γ Δ := by
  intro h
  exact ha (h.right a List.mem_cons_self)

/-- **The `botImpR` tail obstruction, pinned**: the re-firing at the cut's
conclusion needs `Δ₁ ⊆ Δ`, and a tail containing `⊥` cannot be contained in a
right context that does not.  This is why `GbMDLStripeFour.Obstructed.botImpR`
carries `⊥ ∈ Δ₁`: the standard move has no containment to consume.  §4 shows the
move is not necessary — the premise is rebuilt instead. -/
theorem botImpR_tail_not_subset {Δ₁ Δ : List Formula} (hbot : Formula.bot ∈ Δ₁)
    (hnot : Formula.bot ∉ Δ) : ¬ (∀ z ∈ Δ₁, z ∈ Δ) :=
  fun h => hnot (h _ hbot)

/-- **The previously obstructed witness is settled.**  The cut whose shape
`GbMDLStripeFour.botImpL_witness_weights` records as `Obstructed` — premise
weights `(3,1)` and a conclusion that is not closed
(`not_discharge_botImpL_witness`) — is in the repaired-cut class: the reduct is
the same `→L` node with its two leaves rebuilt after deleting the `⊥` the cut
injects into their tails. -/
theorem botImpL_witness_settled :
    Settled (SDer.sCut (a := Formula.bot) rfl
      (SDer.sImpL (Γ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
        (Δ := Formula.bot :: [Formula.atom 4]) (Γ₁ := [Formula.atom 0])
        (x := Formula.atom 0) (y := Formula.atom 4)
        (by decide)
        (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · simp at hz)
        (SDer.ax (p := 0) (Γ := [Formula.atom 0])
          (Δ := Formula.atom 0 :: Formula.bot :: [Formula.atom 4]) (by decide) (by decide))
        (SDer.ax (p := 4) (Γ := Formula.atom 4 :: [Formula.atom 0])
          (Δ := Formula.bot :: [Formula.atom 4]) (by decide) (by decide)))
      (SDer.botL
        (Γ := Formula.bot :: [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
        (Δ := [Formula.atom 4]) (by decide))) :=
  settled_of_sCut_botImpL (hu := by rw [weight_sImpL, weight_ax, weight_ax]; omega)

/-- **The open cut's supplied step, checked.**  `GbMDLOpenCut.settled_sderOpenCut`
settles the open cut through `openCut_relocStep`, whose target `derOpenCutSat`
*is* a cut-free reduct of weight `2` of the same conclusion — a genuine reduct,
but obtained by independent reconstruction, not by re-firing either premise.
The `(2,2)` shape at the redundancy-free boundary is therefore settled in this
one instance without any reduction from the premises. -/
theorem openCut_reduct_cutfree :
    cutCount derOpenCutSat = 0 ∧ weight derOpenCutSat = 2 ∧
      weight derOpenCutSat ≤ weight sderOpenCut :=
  ⟨cutfree_derOpenCutSat, weight_derOpenCutSat,
    by rw [weight_derOpenCutSat, weight_sderOpenCut]; omega⟩

/-! ## 9. The fifth stripe, assembled -/

/-- **The fifth rung, assembled**: the rung with the shrunk family, in premise-sum
and weight form; the residual boundary and the floor on the complement; the
`(2,2)`-only premise shape at weight ten; and the redundancy-free boundary at a
residual. -/
theorem stripe_five_exact :
    (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        weight u + weight v ≤ 4 → Settled (SDer.sCut hc u v) ∨ ObstructedFive u v) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        weight u + weight v ≤ 4 → ¬ ObstructedFive u v → Settled (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        weight (SDer.sCut hc u v) ≤ 10 → ¬ ObstructedFive u v →
          Settled (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → weight (SDer.sCut hc u v) ≤ 10 → ObstructedFive u v) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → ¬ ObstructedFive u v → 11 ≤ weight (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → weight (SDer.sCut hc u v) ≤ 10 →
          weight u = 2 ∧ weight v = 2) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → weight (SDer.sCut hc u v) ≤ 10 → a ∉ Γ ∧ a ∉ Δ) :=
  ⟨fun h => settled_or_obstructedFive_of_premise_sum_le_four _ _ h,
    fun h hno => settled_of_premise_sum_le_four_of_not_obstructedFive _ _ h hno,
    fun hw hno => settled_of_weight_le_ten_of_not_obstructedFive hw hno,
    fun hR hw => cutResidual_obstructedFive_of_weight_le_ten hR hw,
    fun hR hno => cutResidual_weight_ge_eleven_of_not_obstructedFive hR hno,
    fun hR hw => cutResidual_weights_at_ten_five hR hw,
    fun hR hw => cutResidual_not_mem_of_weight_le_ten hR hw⟩

end Scripture.Vedic.GbMDLStripeFive
