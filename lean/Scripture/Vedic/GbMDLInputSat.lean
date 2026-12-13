import Scripture.Vedic.GbMDLInput
import Scripture.Vedic.GbMDLNestedCut

/-!
# Layer 3 — GbMDL: the additive support closure and the exact residue of the input side

`Scripture.Vedic.GbMDLInput` isolates the input-side ingredient of syntactic cut
elimination: `InputSatCl`, the same-conclusion closure

`∀ {Γ Δ}, Der true Γ Δ → ∃ s : SDer true Γ Δ, SatCl s`,

and proves that it is *not* obtained by the identity-tail translation
(`GbMDLInput.fullTail_satCl_false`: the `inputWitness` family copies the cut
formula into a `T` tail).  The two repairs a tail-trimming transfer would need
are strengthening and are refuted (`GbMDLInput.left_tail_trim_false`,
`GbMDLInput.right_tail_trim_false`).  This module takes the remaining route
seriously: an **additive closure on derivations**, i.e. a recursive operator
that *rebuilds* the derivation rather than deleting data from the given one,
with an exact account of what it reaches and what it does not.

## What is proved

### §1. The carried invariant and its closure algebra

The invariant is the sibling module's `SatClS S` (`SatCl` plus the premise-side
component `NoCopyAll S`).  Its rule laws are proved here in the form the
closure consumes:

* `satClS_iff`, `satClS_sat`, `satClS_component`, `satClS_nil_iff`,
  `satClS_of_satCl` — the invariant is exactly `SatCl ∧ NoCopyAll S`, its two
  projections, and at `S = []` it is exactly `SatCl`.
* `satClS_ax`, `satClS_botL` — leaves carry every component list (they have no
  explicit tail).
* `satClS_sImpL_iff`, `satClS_sImpR_iff`, `satClS_sFour_iff`, `satClS_sT_iff`,
  `satClS_sMon_iff`, `satClS_sD1_iff`, `satClS_sD2_iff` — every non-cut rule
  passes the component list unchanged to its premises and adds exactly one
  side condition, that its **explicit tail avoids `S`**.
* `satClS_sCut_iff`, `satClS_cut` — **the carrying step**.  A cut node on `a`
  carries the *extended* list `S ++ sub a` into both premises and carries
  nothing else.  This is the precise sense in which the closure is *carried*:
  the only list a node adds is the subformula closure of the formula it cuts.

### §2. The additive support closure `core` / `coreAt`

`drop a l` is the list `l` with `a` removed; the lemmas `mem_drop`,
`drop_subset`, `subset_cons_drop`, `subset_cons_append_drop`,
`subset_cons_double_append_drop`, `subset_append_append_left`,
`subset_append_append_right`, `drop_subset_of_cons`, `mem_of_cons_of_ne` are
its calculus.  §3 proves the measures and the tail laws.

`coreCtx t` computes, **by structural recursion on the derivation**, a pair of
sub-contexts `(Γ', Δ')` — the *support* of `t`: the formulas the derivation
genuinely demands, with each rule's own principal-side formulas removed
(`drop x`, `drop y`, `drop b`, `drop φ`, ...).  `core t : SDer c Γ' Δ'` is the
same rule skeleton over that support, and `coreL_sub` / `coreR_sub` prove
`Γ' ⊆ Γ`, `Δ' ⊆ Δ`.  `coreAt t : SDer c Γ Δ` weakens `core t` back to the
original conclusion.  Hence:

* **termination** — `core` and `coreCtx` are structural recursions on `t`
  (no well-founded relation, no fuel); `ssize_core`, `scrk_core`,
  `ssize_coreAt`, `scrk_coreAt` prove the shape and cut rank are preserved;
* **same conclusion** — `coreAt t : SDer c Γ Δ` by construction;
* **the tail law** — `noCopy_core_sImpL_iff`, `noCopy_core_sImpR_iff`,
  `noCopy_core_sT_iff`, `noCopy_core_sCut_iff` compute the exact explicit tail
  of every rule node of `core` in terms of the supports (`satCl_coreAt_iff` is
  the same statement for `SatCl` itself).

The direction of the operator is forced: the `noCopy_*_not_of_mem` laws
(`noCopy_sImpL_not_of_mem`, `noCopy_sImpR_not_of_mem`, `noCopy_sFour_not_of_mem`,
`noCopy_sT_not_of_mem`, `noCopy_sMon_not_of_mem`, `noCopy_sD1_not_of_mem`,
`noCopy_sD2_not_of_mem`) show that a tail
containing `a` fails `NoCopy a` outright, so an *additive closure on tails*
(adding formulas to a tail) can only destroy the invariant; the additive
content has to be in the derivation (`core` rebuilds the premises), not in the
tail.

### §4. The exact gap, kernel-checked

The support-minimal form is **not** saturated in general.  The witness
`slackWitness : SDer true [□q, ob ⊥ p] []` cuts on `□(ob ⊥ p)` with a `T` node
whose `⊥`-rule premise genuinely demands `ob ⊥ p` in its tail:

* `not_noCopy_core_sT_of_mem` — the general mechanism: a `T` node whose support
  contains `a ≠ b` fails `NoCopy a` in the core;
* `obP`, `boxQ`, `slackBotL`, `slackInner`, `slackRight`, `slackLeft`,
  `slackWitness` — the concrete derivation, and `coreCtx_slackInner`,
  `coreCtx_slackRight`, `coreCtx_slackWitness`, `core_tail_slack` the
  kernel-checked support computations showing `ob ⊥ p` survives into the `T`
  tail;
* `mem_sub_box_self`, `not_noCopy_core_slackRight`,
  `not_satCl_core_slackWitness` — `ob ⊥ p` is a subformula of the cut formula
  and the operator's output fails `NoCopy` (hence `SatCl`) at that node;
* `slackLeftReloc`, `slackRightReloc`, `slackRelocated`, `satCl_slackRelocated`
  — the relocated derivation: the `D₁` node is moved above the `T` node, no tail
  is trimmed, and the result is `SatCl`;
* `core_gap_summary` — the sharp form: a derivation of a derivable sequent whose
  support-minimal form is **not** `SatCl`, together with the `SatCl` derivation
  `slackRelocated` of the *same* sequent.

The relocated witness moves the `D₁` node above the `T` node (rule relocation)
instead of touching the tail: this is exactly the operation the operator lacks,
and it shows the failure is the operator's, not the statement's.  `CoreSat`
("the support-minimal form is always saturated") is therefore refuted
(`coreSat_false`) and `inputSatCl_of_coreSat` shows it would have sufficed.

### §6. The fragments the closure does reach

* `satCl_coreAt_of_cutfree` — on a cut-free derivation the closure is
  saturated (there are no cut nodes to constrain its tails).
* `noCopy_liftTrue`, `noCopyAll_liftTrue`, `satClS_liftTrue` — the cut-free
  lift preserves the carried component, so `satClS_liftTrue` is the carried
  transfer for cut-free sources.
* `inputSatCl_of_cutfree` — every cut-free `GbMDL` derivation has a
  same-conclusion `SatCl` variant derivation.
* `inputSatCl_of_lowCuts`, `InputSatClDerLow`, `inputSatClDerLow_holds` — the
  rank-zero fragment: `GbMDLInput.gderiv_of_lowCuts` eliminates the cuts
  *syntactically* (via `GbMDL.gderiv_rank_zero_cut`), and the lift of the
  resulting cut-free derivation is saturated.  This is the largest `Der`-level
  class on which the closure is constructed here with no semantic ingredient.

### §5. The carried input statement and the composition with `GbMDLNestedCut`

* `InputSatClS S` — the carried input closure at a fixed list; at `S = []` it is
  exactly `InputSatCl` (`inputSatClS_nil_iff`), and it is stronger in general.
* `InputSatClUniform` — the closure carried at every list.
* `satClS_of_subset`, `inputSatClS_of_subset` — the component is monotone:
  carrying a larger list implies carrying a smaller one.
* `inputSatCl_of_inputSatClS`, `inputSatCl_of_uniform`,
  `inputSatClDer_of_inputSatClS` — forgetting the carried component.
* `inputTransfer_of_satClSStep_and_inputSatClS`,
  `gderiv_of_satClSStep_and_inputSatClS` — the composed endform: the
  component-carrying step `GbMDLNestedCut.SatClSStep` for all ranks together
  with the carried input closure gives `InputTransfer`, by the sibling module's
  `inputTransfer_of_satClSStep_and_inputSatCl`.

### §7. The discharge calculus: closed conclusions

`Discharge c Γ Δ` is the type of *closed* sequents — those with a canonical
derivation whose explicit tails are all empty: the initial sequents (`ax`), the
explosive one (`botL`), and the obligation shapes whose `⊥`-condition trivialises
the rule premise (`d1bot`, `tbot`, `monbot`, `d2bot`).  `Discharge.der` builds the
derivation, `EmptyTails` records the all-tails-empty property,
`emptyTails_discharge` and `emptyTails_noCopyAll` turn it into `NoCopyAll` for
every component list, and `satCl_discharge` / `satClS_discharge` conclude
`SatCl` / `SatClS S` for every `S`.

The termination measure is built here too: `cutCount` counts the cut nodes
(with its recursion equations `cutCount_ax` … `cutCount_sCut`),
`cutCount_pos_of_cut` makes a cut positive, `ssize_discharge_le` bounds a
discharge by `4`, `cutCount_discharge` makes it cut-free, and
`weight t = 5 * cutCount t + ssize t` is the single-natural-number measure.
`weight_lt_of_le_lt` is its strictly-decreasing step lemma.

### §8. The relocation step: promoting a context-abstract rule

`RelocStep t` is a structure carrying a same-conclusion derivation `der` of `t`
with `weight der < weight t`, plus the transfers `SatCl t → SatCl der` and
`NoCopyAll S t → NoCopyAll S der`: a relocation never introduces an obligation.

* `RelocStep.cutDischarge` — **the cut-discharge relocation**: a cut node whose
  conclusion is closed is replaced by `Discharge.der`.  This is the general form
  of the §4 relocation.
* `ParentWrap F` and `RelocStep.promote` — the **promotion interface**: a
  single-premise rule shell `F` is replaced by a relocant of its premise, and the
  invariant is transported through the shell.  `parentWrap_sImpR`,
  `parentWrap_sFour`, `parentWrap_sT`, `parentWrap_sD1` are the four shells used
  below.
* `RelocStep.promote_d1`, `RelocStep.promote_four`, `RelocStep.promote_d2`,
  `RelocStep.promote_mon` — **the context-abstract promotions**: a `D₁`, `D₂`,
  `Mon` or `Four` node is moved from a premise position to the root of its
  parent (the `D₁`-above-`T` pattern of `slackLeftReloc`/`slackRightReloc`,
  generalized).  Its rule premises are unchanged; only its side conditions at
  the new conclusion (principal membership, boxed tail) are required.
* `relocStep_terminates` — **termination**: there is no infinite chain of
  relocation steps, because each one strictly decreases `weight`.
* `discharge_slackWitness_conclusion` records that the §4 slack witness's cut
  conclusion is closed (its left context contains `ob ⊥ p`), so the cut-discharge
  relocation replaces it — the §4 witness seen from §7.

### §9. The relocation class and the composed endgame

`BadCutFree h` is the class of cumulative derivations every cut of which has a
closed conclusion.  On it the input side is closed *syntactically and
unconditionally*:

* `sder_cutfree_of_badCutFree` — every `BadCutFree` derivation has a
  same-conclusion **cut-free** variant derivation: closed cuts are replaced by
  `Discharge.der`, the remaining rules are re-fired with their identity tails,
  and the cut case never recurses into its premises.  `satCl_of_cutfree` turns
  the result into `SatCl`, so `sder_satCl_of_badCutFree` follows, and
  `sderToFalse` lowers the cut-free `true`-derivation to `SDer false`.
* `gderiv_of_badCutFree` — **unconditional syntactic cut elimination on the
  class**: `BadCutFree` derivations have a cut-free `GbMDL` derivation, with no
  `SatClSStep`, `InputSatCl` or semantic ingredient.
* `InputSatClDerClosedCuts`, `inputSatClDerClosedCuts_holds` — the `Der`-shaped
  input closure restricted to the class.
* `gderiv_of_satClSStep_and_badCutFree` — **the composed endgame on the class**:
  the peer module's `SatClSStep` for all ranks plus the relocation closure gives
  cut elimination for every cumulative derivation in the class; on this class
  the peer's step is not even needed (`gderiv_of_badCutFree`), so the theorem
  records that the pair (their splice-discharge, this relocation) completes the
  chain there.  (The unrestricted composed endform stays
  `inputTransfer_of_satClSStep_and_inputSatClS` /
  `gderiv_of_satClSStep_and_inputSatClS`, restated next to it as
  `inputTransfer_of_satClSStep_and_inputSatClS_endform`.)
* `derClosedCutLeft`, `derClosedCutRight`, `derClosedCut`,
  `derClosedCut_badCutFree` — the §4 witness at the `Der` level, checked to lie
  in the class.
* `derOpenCut`, `not_discharge_open`, `relocation_gap` — **the exact remaining
  shape**: `⊢ p → p` cut against itself has a cut conclusion with *no*
  `Discharge` (`not_discharge_open`), while the sequent itself has a `SatCl`
  derivation (`relocation_gap`).  The boundary of the operator is therefore a
  cut whose conclusion is not closed and whose bad tail can only be removed by
  promoting a **context-carrying** child (`→R`, `→L`, `T`, `Cut`), whose own
  premise context must be weakened *down* to the parent's — the one operation
  the `RelocStep.promote_*` family does not provide.

## What remains, exactly

1. **`InputSatCl` in full is not proved here syntactically.**  §7–§9 turn the
   §4 witness trick into a general operator: the discharge calculus, the
   `RelocStep` measure, and the `BadCutFree` relocation class, which is closed
   *unconditionally on the input side* (§9).  What remains is the promotion of a
   **context-carrying** child — an `→R`/`→L`/`T`/`Cut` premise whose own context
   must be weakened down to the parent's conclusion (`RelocStep.promote_*` only
   covers the context-abstract `D₁`/`D₂`/`Mon`/`Four` children) — and the shape
   of `derOpenCut`, a cut whose conclusion is not closed (`relocation_gap`).
   A larger tail cannot help (`noCopy_*_not_of_mem`) and neither can a smaller
   one (`GbMDLInput.left_tail_trim_false`,
   `GbMDLInput.right_tail_trim_false`).
2. **`SatClSStep`** remains the other factor of the sibling endform; this module
   does not touch it.
3. **The fragments** are cut-free, rank-zero (§6) and the closed-cut
   relocation class (§9).  `SingleCut` and the full `InputSatCl` are where the
   remaining syntactic work lives; the pair (the peer module's `SatClSStep`,
   the relocation closure of §9) already completes the chain on the class.

## Axiom profile

Every declaration uses only a subset of `[propext, Quot.sound]`; no
`Classical.choice`, no semantic ingredient, no `cut_admissible`.  No
`sorry`/`admit`/`axiom`/`native_decide` occurs.  The witness computations use
`decide` on concrete formulas only.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLInputSat

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInput
open Scripture.Vedic.GbMDLCutElim

/-! ## 1. The carried invariant: the closure algebra of `SatClS` -/

/-- The carried invariant is exactly saturation plus S-cleanliness of every
explicit tail. -/
theorem satClS_iff {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    (t : SDer c Γ Δ) : (SatClS S t ↔ SatCl t ∧ NoCopyAll S t) := Iff.rfl

/-- The two projections of the carried invariant (identical to the sibling
module's `satClS_satCl` / `satClS_noCopyAll`, restated here for the local
interface). -/
theorem satClS_sat {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : SatClS S t) : SatCl t := h.1

theorem satClS_component {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : SatClS S t) : NoCopyAll S t := h.2

/-- The empty carried list is exactly `SatCl`. -/
theorem satClS_nil_iff {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) :
    (SatClS [] t ↔ SatCl t) := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun a ha => by simp at ha⟩

theorem satClS_of_satCl {c : Bool} {Γ Δ : List Formula} {t : SDer c Γ Δ}
    (h : SatCl t) : SatClS [] t :=
  (satClS_nil_iff t).mpr h

/-- A cut node carries the extended list `S ++ sub a` into both premises, and
carries nothing else: this is the exact recursion of the closure at the cut
rule. -/
theorem satClS_sCut_iff {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {S : List Formula} (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    (SatClS S (SDer.sCut hc u v) ↔ SatClS (S ++ sub a) u ∧ SatClS (S ++ sub a) v) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    obtain ⟨hsub, hcl1, hcl2⟩ := (satCl_cut hc u v).mp hcl
    obtain ⟨hn1, hn2⟩ := (noCopyAll_cut_iff hc u v).mp hnc
    exact ⟨⟨hcl1, (noCopyAll_append_iff u).mpr ⟨hn1, fun c hc' => (hsub c hc').1⟩⟩,
      ⟨hcl2, (noCopyAll_append_iff v).mpr ⟨hn2, fun c hc' => (hsub c hc').2⟩⟩⟩
  · rintro ⟨⟨hcl1, hn1⟩, ⟨hcl2, hn2⟩⟩
    obtain ⟨hnS1, hnsub1⟩ := (noCopyAll_append_iff u).mp hn1
    obtain ⟨hnS2, hnsub2⟩ := (noCopyAll_append_iff v).mp hn2
    exact ⟨(satCl_cut hc u v).mpr ⟨fun c hc' => ⟨hnsub1 c hc', hnsub2 c hc'⟩, hcl1, hcl2⟩,
      (noCopyAll_cut_iff hc u v).mpr ⟨hnS1, hnS2⟩⟩

/-- The carry direction of the cut law: premises carrying `S ++ sub a` yield a
cut node carrying `S`. -/
theorem satClS_cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {S : List Formula} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hu : SatClS (S ++ sub a) u) (hv : SatClS (S ++ sub a) v) :
    SatClS S (SDer.sCut hc u v) :=
  (satClS_sCut_iff hc u v).mpr ⟨hu, hv⟩

theorem satClS_ax {S : List Formula} {c : Bool} {Γ Δ : List Formula} {p : Nat}
    {hp : Formula.atom p ∈ Γ} {hq : Formula.atom p ∈ Δ} :
    SatClS S (SDer.ax hp hq : SDer c Γ Δ) := by
  refine ⟨?_, ?_⟩
  · simp only [SatCl]
  · intro a _
    simp only [NoCopy]

theorem satClS_botL {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    {hb : Formula.bot ∈ Γ} :
    SatClS S (SDer.botL hb : SDer c Γ Δ) := by
  refine ⟨?_, ?_⟩
  · simp only [SatCl]
  · intro a _
    simp only [NoCopy]

theorem satClS_sImpL_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {S : List Formula} {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ} :
    (SatClS S (SDer.sImpL hm hsub s1 s2) ↔
      (∀ a ∈ S, a ∉ Γ₁) ∧ SatClS S s1 ∧ SatClS S s2) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    have hcl' : SatCl s1 ∧ SatCl s2 := by simpa only [SatCl] using hcl
    exact ⟨fun a ha => (noCopy_sImpL_iff (a := a)).mp (hnc a ha) |>.1,
      ⟨hcl'.1, fun a ha => (noCopy_sImpL_iff (a := a)).mp (hnc a ha) |>.2.1⟩,
      ⟨hcl'.2, fun a ha => (noCopy_sImpL_iff (a := a)).mp (hnc a ha) |>.2.2⟩⟩
  · rintro ⟨htail, ⟨hcl1, hnc1⟩, ⟨hcl2, hnc2⟩⟩
    refine ⟨?_, ?_⟩
    · simpa only [SatCl] using ⟨hcl1, hcl2⟩
    · intro a ha
      exact (noCopy_sImpL_iff (a := a)).mpr ⟨htail a ha, hnc1 a ha, hnc2 a ha⟩

theorem satClS_sImpR_iff {c : Bool} {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {S : List Formula} {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)} :
    (SatClS S (SDer.sImpR hm hsub s) ↔ (∀ a ∈ S, a ∉ Δ₁) ∧ SatClS S s) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    have hcl' : SatCl s := by simpa only [SatCl] using hcl
    exact ⟨fun a ha => (noCopy_sImpR_iff (a := a)).mp (hnc a ha) |>.1,
      ⟨hcl', fun a ha => (noCopy_sImpR_iff (a := a)).mp (hnc a ha) |>.2⟩⟩
  · rintro ⟨htail, ⟨hcl, hnc⟩⟩
    refine ⟨?_, ?_⟩
    · simpa only [SatCl] using hcl
    · intro a ha
      exact (noCopy_sImpR_iff (a := a)).mpr ⟨htail a ha, hnc a ha⟩

theorem satClS_sFour_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {S : List Formula} {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c Γ₁ [b]} :
    (SatClS S (SDer.sFour hm hsub s) ↔ (∀ a ∈ S, a ∉ Γ₁) ∧ SatClS S s) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    have hcl' : SatCl s := by simpa only [SatCl] using hcl
    exact ⟨fun a ha => (noCopy_sFour_iff (a := a)).mp (hnc a ha) |>.1,
      ⟨hcl', fun a ha => (noCopy_sFour_iff (a := a)).mp (hnc a ha) |>.2⟩⟩
  · rintro ⟨htail, ⟨hcl, hnc⟩⟩
    refine ⟨?_, ?_⟩
    · simpa only [SatCl] using hcl
    · intro a ha
      exact (noCopy_sFour_iff (a := a)).mpr ⟨htail a ha, hnc a ha⟩

theorem satClS_sT_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {S : List Formula} {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ} :
    (SatClS S (SDer.sT hm hsub s) ↔ (∀ a ∈ S, a ∉ Γ₁) ∧ SatClS S s) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    have hcl' : SatCl s := by simpa only [SatCl] using hcl
    exact ⟨fun a ha => (noCopy_sT_iff (a := a)).mp (hnc a ha) |>.1,
      ⟨hcl', fun a ha => (noCopy_sT_iff (a := a)).mp (hnc a ha) |>.2⟩⟩
  · rintro ⟨htail, ⟨hcl, hnc⟩⟩
    refine ⟨?_, ?_⟩
    · simpa only [SatCl] using hcl
    · intro a ha
      exact (noCopy_sT_iff (a := a)).mpr ⟨htail a ha, hnc a ha⟩

theorem satClS_sMon_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {S : List Formula} {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    (SatClS S (SDer.sMon h1 h2 hsub s1 s2 s3) ↔
      (∀ a ∈ S, a ∉ Γ₁) ∧ SatClS S s1 ∧ SatClS S s2 ∧ SatClS S s3) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    have hcl' : SatCl s1 ∧ SatCl s2 ∧ SatCl s3 := by simpa only [SatCl] using hcl
    exact ⟨fun a ha => (noCopy_sMon_iff (a := a)).mp (hnc a ha) |>.1,
      ⟨hcl'.1, fun a ha => (noCopy_sMon_iff (a := a)).mp (hnc a ha) |>.2.1⟩,
      ⟨hcl'.2.1, fun a ha => (noCopy_sMon_iff (a := a)).mp (hnc a ha) |>.2.2.1⟩,
      ⟨hcl'.2.2, fun a ha => (noCopy_sMon_iff (a := a)).mp (hnc a ha) |>.2.2.2⟩⟩
  · rintro ⟨htail, ⟨hcl1, hnc1⟩, ⟨hcl2, hnc2⟩, ⟨hcl3, hnc3⟩⟩
    refine ⟨?_, ?_⟩
    · simpa only [SatCl] using ⟨hcl1, hcl2, hcl3⟩
    · intro a ha
      exact (noCopy_sMon_iff (a := a)).mpr ⟨htail a ha, hnc1 a ha, hnc2 a ha, hnc3 a ha⟩

theorem satClS_sD1_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {S : List Formula} {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []} :
    (SatClS S (SDer.sD1 (Δ := Δ) h1 hsub s) ↔ (∀ a ∈ S, a ∉ Γ₁) ∧ SatClS S s) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    have hcl' : SatCl s := by simpa only [SatCl] using hcl
    exact ⟨fun a ha => (noCopy_sD1_iff (a := a)).mp (hnc a ha) |>.1,
      ⟨hcl', fun a ha => (noCopy_sD1_iff (a := a)).mp (hnc a ha) |>.2⟩⟩
  · rintro ⟨htail, ⟨hcl, hnc⟩⟩
    refine ⟨?_, ?_⟩
    · simpa only [SatCl] using hcl
    · intro a ha
      exact (noCopy_sD1_iff (a := a)).mpr ⟨htail a ha, hnc a ha⟩

theorem satClS_sD2_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {S : List Formula} {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    (SatClS S (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) ↔
      (∀ a ∈ S, a ∉ Γ₁) ∧ SatClS S s1 ∧ SatClS S s2 ∧ SatClS S s3) := by
  constructor
  · rintro ⟨hcl, hnc⟩
    have hcl' : SatCl s1 ∧ SatCl s2 ∧ SatCl s3 := by simpa only [SatCl] using hcl
    exact ⟨fun a ha => (noCopy_sD2_iff (a := a)).mp (hnc a ha) |>.1,
      ⟨hcl'.1, fun a ha => (noCopy_sD2_iff (a := a)).mp (hnc a ha) |>.2.1⟩,
      ⟨hcl'.2.1, fun a ha => (noCopy_sD2_iff (a := a)).mp (hnc a ha) |>.2.2.1⟩,
      ⟨hcl'.2.2, fun a ha => (noCopy_sD2_iff (a := a)).mp (hnc a ha) |>.2.2.2⟩⟩
  · rintro ⟨htail, ⟨hcl1, hnc1⟩, ⟨hcl2, hnc2⟩, ⟨hcl3, hnc3⟩⟩
    refine ⟨?_, ?_⟩
    · simpa only [SatCl] using ⟨hcl1, hcl2, hcl3⟩
    · intro a ha
      exact (noCopy_sD2_iff (a := a)).mpr ⟨htail a ha, hnc1 a ha, hnc2 a ha, hnc3 a ha⟩

/-! ## 2. The additive support closure -/

abbrev drop (a : Formula) (l : List Formula) : List Formula :=
  l.filter (fun x => decide (x ≠ a))

theorem mem_drop {a x : Formula} {l : List Formula} :
    (x ∈ drop a l) ↔ x ∈ l ∧ x ≠ a := by
  simp only [drop, List.mem_filter, decide_eq_true_eq]

theorem drop_subset {a : Formula} {l : List Formula} : drop a l ⊆ l := by
  intro x hx
  exact (mem_drop.mp hx).1

theorem subset_cons_drop {a : Formula} {l : List Formula} : l ⊆ a :: drop a l := by
  intro x hx
  by_cases h : x = a
  · rw [h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (mem_drop.mpr ⟨hx, h⟩)

theorem mem_of_cons_of_ne {a x : Formula} {l : List Formula} (h : x ∈ a :: l) (hne : x ≠ a) :
    x ∈ l := by
  rcases List.mem_cons.mp h with h' | h'
  · rw [h'] at hne; exact absurd rfl hne
  · exact h'

theorem subset_cons_append_drop {a : Formula} {l t : List Formula} :
    l ⊆ a :: (drop a l ++ t) := by
  intro x hx
  by_cases h : x = a
  · rw [h]; exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_drop.mpr ⟨hx, h⟩))

theorem subset_cons_double_append_drop {a b : Formula} {l t : List Formula} :
    l ⊆ a :: b :: (drop b (drop a l) ++ t) := by
  intro x hx
  by_cases h1 : x = a
  · rw [h1]; exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ ?_
    by_cases h2 : x = b
    · rw [h2]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_drop.mpr ⟨mem_drop.mpr ⟨hx, h1⟩, h2⟩))

theorem subset_append_append_left {l₁ l₂ l₃ : List Formula} :
    l₁ ++ l₂ ⊆ l₁ ++ (l₂ ++ l₃) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_append_left _ h)

theorem subset_append_append_right {l₁ l₂ l₃ : List Formula} :
    l₃ ⊆ l₁ ++ (l₂ ++ l₃) := by
  intro x hx
  exact List.mem_append_right _ (List.mem_append_right _ hx)

theorem drop_subset_of_cons {a : Formula} {l l' : List Formula} (h : l ⊆ a :: l') :
    drop a l ⊆ l' := by
  intro x hx
  obtain ⟨hxl, hxa⟩ := mem_drop.mp hx
  exact mem_of_cons_of_ne (h hxl) hxa

abbrev coreCtx {c : Bool} : {Γ Δ : List Formula} → SDer c Γ Δ → List Formula × List Formula
  | _, _, .ax (p := p) _ _ => ([Formula.atom p], [Formula.atom p])
  | _, _, .botL _ => ([Formula.bot], [])
  | _, _, .sImpL (x := x) (y := y) _ _ s1 s2 =>
      ((Formula.imp x y) :: ((coreCtx s1).1 ++ drop y (coreCtx s2).1),
       drop x (coreCtx s1).2 ++ (coreCtx s2).2)
  | _, _, .sImpR (x := x) (y := y) _ _ s =>
      (drop x (coreCtx s).1, (Formula.imp x y) :: drop y (coreCtx s).2)
  | _, _, .sFour (b := b) _ _ s => ((coreCtx s).1, [Formula.box b])
  | _, _, .sT (b := b) _ _ s => ((Formula.box b) :: drop b (coreCtx s).1, (coreCtx s).2)
  | _, _, .sMon (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) _ _ _ s1 s2 s3 =>
      ((Formula.ob φ ψ) ::
        (drop φ (coreCtx s1).1 ++ (drop ψ (coreCtx s2).1 ++ drop χ (coreCtx s3).1)),
       [Formula.ob θ χ])
  | _, _, .sD1 (φ := φ) (ψ := ψ) _ _ s => ((Formula.ob φ ψ) :: drop φ (coreCtx s).1, [])
  | _, _, .sD2 (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) _ _ _ s1 s2 s3 =>
      ((Formula.ob φ ψ) :: (Formula.ob θ χ) ::
        (drop θ (drop φ (coreCtx s1).1) ++ (drop ψ (coreCtx s2).1 ++ drop χ (coreCtx s3).1)),
       [])
  | _, _, .sCut (a := a) _ s1 s2 =>
      ((coreCtx s1).1 ++ drop a (coreCtx s2).1, drop a (coreCtx s1).2 ++ (coreCtx s2).2)

theorem coreL_sub {c : Bool} : {Γ Δ : List Formula} → (t : SDer c Γ Δ) →
    ∀ x ∈ (coreCtx t).1, x ∈ Γ
  | _, _, .ax (p := p) hp _ => by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hp
  | _, _, .botL hb => by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hb
  | _, _, .sImpL (x := x) (y := y) hm hsub s1 s2 => by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact hm
      · rcases List.mem_append.mp h with h | h
        · exact hsub z (coreL_sub s1 z h)
        · obtain ⟨hzL, hzy⟩ := mem_drop.mp h
          rcases List.mem_cons.mp (coreL_sub s2 z hzL) with h2 | h2
          · rw [h2] at hzy; exact absurd rfl hzy
          · exact hsub z h2
  | _, _, .sImpR (x := x) (y := y) hm hsub s => by
      intro z hz
      obtain ⟨hzL, hzx⟩ := mem_drop.mp hz
      exact mem_of_cons_of_ne (coreL_sub s z hzL) hzx
  | _, _, .sFour (b := b) hm hsub s => by
      intro z hz
      exact (mem_boxes.mp (hsub z (coreL_sub s z hz))).1
  | _, _, .sT (b := b) hm hsub s => by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact hm
      · obtain ⟨hzL, hzb⟩ := mem_drop.mp h
        exact hsub z (mem_of_cons_of_ne (coreL_sub s z hzL) hzb)
  | _, _, .sMon (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) h1 h2 hsub s1 s2 s3 => by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact h1
      · rcases List.mem_append.mp h with hA | hBC
        · obtain ⟨hzL, hzφ⟩ := mem_drop.mp hA
          exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s1 z hzL) hzφ))).1
        · rcases List.mem_append.mp hBC with hB | hC
          · obtain ⟨hzL, hzψ⟩ := mem_drop.mp hB
            exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s2 z hzL) hzψ))).1
          · obtain ⟨hzL, hzχ⟩ := mem_drop.mp hC
            exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s3 z hzL) hzχ))).1
  | _, _, .sD1 (φ := φ) (ψ := ψ) h1 hsub s => by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact h1
      · obtain ⟨hzL, hzφ⟩ := mem_drop.mp h
        exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s z hzL) hzφ))).1
  | _, _, .sD2 (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) h1 h2 hsub s1 s2 s3 => by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact h1
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; exact h2
        · rcases List.mem_append.mp h with hA | hBC
          · obtain ⟨hzL, hzθ⟩ := mem_drop.mp hA
            obtain ⟨hzL, hzφ⟩ := mem_drop.mp hzL
            exact (mem_boxes.mp (hsub z
              (mem_of_cons_of_ne (mem_of_cons_of_ne (coreL_sub s1 z hzL) hzφ) hzθ))).1
          · rcases List.mem_append.mp hBC with hB | hC
            · obtain ⟨hzL, hzψ⟩ := mem_drop.mp hB
              exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s2 z hzL) hzψ))).1
            · obtain ⟨hzL, hzχ⟩ := mem_drop.mp hC
              exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s3 z hzL) hzχ))).1
  | _, _, .sCut (a := a) hc s1 s2 => by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · exact coreL_sub s1 z h
      · obtain ⟨hzL, hza⟩ := mem_drop.mp h
        exact mem_of_cons_of_ne (coreL_sub s2 z hzL) hza

theorem coreR_sub {c : Bool} : {Γ Δ : List Formula} → (t : SDer c Γ Δ) →
    ∀ x ∈ (coreCtx t).2, x ∈ Δ
  | _, _, .ax (p := p) _ hq => by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact hq
  | _, _, .botL _ => by
      intro x hx
      cases hx
  | _, _, .sImpL (x := x) (y := y) hm hsub s1 s2 => by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · obtain ⟨hzR, hzx⟩ := mem_drop.mp h
        exact mem_of_cons_of_ne (coreR_sub s1 z hzR) hzx
      · exact coreR_sub s2 z h
  | _, _, .sImpR (x := x) (y := y) hm hsub s => by
      intro z hz
      rcases List.mem_cons.mp hz with h | h
      · rw [h]; exact hm
      · obtain ⟨hzR, hzy⟩ := mem_drop.mp h
        exact hsub z (mem_of_cons_of_ne (coreR_sub s z hzR) hzy)
  | _, _, .sFour (b := b) hm hsub s => by
      intro z hz
      simp only [List.mem_singleton] at hz
      subst hz
      exact hm
  | _, _, .sT (b := b) hm hsub s => by
      intro z hz
      exact coreR_sub s z hz
  | _, _, .sMon (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) h1 h2 hsub s1 s2 s3 => by
      intro z hz
      simp only [List.mem_singleton] at hz
      subst hz
      exact h2
  | _, _, .sD1 (φ := φ) (ψ := ψ) h1 hsub s => by
      intro z hz
      cases hz
  | _, _, .sD2 (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) h1 h2 hsub s1 s2 s3 => by
      intro z hz
      cases hz
  | _, _, .sCut (a := a) hc s1 s2 => by
      intro z hz
      rcases List.mem_append.mp hz with h | h
      · obtain ⟨hzR, hza⟩ := mem_drop.mp h
        exact mem_of_cons_of_ne (coreR_sub s1 z hzR) hza
      · exact coreR_sub s2 z h

abbrev core {c : Bool} : {Γ Δ : List Formula} → (t : SDer c Γ Δ) →
    SDer c (coreCtx t).1 (coreCtx t).2
  | _, _, .ax (p := p) hp hq =>
      .ax (by exact List.mem_cons_self)
           (by exact List.mem_cons_self)
  | _, _, .botL hb =>
      .botL (by exact List.mem_cons_self)
  | _, _, .sImpL (x := x) (y := y) hm hsub s1 s2 =>
      .sImpL
        (Γ₁ := (coreCtx s1).1 ++ drop y (coreCtx s2).1)
        (by exact List.mem_cons_self)
        (fun z hz => List.mem_cons_of_mem _ hz)
        (SDer.mono (core s1)
          (fun z hz => List.mem_append_left _ hz)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        (SDer.mono (core s2)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (fun z hz => List.mem_append_right _ hz))
  | _, _, .sImpR (x := x) (y := y) hm hsub s =>
      .sImpR
        (Δ₁ := drop y (coreCtx s).2)
        (by exact List.mem_cons_self)
        (fun z hz => List.mem_cons_of_mem _ hz)
        (SDer.mono (core s)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h))
  | _, _, .sFour (b := b) hm hsub s =>
      .sFour
        (Γ₁ := (coreCtx s).1)
        (by exact List.mem_cons_self)
        (fun z hz => (mem_boxes).mpr ⟨hz, (mem_boxes.mp (hsub z (coreL_sub s z hz))).2⟩)
        (SDer.mono (core s) (fun z hz => hz) (fun z hz => coreR_sub s z hz))
  | _, _, .sT (b := b) hm hsub s =>
      .sT
        (Γ₁ := drop b (coreCtx s).1)
        (by exact List.mem_cons_self)
        (fun z hz => List.mem_cons_of_mem _ hz)
        (SDer.mono (core s)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ h)
          (fun z hz => hz))
  | _, _, .sMon (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) h1 h2 hsub s1 s2 s3 =>
      .sMon
        (Γ₁ := drop φ (coreCtx s1).1 ++ (drop ψ (coreCtx s2).1 ++ drop χ (coreCtx s3).1))
        (by exact List.mem_cons_self)
        (by exact List.mem_cons_self)
        (fun z hz => by
          rw [mem_boxes]
          refine ⟨List.mem_cons_of_mem _ hz, ?_⟩
          rcases List.mem_append.mp hz with hA | hBC
          · obtain ⟨hzL, hzφ⟩ := mem_drop.mp hA
            exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s1 z hzL) hzφ))).2
          · rcases List.mem_append.mp hBC with hB | hC
            · obtain ⟨hzL, hzψ⟩ := mem_drop.mp hB
              exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s2 z hzL) hzψ))).2
            · obtain ⟨hzL, hzχ⟩ := mem_drop.mp hC
              exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s3 z hzL) hzχ))).2)
        (SDer.mono (core s1) (fun z hz => subset_cons_append_drop hz)
          (fun z hz => coreR_sub s1 z hz))
        (SDer.mono (core s2)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _
                (subset_append_append_left (l₁ := drop φ (coreCtx s1).1)
                  (l₂ := drop ψ (coreCtx s2).1) (l₃ := drop χ (coreCtx s3).1)
                  (List.mem_append_right _ h)))
          (fun z hz => coreR_sub s2 z hz))
        (SDer.mono (core s3)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (subset_append_append_right h))
          (fun z hz => coreR_sub s3 z hz))
  | _, _, .sD1 (φ := φ) (ψ := ψ) h1 hsub s =>
      .sD1
        (Γ₁ := drop φ (coreCtx s).1)
        (by exact List.mem_cons_self)
        (fun z hz => by
          rw [mem_boxes]
          refine ⟨List.mem_cons_of_mem _ hz, ?_⟩
          obtain ⟨hzL, hzφ⟩ := mem_drop.mp hz
          exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s z hzL) hzφ))).2)
        (SDer.mono (core s) (fun z hz => subset_cons_drop hz)
          (fun z hz => coreR_sub s z hz))
  | _, _, .sD2 (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) h1 h2 hsub s1 s2 s3 =>
      .sD2
        (Γ₁ := drop θ (drop φ (coreCtx s1).1) ++ (drop ψ (coreCtx s2).1 ++ drop χ (coreCtx s3).1))
        (by exact List.mem_cons_self)
        (by exact List.mem_cons_of_mem _ List.mem_cons_self)
        (fun z hz => by
          rw [mem_boxes]
          refine ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz), ?_⟩
          rcases List.mem_append.mp hz with hA | hBC
          · obtain ⟨hzL, hzθ⟩ := mem_drop.mp hA
            obtain ⟨hzL, hzφ⟩ := mem_drop.mp hzL
            exact (mem_boxes.mp (hsub z
              (mem_of_cons_of_ne (mem_of_cons_of_ne (coreL_sub s1 z hzL) hzφ) hzθ))).2
          · rcases List.mem_append.mp hBC with hB | hC
            · obtain ⟨hzL, hzψ⟩ := mem_drop.mp hB
              exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s2 z hzL) hzψ))).2
            · obtain ⟨hzL, hzχ⟩ := mem_drop.mp hC
              exact (mem_boxes.mp (hsub z (mem_of_cons_of_ne (coreL_sub s3 z hzL) hzχ))).2)
        (SDer.mono (core s1)
          (fun z hz => subset_cons_double_append_drop (a := φ) (b := θ)
            (l := (coreCtx s1).1) (t := drop ψ (coreCtx s2).1 ++ drop χ (coreCtx s3).1) hz)
          (fun z hz => coreR_sub s1 z hz))
        (SDer.mono (core s2)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _
                (subset_append_append_left (l₁ := drop θ (drop φ (coreCtx s1).1))
                  (l₂ := drop ψ (coreCtx s2).1) (l₃ := drop χ (coreCtx s3).1)
                  (List.mem_append_right _ h)))
          (fun z hz => coreR_sub s2 z hz))
        (SDer.mono (core s3)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (subset_append_append_right h))
          (fun z hz => coreR_sub s3 z hz))
  | _, _, .sCut (a := a) hc s1 s2 =>
      .sCut hc
        (SDer.mono (core s1)
          (fun z hz => List.mem_append_left _ hz)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)))
        (SDer.mono (core s2)
          (fun z hz => by
            rcases List.mem_cons.mp (subset_cons_drop hz) with h | h
            · rw [h]; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (fun z hz => List.mem_append_right _ hz))

abbrev coreAt {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) : SDer c Γ Δ :=
  SDer.mono (core t) (coreL_sub t) (coreR_sub t)

/-- Weakening the support back to the original conclusion neither creates nor
destroys saturation: `SatCl` constrains only the explicit tails, which `mono`
leaves untouched. -/
theorem satCl_coreAt_iff {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) :
    SatCl (coreAt t) ↔ SatCl (core t) :=
  satCl_mono_iff (core t) (coreL_sub t) (coreR_sub t)

/-! ## 3. Measures and tail laws of the support form -/

theorem ssize_core {c : Bool} : {Γ Δ : List Formula} → (t : SDer c Γ Δ) →
    ssize (core t) = ssize t
  | _, _, .ax _ _ => rfl
  | _, _, .botL _ => rfl
  | _, _, .sImpL _ _ s1 s2 => by
      simp only [core, ssize_sImpL, ssize_mono, ssize_core s1, ssize_core s2]
  | _, _, .sImpR _ _ s => by
      simp only [core, ssize_sImpR, ssize_mono, ssize_core s]
  | _, _, .sFour _ _ s => by
      simp only [core, ssize_sFour, ssize_mono, ssize_core s]
  | _, _, .sT _ _ s => by
      simp only [core, ssize_sT, ssize_mono, ssize_core s]
  | _, _, .sMon _ _ _ s1 s2 s3 => by
      simp only [core, ssize_sMon, ssize_mono, ssize_core s1, ssize_core s2, ssize_core s3]
  | _, _, .sD1 _ _ s => by
      simp only [core, ssize_sD1, ssize_mono, ssize_core s]
  | _, _, .sD2 _ _ _ s1 s2 s3 => by
      simp only [core, ssize_sD2, ssize_mono, ssize_core s1, ssize_core s2, ssize_core s3]
  | _, _, .sCut _ s1 s2 => by
      simp only [core, ssize_sCut, ssize_mono, ssize_core s1, ssize_core s2]

theorem scrk_core : {Γ Δ : List Formula} → (t : SDer true Γ Δ) → scrk (core t) = scrk t
  | _, _, .ax _ _ => rfl
  | _, _, .botL _ => rfl
  | _, _, .sImpL _ _ s1 s2 => by
      simp only [core, scrk_sImpL, scrk_mono, scrk_core s1, scrk_core s2]
  | _, _, .sImpR _ _ s => by
      simp only [core, scrk_sImpR, scrk_mono, scrk_core s]
  | _, _, .sFour _ _ s => by
      simp only [core, scrk_sFour, scrk_mono, scrk_core s]
  | _, _, .sT _ _ s => by
      simp only [core, scrk_sT, scrk_mono, scrk_core s]
  | _, _, .sMon _ _ _ s1 s2 s3 => by
      simp only [core, scrk_sMon, scrk_mono, scrk_core s1, scrk_core s2, scrk_core s3]
  | _, _, .sD1 _ _ s => by
      simp only [core, scrk_sD1, scrk_mono, scrk_core s]
  | _, _, .sD2 _ _ _ s1 s2 s3 => by
      simp only [core, scrk_sD2, scrk_mono, scrk_core s1, scrk_core s2, scrk_core s3]
  | _, _, .sCut _ s1 s2 => by
      simp only [core, scrk_sCut, scrk_mono, scrk_core s1, scrk_core s2]

theorem ssize_coreAt {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) :
    ssize (coreAt t) = ssize t := by
  simp only [coreAt, ssize_mono, ssize_core]

theorem scrk_coreAt {Γ Δ : List Formula} (t : SDer true Γ Δ) :
    scrk (coreAt t) = scrk t := by
  simp only [coreAt, scrk_mono, scrk_core]

theorem noCopy_core_sImpL_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ)
    (s1 : SDer c Γ₁ (x :: Δ)) (s2 : SDer c (y :: Γ₁) Δ) (a : Formula) :
    (NoCopy a (core (SDer.sImpL hm hsub s1 s2)) ↔
      a ∉ (coreCtx s1).1 ++ drop y (coreCtx s2).1 ∧ NoCopy a (core s1) ∧ NoCopy a (core s2)) := by
  simp only [core]
  rw [noCopy_sImpL_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (noCopy_mono_iff (core s1) _ _).mp h2, (noCopy_mono_iff (core s2) _ _).mp h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (noCopy_mono_iff (core s1) _ _).mpr h2, (noCopy_mono_iff (core s2) _ _).mpr h3⟩

theorem noCopy_core_sImpR_iff {c : Bool} {Γ Δ Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (s : SDer c (x :: Γ) (y :: Δ₁)) (a : Formula) :
    (NoCopy a (core (SDer.sImpR hm hsub s)) ↔ a ∉ drop y (coreCtx s).2 ∧ NoCopy a (core s)) := by
  simp only [core]
  rw [noCopy_sImpR_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (noCopy_mono_iff (core s) _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (noCopy_mono_iff (core s) _ _).mpr h2⟩

theorem noCopy_core_sCut_iff {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    (c : Formula) :
    (NoCopy c (core (SDer.sCut hc u v)) ↔ NoCopy c (core u) ∧ NoCopy c (core v)) := by
  simp only [core]
  rw [noCopy_sCut_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(noCopy_mono_iff (core u) _ _).mp h1, (noCopy_mono_iff (core v) _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(noCopy_mono_iff (core u) _ _).mpr h1, (noCopy_mono_iff (core v) _ _).mpr h2⟩

theorem noCopy_core_sT_iff {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ) (s : SDer c (b :: Γ₁) Δ) (a : Formula) :
    (NoCopy a (core (SDer.sT hm hsub s)) ↔ a ∉ drop b (coreCtx s).1 ∧ NoCopy a (core s)) := by
  simp only [core, coreCtx]
  rw [noCopy_sT_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (noCopy_mono_iff (core s) _ _).mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (noCopy_mono_iff (core s) _ _).mpr h2⟩

/-- A `T` node whose explicit tail is non-empty and contains `a` fails `NoCopy a`,
already at the core operator's support-minimal form. -/
theorem not_noCopy_core_sT_of_mem {c : Bool} {Γ Δ Γ₁ : List Formula} {b a : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ)
    (s : SDer c (b :: Γ₁) Δ) (hne : a ≠ b) (hmem : a ∈ (coreCtx s).1) :
    ¬ NoCopy a (core (SDer.sT hm hsub s)) := by
  intro h
  exact ((noCopy_core_sT_iff hm hsub s a).mp h).1 (mem_drop.mpr ⟨hmem, hne⟩)


/-! ### Why the closure must rebuild, not enlarge, tails -/

/-- A tail containing `a` fails `NoCopy a` outright: `NoCopy` is *antitone* in
the explicit tail.  Hence an additive closure that *adds* formulas to a tail
can only destroy the invariant; the additive content must be in the derivation
(the rebuilt premises of `core`), not in the tail. -/
theorem noCopy_sImpL_not_of_mem {c : Bool} {Γ Δ Γ₁ : List Formula} {x y a : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ)
    (s1 : SDer c Γ₁ (x :: Δ)) (s2 : SDer c (y :: Γ₁) Δ) (ha : a ∈ Γ₁) :
    ¬ NoCopy a (SDer.sImpL hm hsub s1 s2) :=
  fun h => ((noCopy_sImpL_iff (a := a)).mp h).1 ha

theorem noCopy_sImpR_not_of_mem {c : Bool} {Γ Δ Δ₁ : List Formula} {x y a : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (s : SDer c (x :: Γ) (y :: Δ₁)) (ha : a ∈ Δ₁) :
    ¬ NoCopy a (SDer.sImpR hm hsub s) :=
  fun h => ((noCopy_sImpR_iff (a := a)).mp h).1 ha

theorem noCopy_sFour_not_of_mem {c : Bool} {Γ Δ Γ₁ : List Formula} {b a : Formula}
    (hm : Formula.box b ∈ Δ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
    (s : SDer c Γ₁ [b]) (ha : a ∈ Γ₁) :
    ¬ NoCopy a (SDer.sFour hm hsub s) :=
  fun h => ((noCopy_sFour_iff (a := a)).mp h).1 ha

theorem noCopy_sT_not_of_mem {c : Bool} {Γ Δ Γ₁ : List Formula} {b a : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ)
    (s : SDer c (b :: Γ₁) Δ) (ha : a ∈ Γ₁) :
    ¬ NoCopy a (SDer.sT hm hsub s) :=
  fun h => ((noCopy_sT_iff (a := a)).mp h).1 ha

theorem noCopy_sMon_not_of_mem {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ a : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
    (s1 : SDer c (φ :: Γ₁) [θ]) (s2 : SDer c (ψ :: Γ₁) [χ])
    (s3 : SDer c (χ :: Γ₁) [ψ]) (ha : a ∈ Γ₁) :
    ¬ NoCopy a (SDer.sMon h1 h2 hsub s1 s2 s3) :=
  fun h => ((noCopy_sMon_iff (a := a)).mp h).1 ha

theorem noCopy_sD1_not_of_mem {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ a : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
    (s : SDer c (φ :: Γ₁) []) (ha : a ∈ Γ₁) :
    ¬ NoCopy a (SDer.sD1 (Δ := Δ) h1 hsub s) :=
  fun h => ((noCopy_sD1_iff (a := a)).mp h).1 ha

theorem noCopy_sD2_not_of_mem {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ a : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ)
    (s1 : SDer c (φ :: θ :: Γ₁) []) (s2 : SDer c (ψ :: Γ₁) [χ])
    (s3 : SDer c (χ :: Γ₁) [ψ]) (ha : a ∈ Γ₁) :
    ¬ NoCopy a (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) :=
  fun h => ((noCopy_sD2_iff (a := a)).mp h).1 ha

/-! ## 4. The exact gap, kernel-checked -/

/-! ### The slack witness: support minimization does not reach `SatCl` -/

abbrev obP : Formula := Formula.ob Formula.bot (Formula.atom 0)

abbrev boxQ : Formula := Formula.box (Formula.atom 1)

abbrev slackBotL : SDer true [Formula.bot] [] :=
  .botL List.mem_cons_self

abbrev slackInner : SDer true [Formula.atom 1, obP] [] :=
  .sD1 (Δ := []) (Γ₁ := []) (φ := Formula.bot) (ψ := Formula.atom 0)
    (by decide) (by decide) slackBotL

abbrev slackRight : SDer true [Formula.box obP, boxQ, obP] [] :=
  .sT (Γ := [Formula.box obP, boxQ, obP]) (Δ := []) (Γ₁ := [obP]) (b := Formula.atom 1)
    (by decide) (by decide) slackInner

abbrev slackLeft : SDer true [boxQ, obP] [Formula.box obP] :=
  .sD1 (Δ := [Formula.box obP]) (Γ₁ := []) (φ := Formula.bot) (ψ := Formula.atom 0)
    (by decide) (by decide) slackBotL

abbrev slackWitness : SDer true [boxQ, obP] [] :=
  .sCut rfl slackLeft slackRight

/-- The support of the `⊥`-only premise is exactly the `⊥` it consumes. -/
theorem coreCtx_slackInner : (coreCtx slackInner).1 = [obP] := rfl

/-- The support of the `T` node still contains the `T`-interior `atom 1`; the
`ob ⊥ p` demanded by its `⊥`-rule premise is *not* supplied by the `T` rule and
therefore enters the support. -/
theorem coreCtx_slackRight : (coreCtx slackRight).1 = [boxQ, obP] := rfl

/-- The cut's support: the left premise's `ob ⊥ p` survives the cut's `drop`,
which only removes the cut formula `□(ob ⊥ p)`. -/
theorem coreCtx_slackWitness : (coreCtx slackWitness).1 = [obP, boxQ, obP] := rfl

/-- **The support-level statement of the gap.**  The core's tail at the `T` node
is `drop (atom 1) [obP]`, which still contains `ob ⊥ p` — a proper subformula of
the cut formula.  This is the exact point where support minimization stops
short of `NoCopy`. -/
theorem core_tail_slack : obP ∈ drop (Formula.atom 1) (coreCtx slackInner).1 := by
  simp

theorem mem_sub_box_self (a : Formula) : a ∈ sub (Formula.box a) :=
  List.mem_cons_of_mem _ (self_mem_sub a)

theorem not_noCopy_core_slackRight : ¬ NoCopy obP (core slackRight) :=
  not_noCopy_core_sT_of_mem (Γ := [Formula.box obP, boxQ, obP]) (Δ := []) (Γ₁ := [obP])
    (b := Formula.atom 1) (a := obP) (by decide) (by decide) slackInner
    (by decide) (by simp)

theorem not_satCl_core_slackWitness : ¬ SatCl (core slackWitness) := by
  intro h
  simp only [slackWitness, core] at h
  rw [satCl_cut] at h
  have hb : obP ∈ sub (Formula.box obP) := mem_sub_box_self obP
  exact not_noCopy_core_slackRight ((noCopy_mono_iff (core slackRight) _ _).mp (h.1 obP hb).2)


/-! ### The relocated witness: relocation, not trimming, closes this sequent -/

abbrev slackLeftReloc : SDer true [boxQ, obP] [Formula.box obP] :=
  .sD1 (Δ := [Formula.box obP]) (Γ₁ := []) (φ := Formula.bot) (ψ := Formula.atom 0)
    (by decide) (by decide) slackBotL

abbrev slackRightReloc : SDer true [Formula.box obP, boxQ, obP] [] :=
  .sD1 (Δ := []) (Γ₁ := []) (φ := Formula.bot) (ψ := Formula.atom 0)
    (by decide) (by decide) slackBotL

abbrev slackRelocated : SDer true [boxQ, obP] [] :=
  .sCut rfl slackLeftReloc slackRightReloc

theorem satCl_slackRelocated : SatCl slackRelocated := by
  simp only [slackRelocated, slackLeftReloc, slackRightReloc, slackBotL, satCl_cut, SatCl,
    NoCopy, List.mem_nil_iff]
  refine ⟨fun b hb => ⟨⟨by trivial, by trivial⟩, by trivial, by trivial⟩, by trivial, by trivial⟩

/-! ### The operator's guarantee and the sharp gap -/

def CoreSat : Prop := ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), SatCl (coreAt t)

theorem inputSatCl_of_coreSat (H : CoreSat) : InputSatCl := by
  intro Γ Δ t
  exact ⟨coreAt t, H t⟩

theorem coreSat_false : ¬ CoreSat := by
  intro H
  exact not_satCl_core_slackWitness ((satCl_coreAt_iff slackWitness).mp (H slackWitness))


/-- **The exact gap, in one statement.**  The support closure is refuted as a
`SatCl` closure: a derivable sequent whose support-minimal form is not `SatCl`,
while the same sequent does have a `SatCl` derivation obtained by relocating the
`D₁` node above the `T` node.  The obstruction is the operator's tail choice,
not the existence of the closure. -/
theorem core_gap_summary :
    (∃ t : SDer true [boxQ, obP] [], ¬ SatCl (coreAt t)) ∧
      (∃ s : SDer true [boxQ, obP] [], SatCl s) :=
  ⟨⟨slackWitness, fun h => not_satCl_core_slackWitness ((satCl_coreAt_iff slackWitness).mp h)⟩,
    ⟨slackRelocated, satCl_slackRelocated⟩⟩

/-! ## 5. The carried input statement and the composition with `GbMDLNestedCut` -/

def InputSatClS (S : List Formula) : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), ∃ s : SDer true Γ Δ, SatClS S s

def InputSatClUniform : Prop := ∀ S : List Formula, InputSatClS S

theorem inputSatClS_nil_iff : InputSatClS [] ↔ InputSatCl := by
  constructor
  · intro H Γ Δ t
    obtain ⟨s, hs, _⟩ := H t
    exact ⟨s, hs⟩
  · intro H Γ Δ t
    obtain ⟨s, hs⟩ := H t
    exact ⟨s, hs, fun a ha => by simp at ha⟩

theorem inputSatCl_of_inputSatClS {S : List Formula} (H : InputSatClS S) : InputSatCl := by
  intro Γ Δ t
  obtain ⟨s, hs, _⟩ := H t
  exact ⟨s, hs⟩

theorem inputSatCl_of_uniform (H : InputSatClUniform) : InputSatCl :=
  inputSatCl_of_inputSatClS (H [])

theorem inputSatClDer_of_inputSatClS {S : List Formula} (H : InputSatClS S) : InputSatClDer :=
  inputSatCl_iff_inputSatClDer.mp (inputSatCl_of_inputSatClS H)

/-- Carrying a larger component list is stronger: the component is monotone. -/
theorem satClS_of_subset {S T : List Formula} (h : ∀ a ∈ S, a ∈ T) {c : Bool}
    {Γ Δ : List Formula} {t : SDer c Γ Δ} (ht : SatClS T t) : SatClS S t :=
  ⟨ht.1, fun a ha => ht.2 a (h a ha)⟩

theorem inputSatClS_of_subset {S T : List Formula} (h : ∀ a ∈ S, a ∈ T)
    (H : InputSatClS T) : InputSatClS S := by
  intro Γ Δ t
  obtain ⟨s, hs⟩ := H t
  exact ⟨s, satClS_of_subset h hs⟩

theorem inputTransfer_of_satClSStep_and_inputSatClS
    (HS : ∀ k, SatClSStep k) {S : List Formula} (HI : InputSatClS S) : InputTransfer :=
  inputTransfer_of_satClSStep_and_inputSatCl HS (inputSatCl_of_inputSatClS HI)

/-- The composed endform, `GDeriv`-shaped. -/
theorem gderiv_of_satClSStep_and_inputSatClS
    (HS : ∀ k, SatClSStep k) {S : List Formula} (HI : InputSatClS S)
    {Γ Δ : List Formula} (t : Der true Γ Δ) : GDeriv Γ Δ :=
  inputTransfer_of_satClSStep_and_inputSatClS HS HI t


/-! ## 6. The cut-free and rank-zero fragments -/

/-- The closure is saturated on the cut-free fragment: there is no cut node to
constrain the tails it chooses. -/
theorem satCl_coreAt_of_cutfree {Γ Δ : List Formula} (t : SDer false Γ Δ) :
    SatCl (coreAt t) := by
  have h : SatCl (core t) := by
    induction t with
    | ax hp hq => simp only [core, SatCl]
    | botL hb => simp only [core, SatCl]
    | sImpL hm hsub s1 s2 ih1 ih2 => simp [core, SatCl, satCl_mono_iff, ih1, ih2]
    | sImpR hm hsub s ih => simp only [core, SatCl, satCl_mono_iff, ih]
    | sFour hm hsub s ih => simp only [core, SatCl, satCl_mono_iff, ih]
    | sT hm hsub s ih => simp only [core, SatCl, satCl_mono_iff, ih]
    | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
        simp [core, SatCl, satCl_mono_iff, ih1, ih2, ih3]
    | sD1 h1 hsub s ih => simp only [core, SatCl, satCl_mono_iff, ih]
    | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
        simp [core, SatCl, satCl_mono_iff, ih1, ih2, ih3]
    | sCut hc _ _ => nomatch hc
  exact (satCl_coreAt_iff t).mpr h

theorem noCopy_liftTrue {a : Formula} :
    ∀ {Γ Δ : List Formula} (t : SDer false Γ Δ),
      (NoCopy a (SDer.liftTrue t) ↔ NoCopy a t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => simp only [SDer.liftTrue, NoCopy]
  | botL hb => simp only [SDer.liftTrue, NoCopy]
  | sImpL hm hsub s1 s2 ih1 ih2 => simp only [SDer.liftTrue, NoCopy, ih1, ih2]
  | sImpR hm hsub s ih => simp only [SDer.liftTrue, NoCopy, ih]
  | sFour hm hsub s ih => simp only [SDer.liftTrue, NoCopy, ih]
  | sT hm hsub s ih => simp only [SDer.liftTrue, NoCopy, ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, NoCopy, ih1, ih2, ih3]
  | sD1 h1 hsub s ih => simp only [SDer.liftTrue, NoCopy, ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, NoCopy, ih1, ih2, ih3]
  | sCut hc _ _ => nomatch hc

theorem noCopyAll_liftTrue {S : List Formula} :
    ∀ {Γ Δ : List Formula} (t : SDer false Γ Δ),
      (NoCopyAll S (SDer.liftTrue t) ↔ NoCopyAll S t) := by
  intro Γ Δ t
  constructor
  · intro h a ha
    exact (noCopy_liftTrue t).mp (h a ha)
  · intro h a ha
    exact (noCopy_liftTrue t).mpr (h a ha)

theorem satClS_liftTrue {S : List Formula} {Γ Δ : List Formula} (t : SDer false Γ Δ)
    (h : NoCopyAll S t) : SatClS S (SDer.liftTrue t) :=
  ⟨sder_liftTrue_satCl t, (noCopyAll_liftTrue t).mpr h⟩

theorem inputSatCl_of_cutfree {Γ Δ : List Formula} (h : GDeriv Γ Δ) :
    ∃ s : SDer true Γ Δ, SatCl s := by
  obtain ⟨t⟩ := der_to_sder h
  exact ⟨SDer.liftTrue t, sder_liftTrue_satCl t⟩

theorem inputSatCl_of_lowCuts {Γ Δ : List Formula} {h : Der true Γ Δ} (hl : LowCuts h) :
    ∃ s : SDer true Γ Δ, SatCl s :=
  inputSatCl_of_cutfree (gderiv_of_lowCuts hl)

/-- The `Der`-shaped `SatCl` input closure restricted to derivations all of
whose cut formulas have rank zero.  This is the largest `Der`-level class on
which the closure is constructed here without a semantic ingredient. -/
def InputSatClDerLow : Prop :=
  ∀ {Γ Δ : List Formula} {h : Der true Γ Δ}, LowCuts h → ∃ s : SDer true Γ Δ, SatCl s

theorem inputSatClDerLow_holds : InputSatClDerLow :=
  fun {Γ Δ} {h} hl => inputSatCl_of_lowCuts hl



/-! ## 7. The discharge calculus: closed conclusions -/

/-- The sequents on which the relocation operator can *complete* a cut: those
with a canonical derivation whose every explicit tail is empty.  These are the
initial sequents, the explosive ones, and the obligation shapes whose
`⊥`-condition makes their rule premise trivially derivable. -/
inductive Discharge (c : Bool) : List Formula → List Formula → Type where
  | ax {Γ Δ : List Formula} {p : Nat} :
      Formula.atom p ∈ Γ → Formula.atom p ∈ Δ → Discharge c Γ Δ
  | botL {Γ Δ : List Formula} : Formula.bot ∈ Γ → Discharge c Γ Δ
  | d1bot {Γ Δ : List Formula} {ψ : Formula} :
      Formula.ob Formula.bot ψ ∈ Γ → Discharge c Γ Δ
  | tbot {Γ Δ : List Formula} {ψ : Formula} :
      Formula.box Formula.bot ∈ Γ → Discharge c Γ Δ
  | monbot {Γ Δ : List Formula} {p : Nat} :
      Formula.ob Formula.bot (Formula.atom p) ∈ Γ →
        Formula.ob (Formula.atom p) (Formula.atom p) ∈ Δ → Discharge c Γ Δ
  | d2bot {Γ Δ : List Formula} {p : Nat} :
      Formula.ob Formula.bot (Formula.atom p) ∈ Γ →
        Formula.ob (Formula.atom p) (Formula.atom p) ∈ Γ → Discharge c Γ Δ

/-- The canonical tail-free derivation of a closed sequent. -/
def Discharge.der {c : Bool} : {Γ Δ : List Formula} → Discharge c Γ Δ → SDer c Γ Δ
  | _, _, .ax hp hq => .ax hp hq
  | _, _, .botL hb => .botL hb
  | _, _, .d1bot h =>
      .sD1 (Δ := _) (Γ₁ := []) h (fun z hz => by simp at hz)
        (.botL (Γ := [Formula.bot]) (Δ := []) (by simp))
  | _, _, .tbot h =>
      .sT (Γ₁ := []) h (fun z hz => by simp at hz)
        (.botL (Γ := [Formula.bot]) (Δ := _) (by simp))
  | _, _, .monbot (p := p) h1 h2 =>
      .sMon (Γ₁ := []) h1 h2 (fun z hz => by simp at hz)
        (.botL (Γ := [Formula.bot]) (Δ := [Formula.atom p]) (by simp))
        (.ax (p := p) (Γ := [Formula.atom p]) (Δ := [Formula.atom p]) (by simp) (by simp))
        (.ax (p := p) (Γ := [Formula.atom p]) (Δ := [Formula.atom p]) (by simp) (by simp))
  | _, _, .d2bot (p := p) h1 h2 =>
      .sD2 (Δ := _) (Γ₁ := []) h1 h2 (fun z hz => by simp at hz)
        (.botL (Γ := [Formula.bot, Formula.atom p]) (Δ := []) (by simp))
        (.ax (p := p) (Γ := [Formula.atom p]) (Δ := [Formula.atom p]) (by simp) (by simp))
        (.ax (p := p) (Γ := [Formula.atom p]) (Δ := [Formula.atom p]) (by simp) (by simp))

/-- Every explicit tail of the derivation is empty. -/
def EmptyTails {c : Bool} : {Γ Δ : List Formula} → SDer c Γ Δ → Prop
  | _, _, .ax _ _ => True
  | _, _, .botL _ => True
  | _, _, .sImpL (Γ₁ := Γ₁) _ _ s1 s2 => Γ₁ = [] ∧ EmptyTails s1 ∧ EmptyTails s2
  | _, _, .sImpR (Δ₁ := Δ₁) _ _ s => Δ₁ = [] ∧ EmptyTails s
  | _, _, .sFour (Γ₁ := Γ₁) _ _ s => Γ₁ = [] ∧ EmptyTails s
  | _, _, .sT (Γ₁ := Γ₁) _ _ s => Γ₁ = [] ∧ EmptyTails s
  | _, _, .sMon (Γ₁ := Γ₁) _ _ _ s1 s2 s3 =>
      Γ₁ = [] ∧ EmptyTails s1 ∧ EmptyTails s2 ∧ EmptyTails s3
  | _, _, .sD1 (Γ₁ := Γ₁) _ _ s => Γ₁ = [] ∧ EmptyTails s
  | _, _, .sD2 (Γ₁ := Γ₁) _ _ _ s1 s2 s3 =>
      Γ₁ = [] ∧ EmptyTails s1 ∧ EmptyTails s2 ∧ EmptyTails s3
  | _, _, .sCut _ s1 s2 => EmptyTails s1 ∧ EmptyTails s2

theorem emptyTails_discharge {c : Bool} {Γ Δ : List Formula} (d : Discharge c Γ Δ) :
    EmptyTails d.der := by
  cases d <;> simp [Discharge.der, EmptyTails]

theorem emptyTails_noCopyAll {S : List Formula} {c : Bool} :
    ∀ {Γ Δ : List Formula} (t : SDer c Γ Δ), EmptyTails t → NoCopyAll S t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro _ a _; simp only [NoCopy]
  | botL hb => intro _ a _; simp only [NoCopy]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      rintro ⟨hΓ₁, h1, h2⟩ a ha
      rw [noCopy_sImpL_iff]
      exact ⟨by rw [hΓ₁]; simp, ih1 h1 a ha, ih2 h2 a ha⟩
  | sImpR hm hsub s ih =>
      rintro ⟨hΔ₁, h1⟩ a ha
      rw [noCopy_sImpR_iff]
      exact ⟨by rw [hΔ₁]; simp, ih h1 a ha⟩
  | sFour hm hsub s ih =>
      rintro ⟨hΓ₁, h1⟩ a ha
      rw [noCopy_sFour_iff]
      exact ⟨by rw [hΓ₁]; simp, ih h1 a ha⟩
  | sT hm hsub s ih =>
      rintro ⟨hΓ₁, h1⟩ a ha
      rw [noCopy_sT_iff]
      exact ⟨by rw [hΓ₁]; simp, ih h1 a ha⟩
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rintro ⟨hΓ₁, h1', h2', h3⟩ a ha
      rw [noCopy_sMon_iff]
      exact ⟨by rw [hΓ₁]; simp, ih1 h1' a ha, ih2 h2' a ha, ih3 h3 a ha⟩
  | sD1 h1 hsub s ih =>
      rintro ⟨hΓ₁, h1'⟩ a ha
      rw [noCopy_sD1_iff]
      exact ⟨by rw [hΓ₁]; simp, ih h1' a ha⟩
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rintro ⟨hΓ₁, h1', h2', h3⟩ a ha
      rw [noCopy_sD2_iff]
      exact ⟨by rw [hΓ₁]; simp, ih1 h1' a ha, ih2 h2' a ha, ih3 h3 a ha⟩
  | sCut hc s1 s2 ih1 ih2 =>
      cases hc
      rintro ⟨h1, h2⟩ a ha
      exact (noCopy_sCut_iff rfl s1 s2).mpr ⟨ih1 h1 a ha, ih2 h2 a ha⟩

theorem satCl_discharge {c : Bool} {Γ Δ : List Formula} (d : Discharge c Γ Δ) :
    SatCl d.der := by
  cases d <;> simp [Discharge.der, SatCl]

/-- Every discharge derivation is saturated for *every* component list: all its
explicit tails are empty. -/
theorem satClS_discharge {S : List Formula} {c : Bool} {Γ Δ : List Formula}
    (d : Discharge c Γ Δ) : SatClS S d.der :=
  ⟨satCl_discharge d, emptyTails_noCopyAll d.der (emptyTails_discharge d)⟩

/-- Number of cut nodes of a variant derivation. -/
def cutCount {c : Bool} : {Γ Δ : List Formula} → SDer c Γ Δ → Nat
  | _, _, .ax _ _ => 0
  | _, _, .botL _ => 0
  | _, _, .sImpL _ _ s1 s2 => cutCount s1 + cutCount s2
  | _, _, .sImpR _ _ s => cutCount s
  | _, _, .sFour _ _ s => cutCount s
  | _, _, .sT _ _ s => cutCount s
  | _, _, .sMon _ _ _ s1 s2 s3 => cutCount s1 + cutCount s2 + cutCount s3
  | _, _, .sD1 _ _ s => cutCount s
  | _, _, .sD2 _ _ _ s1 s2 s3 => cutCount s1 + cutCount s2 + cutCount s3
  | _, _, .sCut _ s1 s2 => cutCount s1 + cutCount s2 + 1

@[simp] theorem cutCount_ax {c : Bool} {Γ Δ : List Formula} {p : Nat}
    {h1 : Formula.atom p ∈ Γ} {h2 : Formula.atom p ∈ Δ} :
    cutCount (SDer.ax h1 h2 : SDer c Γ Δ) = 0 := rfl

@[simp] theorem cutCount_botL {c : Bool} {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} :
    cutCount (SDer.botL hb : SDer c Γ Δ) = 0 := rfl

@[simp] theorem cutCount_sImpL {c : Bool} {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ} :
    cutCount (SDer.sImpL hm hsub s1 s2 : SDer c Γ Δ) = cutCount s1 + cutCount s2 := rfl

@[simp] theorem cutCount_sImpR {c : Bool} {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)} :
    cutCount (SDer.sImpR hm hsub s : SDer c Γ Δ) = cutCount s := rfl

@[simp] theorem cutCount_sFour {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c Γ₁ [b]} :
    cutCount (SDer.sFour hm hsub s : SDer c Γ Δ) = cutCount s := rfl

@[simp] theorem cutCount_sT {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ} :
    cutCount (SDer.sT hm hsub s : SDer c Γ Δ) = cutCount s := rfl

@[simp] theorem cutCount_sMon {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    cutCount (SDer.sMon h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) =
      cutCount s1 + cutCount s2 + cutCount s3 := rfl

@[simp] theorem cutCount_sD1 {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []} :
    cutCount (SDer.sD1 (Δ := Δ) h1 hsub s : SDer c Γ Δ) = cutCount s := rfl

@[simp] theorem cutCount_sD2 {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]} :
    cutCount (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3 : SDer c Γ Δ) =
      cutCount s1 + cutCount s2 + cutCount s3 := rfl

@[simp] theorem cutCount_sCut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : SDer true Γ (a :: Δ)} {s2 : SDer true (a :: Γ) Δ} :
    cutCount (SDer.sCut hc s1 s2) = cutCount s1 + cutCount s2 + 1 := rfl

theorem cutCount_pos_of_cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : SDer true Γ (a :: Δ)} {s2 : SDer true (a :: Γ) Δ} :
    0 < cutCount (SDer.sCut hc s1 s2) := by
  rw [cutCount_sCut]; omega

theorem ssize_discharge_le {c : Bool} {Γ Δ : List Formula} (d : Discharge c Γ Δ) :
    ssize d.der ≤ 4 := by
  cases d <;> simp [Discharge.der, ssize]

theorem cutCount_discharge {c : Bool} {Γ Δ : List Formula} (d : Discharge c Γ Δ) :
    cutCount d.der = 0 := by
  cases d <;> simp [Discharge.der]

/-- The termination measure of relocation: cut count first, then size.  It is a
single natural number so that the strictly decreasing step lemmas compose. -/
def weight {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) : Nat :=
  5 * cutCount t + ssize t

theorem weight_lt_of_le_lt {c : Bool} {Γ Δ Γ' Δ' : List Formula}
    {s : SDer c Γ Δ} {t : SDer c Γ' Δ'}
    (hcut : cutCount s ≤ cutCount t) (hsize : ssize s ≤ ssize t)
    (h : cutCount s < cutCount t ∨ ssize s < ssize t) :
    weight s < weight t := by
  unfold weight
  rcases h with h' | h' <;> omega


/-! ## 8. The relocation step: promoting a context-abstract rule -/

/-- A relocation step: a same-conclusion derivation that strictly decreases the
termination measure and cannot worsen the carried invariant.  `RelocStep.cutDischarge`
replaces a cut with a closed conclusion; `RelocStep.promote*` moves a
context-abstract rule (`D₁`, `D₂`, `Mon`, `Four`) from a premise position to the
root of its parent, which is exactly the `D₁`-above-`T` relocation of the slack
witness, generalized. -/
structure RelocStep {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) where
  /-- The relocated derivation. -/
  der : SDer c Γ Δ
  /-- Relocation strictly decreases the measure `weight`. -/
  weight_lt : weight der < weight t
  /-- It never introduces a saturation obligation. -/
  satCl : SatCl t → SatCl der
  /-- It never introduces a new component obligation. -/
  noCopyAll : ∀ S : List Formula, NoCopyAll S t → NoCopyAll S der

/-- **Cut discharge.**  A cut whose conclusion is closed is replaced by the
canonical tail-free derivation of that conclusion.  This is the general form of
the `D₁`-above-`T` discharge performed by `slackRelocated`. -/
def RelocStep.cutDischarge {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (d : Discharge true Γ Δ)
    (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    RelocStep (SDer.sCut hc u v) where
  der := d.der
  weight_lt := by
    have h1 : cutCount d.der = 0 := cutCount_discharge d
    have h2 : ssize d.der ≤ 4 := ssize_discharge_le d
    have h3 : 1 ≤ cutCount (SDer.sCut hc u v) := by
      rw [cutCount_sCut]; omega
    have h4 : 3 ≤ ssize (SDer.sCut hc u v) := by
      rw [ssize_sCut]
      have h5 : 0 < ssize u := ssize_pos u
      have h6 : 0 < ssize v := ssize_pos v
      omega
    unfold weight
    rw [h1]
    omega
  satCl := fun _ => satCl_discharge d
  noCopyAll := fun S _ => emptyTails_noCopyAll d.der (emptyTails_discharge d)

/-- A single-premise rule node, packaged with the structural facts that make it
a conservative shell around its premise. -/
structure ParentWrap {c : Bool} {Γ Δ Γ_p Δ_p : List Formula}
    (F : SDer c Γ_p Δ_p → SDer c Γ Δ) : Prop where
  ssize_succ : ∀ s, ssize (F s) = ssize s + 1
  cutCount_eq : ∀ s, cutCount (F s) = cutCount s
  satCl : ∀ s, SatCl (F s) → SatCl s
  noCopyAll : ∀ (S : List Formula) (s : SDer c Γ_p Δ_p), NoCopyAll S (F s) → NoCopyAll S s

/-- **The general promotion step.**  If a premise `s` has a same-conclusion
relocant `r` that is no larger and no more cut-heavy, then the parent `F s` can
be replaced by `r`: the measure decreases (the parent shell is dropped) and the
invariant is transported through the shell. -/
def RelocStep.promote {c : Bool} {Γ Δ Γ_p Δ_p : List Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    {s : SDer c Γ_p Δ_p} {r : SDer c Γ Δ}
    (hcut : cutCount r ≤ cutCount s) (hsize : ssize r ≤ ssize s)
    (hsat : SatCl s → SatCl r)
    (hnc : ∀ S : List Formula, NoCopyAll S s → NoCopyAll S r) :
    RelocStep (F s) where
  der := r
  weight_lt := by
    refine weight_lt_of_le_lt ?_ ?_ ?_
    · rw [W.cutCount_eq]; exact hcut
    · rw [W.ssize_succ]; omega
    · right; rw [W.ssize_succ]; omega
  satCl := fun h => hsat (W.satCl s h)
  noCopyAll := fun S h => hnc S (W.noCopyAll S s h)

/-- The `→R` shell. -/
theorem parentWrap_sImpR {c : Bool} {Γ Δ Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ) :
    ParentWrap (fun s : SDer c (x :: Γ) (y :: Δ₁) => SDer.sImpR hm hsub s) where
  ssize_succ := fun s => by rw [ssize_sImpR]
  cutCount_eq := fun s => by rw [cutCount_sImpR]
  satCl := fun s h => by simpa only [SatCl] using h
  noCopyAll := fun S s h a ha => ((noCopy_sImpR_iff (a := a)).mp (h a ha)).2

/-- The `4` shell. -/
theorem parentWrap_sFour {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Δ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) :
    ParentWrap (fun s : SDer c Γ₁ [b] => SDer.sFour hm hsub s) where
  ssize_succ := fun s => by rw [ssize_sFour]
  cutCount_eq := fun s => by rw [cutCount_sFour]
  satCl := fun s h => by simpa only [SatCl] using h
  noCopyAll := fun S s h a ha => ((noCopy_sFour_iff (a := a)).mp (h a ha)).2

/-- The `T` shell. -/
theorem parentWrap_sT {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ) :
    ParentWrap (fun s : SDer c (b :: Γ₁) Δ => SDer.sT hm hsub s) where
  ssize_succ := fun s => by rw [ssize_sT]
  cutCount_eq := fun s => by rw [cutCount_sT]
  satCl := fun s h => by simpa only [SatCl] using h
  noCopyAll := fun S s h a ha => ((noCopy_sT_iff (a := a)).mp (h a ha)).2

/-- The `D₁` shell. -/
theorem parentWrap_sD1 {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) :
    ParentWrap (fun s : SDer c (φ :: Γ₁) [] => SDer.sD1 (Δ := Δ) h1 hsub s) where
  ssize_succ := fun s => by rw [ssize_sD1]
  cutCount_eq := fun s => by rw [cutCount_sD1]
  satCl := fun s h => by simpa only [SatCl] using h
  noCopyAll := fun S s h a ha => ((noCopy_sD1_iff (a := a)).mp (h a ha)).2

/-- **The `D₁` promotion.**  A `D₁` node is moved from a premise position to the
root of its parent: this is the general form of `slackLeftReloc` /
`slackRightReloc`, where the parent is the `T` node.  Only the `D₁` principal and
its boxed tail have to live at the new conclusion; its premise is unchanged. -/
def RelocStep.promote_d1 {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {φ ψ : Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    (h1p : Formula.ob φ ψ ∈ Γ_p) (hsubp : ∀ z ∈ Γ₁, z ∈ boxes Γ_p)
    (s : SDer c (φ :: Γ₁) [])
    (h1 : Formula.ob φ ψ ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) :
    RelocStep (F (SDer.sD1 (Δ := Δ_p) h1p hsubp s)) :=
  RelocStep.promote W (s := SDer.sD1 (Δ := Δ_p) h1p hsubp s)
    (r := SDer.sD1 (Δ := Δ) h1 hsub s)
    (by simp [cutCount_sD1])
    (by simp [ssize_sD1])
    (fun h => by simpa only [SatCl] using h)
    (fun S h a ha => (noCopy_sD1_iff (a := a)).mpr ((noCopy_sD1_iff (a := a)).mp (h a ha)))

/-- **The `4` promotion.** -/
def RelocStep.promote_four {c : Bool} {Γ Δ Γ_p Δ_p Θ : List Formula} {b : Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    (hmp : Formula.box b ∈ Δ_p) (hsubp : ∀ z ∈ Θ, z ∈ boxes Γ_p)
    (s : SDer c Θ [b])
    (hm : Formula.box b ∈ Δ) (hsub : ∀ z ∈ Θ, z ∈ boxes Γ) :
    RelocStep (F (SDer.sFour (Γ₁ := Θ) hmp hsubp s)) :=
  RelocStep.promote W (s := SDer.sFour (Γ₁ := Θ) hmp hsubp s)
    (r := SDer.sFour (Γ₁ := Θ) hm hsub s)
    (by simp [cutCount_sFour])
    (by simp [ssize_sFour])
    (fun h => by simpa only [SatCl] using h)
    (fun S h a ha => (noCopy_sFour_iff (a := a)).mpr ((noCopy_sFour_iff (a := a)).mp (h a ha)))

/-- **The `D₂` promotion.** -/
def RelocStep.promote_d2 {c : Bool} {Γ Δ Γ_p Δ_p Θ : List Formula}
    {φ ψ θ χ : Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    (h1p : Formula.ob φ ψ ∈ Γ_p) (h2p : Formula.ob θ χ ∈ Γ_p)
    (hsubp : ∀ z ∈ Θ, z ∈ boxes Γ_p)
    (s1 : SDer c (φ :: θ :: Θ) []) (s2 : SDer c (ψ :: Θ) [χ])
    (s3 : SDer c (χ :: Θ) [ψ])
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
    (hsub : ∀ z ∈ Θ, z ∈ boxes Γ) :
    RelocStep (F (SDer.sD2 (Δ := Δ_p) h1p h2p hsubp s1 s2 s3)) :=
  RelocStep.promote W (s := SDer.sD2 (Δ := Δ_p) h1p h2p hsubp s1 s2 s3)
    (r := SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3)
    (by simp [cutCount_sD2])
    (by simp [ssize_sD2])
    (fun h => by simpa only [SatCl] using h)
    (fun S h a ha =>
      (noCopy_sD2_iff (a := a)).mpr ((noCopy_sD2_iff (a := a)).mp (h a ha)))

/-- **The `Mon` promotion.** -/
def RelocStep.promote_mon {c : Bool} {Γ Δ Γ_p Δ_p Θ : List Formula}
    {φ ψ θ χ : Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    (h1p : Formula.ob φ ψ ∈ Γ_p) (h2p : Formula.ob θ χ ∈ Δ_p)
    (hsubp : ∀ z ∈ Θ, z ∈ boxes Γ_p)
    (s1 : SDer c (φ :: Θ) [θ]) (s2 : SDer c (ψ :: Θ) [χ])
    (s3 : SDer c (χ :: Θ) [ψ])
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
    (hsub : ∀ z ∈ Θ, z ∈ boxes Γ) :
    RelocStep (F (SDer.sMon h1p h2p hsubp s1 s2 s3)) :=
  RelocStep.promote W (s := SDer.sMon h1p h2p hsubp s1 s2 s3)
    (r := SDer.sMon h1 h2 hsub s1 s2 s3)
    (by simp [cutCount_sMon])
    (by simp [ssize_sMon])
    (fun h => by simpa only [SatCl] using h)
    (fun S h a ha =>
      (noCopy_sMon_iff (a := a)).mpr ((noCopy_sMon_iff (a := a)).mp (h a ha)))


/-- Every sequence of relocation steps terminates: no infinite chain of
`RelocStep`s exists, because each step strictly decreases `weight`. -/
theorem relocStep_terminates {c : Bool} {Γ Δ : List Formula} (f : Nat → SDer c Γ Δ)
    (h : ∀ n, ∃ r : RelocStep (f n), r.der = f (n + 1)) : False := by
  have hdec : ∀ n, weight (f (n + 1)) < weight (f n) := by
    intro n
    obtain ⟨r, hr⟩ := h n
    rw [← hr]
    exact r.weight_lt
  have hbound : ∀ n, weight (f n) + n ≤ weight (f 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have := hdec n
        omega
  have := hbound (weight (f 0) + 1)
  omega

/-- The slack witness's cut conclusion is in the discharge class: its left
context contains `ob ⊥ p`, so the whole cut node is replaced by the canonical
`D₁`-over-`⊥L` derivation.  This is the §4 witness seen from §7. -/
theorem discharge_slackWitness_conclusion : Nonempty (Discharge true [boxQ, obP] []) :=
  ⟨Discharge.d1bot (ψ := Formula.atom 0) (by decide)⟩

/-! ## 9. The relocation class and the composed endgame -/

/-- `BadCutFree h`: every cut of the cumulative derivation `h` has a *closed*
conclusion (`Discharge`), so the relocation operator replaces it by the canonical
tail-free derivation.  This is the exact class on which the input closure is
constructed syntactically here. -/
inductive BadCutFree : {Γ Δ : List Formula} → Der true Γ Δ → Prop where
  | ax {Γ Δ : List Formula} {p : Nat} (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ) :
      BadCutFree (.ax hp hq)
  | botL {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) : BadCutFree (.botL hb)
  | impL {Γ Δ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Γ)
      {s1 : Der true Γ (x :: Δ)} {s2 : Der true (y :: Γ) Δ}
      (f1 : BadCutFree s1) (f2 : BadCutFree s2) : BadCutFree (.impL hm s1 s2)
  | impR {Γ Δ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Δ)
      {s : Der true (x :: Γ) (y :: Δ)} (f : BadCutFree s) : BadCutFree (.impR hm s)
  | four {Γ Δ : List Formula} {b : Formula} (hm : Formula.box b ∈ Δ)
      {s : Der true (boxes Γ) [b]} (f : BadCutFree s) : BadCutFree (.four hm s)
  | t {Γ Δ : List Formula} {b : Formula} (hm : Formula.box b ∈ Γ)
      {s : Der true (b :: Γ) Δ} (f : BadCutFree s) : BadCutFree (.t hm s)
  | mon {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
      {s1 : Der true (φ :: boxes Γ) [θ]} {s2 : Der true (ψ :: boxes Γ) [χ]}
      {s3 : Der true (χ :: boxes Γ) [ψ]}
      (f1 : BadCutFree s1) (f2 : BadCutFree s2) (f3 : BadCutFree s3) :
      BadCutFree (.mon h1 h2 s1 s2 s3)
  | d1 {Γ Δ : List Formula} {φ ψ : Formula} (h1 : Formula.ob φ ψ ∈ Γ)
      {s : Der true (φ :: boxes Γ) []} (f : BadCutFree s) : BadCutFree (.d1 h1 s)
  | d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
      {s1 : Der true (φ :: θ :: boxes Γ) []} {s2 : Der true (ψ :: boxes Γ) [χ]}
      {s3 : Der true (χ :: boxes Γ) [ψ]}
      (f1 : BadCutFree s1) (f2 : BadCutFree s2) (f3 : BadCutFree s3) :
      BadCutFree (.d2 h1 h2 s1 s2 s3)
  | cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
      (d : Discharge true Γ Δ) {s1 : Der true Γ (a :: Δ)} {s2 : Der true (a :: Γ) Δ} :
      BadCutFree (.cut hc s1 s2)

/-- A derivation with no cut nodes (in the `cutCount` sense) is saturated: its
`SatCl` recursion never meets a cut. -/
theorem satCl_of_cutfree {c : Bool} : {Γ Δ : List Formula} → (t : SDer c Γ Δ) →
    cutCount t = 0 → SatCl t
  | _, _, .ax _ _, _ => by simp only [SatCl]
  | _, _, .botL _, _ => by simp only [SatCl]
  | _, _, .sImpL _ _ s1 s2, h => by
      rw [cutCount_sImpL] at h
      simp only [SatCl]
      exact ⟨satCl_of_cutfree s1 (by omega), satCl_of_cutfree s2 (by omega)⟩
  | _, _, .sImpR _ _ s, h => by
      rw [cutCount_sImpR] at h
      simp only [SatCl]
      exact satCl_of_cutfree s h
  | _, _, .sFour _ _ s, h => by
      rw [cutCount_sFour] at h
      simp only [SatCl]
      exact satCl_of_cutfree s h
  | _, _, .sT _ _ s, h => by
      rw [cutCount_sT] at h
      simp only [SatCl]
      exact satCl_of_cutfree s h
  | _, _, .sMon _ _ _ s1 s2 s3, h => by
      rw [cutCount_sMon] at h
      simp only [SatCl]
      exact ⟨satCl_of_cutfree s1 (by omega), satCl_of_cutfree s2 (by omega),
        satCl_of_cutfree s3 (by omega)⟩
  | _, _, .sD1 _ _ s, h => by
      rw [cutCount_sD1] at h
      simp only [SatCl]
      exact satCl_of_cutfree s h
  | _, _, .sD2 _ _ _ s1 s2 s3, h => by
      rw [cutCount_sD2] at h
      simp only [SatCl]
      exact ⟨satCl_of_cutfree s1 (by omega), satCl_of_cutfree s2 (by omega),
        satCl_of_cutfree s3 (by omega)⟩
  | _, _, .sCut hc s1 s2, h => by
      cases hc
      rw [cutCount_sCut] at h
      exfalso; omega

/-- **Cut elimination for closed-cut derivations, syntactically.**  Every
cumulative derivation whose cuts all have closed conclusions has a cut-free
variant derivation; the closed cuts are replaced by `Discharge.der` and the
remaining rules are re-fired with their identity tails. -/
theorem sder_cutfree_of_badCutFree {Γ Δ : List Formula} {h : Der true Γ Δ}
    (hb : BadCutFree h) : ∃ s : SDer true Γ Δ, cutCount s = 0 := by
  induction hb with
  | ax hp hq => exact ⟨.ax hp hq, by simp only [cutCount_ax]⟩
  | botL hb => exact ⟨.botL hb, by simp only [cutCount_botL]⟩
  | impL hm f1 f2 ih1 ih2 =>
      obtain ⟨s1, hs1⟩ := ih1
      obtain ⟨s2, hs2⟩ := ih2
      exact ⟨.sImpL hm (fun z hz => hz) s1 s2, by
        simp only [cutCount_sImpL, hs1, hs2]⟩
  | impR hm f ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨.sImpR hm (fun z hz => hz) s, by simp only [cutCount_sImpR, hs]⟩
  | four hm f ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨.sFour hm (fun z hz => hz) s, by simp only [cutCount_sFour, hs]⟩
  | t hm f ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨.sT hm (fun z hz => hz) s, by simp only [cutCount_sT, hs]⟩
  | mon h1 h2 f1 f2 f3 ih1 ih2 ih3 =>
      obtain ⟨s1, hs1⟩ := ih1
      obtain ⟨s2, hs2⟩ := ih2
      obtain ⟨s3, hs3⟩ := ih3
      exact ⟨.sMon h1 h2 (fun z hz => hz) s1 s2 s3, by
        simp only [cutCount_sMon, hs1, hs2, hs3]⟩
  | d1 h1 f ih =>
      obtain ⟨s, hs⟩ := ih
      exact ⟨.sD1 h1 (fun z hz => hz) s, by simp only [cutCount_sD1, hs]⟩
  | d2 h1 h2 f1 f2 f3 ih1 ih2 ih3 =>
      obtain ⟨s1, hs1⟩ := ih1
      obtain ⟨s2, hs2⟩ := ih2
      obtain ⟨s3, hs3⟩ := ih3
      exact ⟨.sD2 h1 h2 (fun z hz => hz) s1 s2 s3, by
        simp only [cutCount_sD2, hs1, hs2, hs3]⟩
  | cut hc d => exact ⟨d.der, cutCount_discharge d⟩

/-- **The relocation closure.**  Every `BadCutFree` derivation has a
same-conclusion saturated variant derivation. -/
theorem sder_satCl_of_badCutFree {Γ Δ : List Formula} {h : Der true Γ Δ}
    (hb : BadCutFree h) : ∃ s : SDer true Γ Δ, SatCl s := by
  obtain ⟨s, hs⟩ := sder_cutfree_of_badCutFree hb
  exact ⟨s, satCl_of_cutfree s hs⟩

/-- Lower a cut-free `true`-derivation to the cut-free calculus. -/
def sderToFalse : {Γ Δ : List Formula} → (t : SDer true Γ Δ) → cutCount t = 0 → SDer false Γ Δ
  | _, _, .ax hp hq, _ => .ax hp hq
  | _, _, .botL hb, _ => .botL hb
  | _, _, .sImpL hm hsub s1 s2, h =>
      .sImpL hm hsub
        (sderToFalse s1 (by have h' := h; rw [cutCount_sImpL] at h'; omega))
        (sderToFalse s2 (by have h' := h; rw [cutCount_sImpL] at h'; omega))
  | _, _, .sImpR hm hsub s, h =>
      .sImpR hm hsub (sderToFalse s (by have h' := h; rw [cutCount_sImpR] at h'; omega))
  | _, _, .sFour hm hsub s, h =>
      .sFour hm hsub (sderToFalse s (by have h' := h; rw [cutCount_sFour] at h'; omega))
  | _, _, .sT hm hsub s, h =>
      .sT hm hsub (sderToFalse s (by have h' := h; rw [cutCount_sT] at h'; omega))
  | _, _, .sMon h1 h2 hsub s1 s2 s3, h =>
      .sMon h1 h2 hsub
        (sderToFalse s1 (by have h' := h; rw [cutCount_sMon] at h'; omega))
        (sderToFalse s2 (by have h' := h; rw [cutCount_sMon] at h'; omega))
        (sderToFalse s3 (by have h' := h; rw [cutCount_sMon] at h'; omega))
  | _, _, .sD1 h1 hsub s, h =>
      .sD1 h1 hsub (sderToFalse s (by have h' := h; rw [cutCount_sD1] at h'; omega))
  | _, _, .sD2 h1 h2 hsub s1 s2 s3, h =>
      .sD2 h1 h2 hsub
        (sderToFalse s1 (by have h' := h; rw [cutCount_sD2] at h'; omega))
        (sderToFalse s2 (by have h' := h; rw [cutCount_sD2] at h'; omega))
        (sderToFalse s3 (by have h' := h; rw [cutCount_sD2] at h'; omega))
  | _, _, .sCut hc s1 s2, h => by
      cases hc
      rw [cutCount_sCut] at h
      exact absurd h (by omega)

/-- **Unconditional syntactic cut elimination on the relocation class.**  Every
cumulative derivation all of whose cut conclusions are closed has a cut-free
`GbMDL` derivation: closed cuts are discharged, and the resulting cut-free
variant derivation is lowered by `sderToFalse`.  No `SatClSStep`, no
`InputSatCl` and no semantic ingredient is used. -/
theorem gderiv_of_badCutFree {Γ Δ : List Formula} {h : Der true Γ Δ}
    (hb : BadCutFree h) : GDeriv Γ Δ := by
  obtain ⟨s, hs⟩ := sder_cutfree_of_badCutFree hb
  exact (sderToFalse s hs).toDer

/-- The `Der`-shaped input closure restricted to the relocation class. -/
def InputSatClDerClosedCuts : Prop :=
  ∀ {Γ Δ : List Formula} (h : Der true Γ Δ), BadCutFree h → ∃ s : SDer true Γ Δ, SatCl s

theorem inputSatClDerClosedCuts_holds : InputSatClDerClosedCuts :=
  fun h hb => sder_satCl_of_badCutFree hb

/-- **The composed endgame on the relocation class.**  The peer module's
component-carrying step `SatClSStep` for all ranks plus the relocation closure on
`BadCutFree` gives cut elimination for every cumulative derivation in the class,
with no remaining input-side hypothesis. -/
theorem gderiv_of_satClSStep_and_badCutFree
    (HS : ∀ k, SatClSStep k) {Γ Δ : List Formula} {h : Der true Γ Δ}
    (hb : BadCutFree h) : GDeriv Γ Δ := by
  obtain ⟨s, hs⟩ := sder_satCl_of_badCutFree hb
  have hcl : SaturatedCutElimCl :=
    saturatedCutElimCl_iff_satClStep.mp (satClStep_of_satClSStep HS)
  obtain ⟨u⟩ := hcl s hs
  exact u.toDer

/-- A cumulative derivation whose unique cut has a closed conclusion: the
`D₁`-above-`T` witness of §4, now at the `Der` level. -/
abbrev derClosedCutLeft : Der true [boxQ, obP] [Formula.box obP] :=
  .d1 (Δ := [Formula.box obP]) (φ := Formula.bot) (ψ := Formula.atom 0) (by decide)
    (.botL (Γ := [Formula.bot, boxQ]) (Δ := []) (by decide))

abbrev derClosedCutRight : Der true [Formula.box obP, boxQ, obP] [] :=
  .d1 (Δ := []) (φ := Formula.bot) (ψ := Formula.atom 0) (by decide)
    (.botL (Γ := [Formula.bot, Formula.box obP, boxQ]) (Δ := []) (by decide))

abbrev derClosedCut : Der true [boxQ, obP] [] :=
  .cut (a := Formula.box obP) rfl derClosedCutLeft derClosedCutRight

/-- The witness lies in the relocation class (its cut conclusion contains
`ob ⊥ p`, so the cut is discharged and the premises need not be inspected). -/
theorem derClosedCut_badCutFree : BadCutFree derClosedCut :=
  BadCutFree.cut (a := Formula.box obP) (s1 := derClosedCutLeft) (s2 := derClosedCutRight)
    rfl (Discharge.d1bot (ψ := Formula.atom 0) (by decide))

/-- A cumulative derivation of a *non-closed* sequent with a cut: `⊢ p → p` cut
against itself.  Its cut conclusion has no `Discharge` (no atom, no `⊥`, no
obligation), so it is outside the relocation class. -/
abbrev derOpenCut : Der true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  .cut (a := Formula.atom 0) rfl
    (.impR (Δ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)])
      (a := Formula.atom 0) (b := Formula.atom 0) (by decide)
      (.ax (p := 0) (Γ := [Formula.atom 0]) (Δ := [Formula.atom 0, Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)])
        (by decide) (by decide)))
    (.impR (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
      (a := Formula.atom 0) (b := Formula.atom 0) (by decide)
      (.ax (p := 0) (Γ := [Formula.atom 0, Formula.atom 0]) (Δ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)])
        (by decide) (by decide)))

theorem not_discharge_open :
    ¬ Nonempty (Discharge true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)]) := by
  rintro ⟨d⟩
  cases d <;> simp at *

/-- **The exact remaining shape.**  The relocation class is proper: there is a
derivable cumulative sequent with a cut whose conclusion is not closed, while the
sequent itself has a `SatCl` derivation.  The operator's missing step is the
promotion of a rule whose premise is *not* context-abstract (an `→R`/`→L`/`T`
premise, whose own context must be weakened down to the parent's), which is the
precise boundary recorded here. -/
theorem relocation_gap :
    (¬ Nonempty (Discharge true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)])) ∧
      (∃ s : SDer true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)], SatCl s) :=
  ⟨not_discharge_open,
    ⟨.sImpR (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
      (x := Formula.atom 0) (y := Formula.atom 0) (by decide) (fun z hz => by simp at hz)
      (.ax (p := 0) (Γ := [Formula.atom 0]) (Δ := [Formula.atom 0]) (by decide) (by decide)),
      by simp only [SatCl]⟩⟩

/-- The unconditional composed endform of §5, restated next to the class-level
one: with the carried input closure (for all derivations) the peer step gives
`InputTransfer`; the relocation class above is the fragment on which the input
closure is supplied syntactically. -/
theorem inputTransfer_of_satClSStep_and_inputSatClS_endform
    (HS : ∀ k, SatClSStep k) {S : List Formula} (HI : InputSatClS S) : InputTransfer :=
  inputTransfer_of_satClSStep_and_inputSatClS HS HI

end Scripture.Vedic.GbMDLInputSat
