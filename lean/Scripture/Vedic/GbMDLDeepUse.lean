import Scripture.Vedic.GbMDLNonRoot

/-!
# Layer 3 — GbMDL: the essential deep-use cut — the deletion matrix, its obstructions, and the descent

`GbMDLCbB` §13/§16 and `GbMDLNonRoot` eliminate a cut whenever the cut formula is
*passive* in one of the premises, and leave the essential case in two: the
**principal cut** (the formula is the principal of a premise's last rule) and the
**deep-use cut** (the formula is used strictly *inside* a premise).  This module
attacks the deep-use case in the same-conclusion discipline of
`GbMDLNonRoot.erasePassive_aux`: the cut is **deleted in place** — every premise
reused, no conclusion context merged — wherever the last rule of the premise that
hosts the cut formula does not copy the cut formula's position into a premise
conclusion.  Where it does copy it, the copy is either erased (when the premise is
passive) or else the commutant is built explicitly and shown to lose the component.

## §1. Root use versus deep use

* `UsesRoot a t` — the root-level half of `Uses`: the principals of `t`'s last rule
  in either context, and the leaf witnesses.
* `UsesBelow a t` — the premise-level half: `a` is used in a premise.
* `uses_iff_root_or_below` — the exact split
  `Uses a t ↔ UsesRoot a t ∨ UsesBelow a t`.
* `DeepUse a t` (`deepUse_iff`) — used, but not at the root: the deep-use hypothesis.
* `uses_mono_iff`, `uses_congr_iff` — `Uses` is a congruence; this is what lets the
  erasure lemmas of `GbMDLCbB` be applied to a *swapped pre-form* of a premise
  (the copied occurrence is not at the head).

## §2–§3. The case matrix

Read on the last rule of the premise that holds the cut formula in the cut
formula's position.  On the left the position is the conclusion's right context
`a :: Δ`; a rule copies it into a premise exactly when the premise's conclusion is
built from the rule's right context: `→L` (both premises), `T` (verbatim) and
`Cut` (both premises) copy it; `→R` copies it only into its explicit right tail
`Δ₁`, which is a `NoCopy`-controlled tail; `4`, `Mon`, `D₁`, `D₂` put their premises
at `[·]` / `[]`; the leaves have no tail.  On the right the position is the left
context `a :: Γ`; `→R` and `Cut` copy it verbatim, while `→L`, `T`, `4`, `Mon`,
`D₁`, `D₂` relate the premise tail to `a :: Γ` by a `NoCopy`-controlled tail.

`RectLeft a L` / `RectRight a R` are exactly that classification: `True` at the
rows that never copy the position, and the passivity `¬ Uses` of the copying
premise(s) at the rows that do — the condition under which the copied occurrence
is erased (`GbMDLCbB.erase_left` / `erase_right`) and the rule re-fired at the
cut's own conclusion.  The standing hypothesis `SatCl (SDer.sCut L R)` supplies
`NoCopy a` at both premises, which is what makes the `→R`-left row and the boxed
rows unconditional.

One theorem per row: `deep_left_ax`, `deep_left_botL`,
`deep_left_sImpL_of_passive`, `deep_left_sImpR`, `deep_left_sFour`,
`deep_left_sT_of_passive`, `deep_left_sMon`, `deep_left_sD1`, `deep_left_sD2`,
`deep_left_sCut_of_passive`, and dually `deep_right_ax`, `deep_right_botL`,
`deep_right_sImpL`, `deep_right_sImpR_of_passive`, `deep_right_sFour`,
`deep_right_sT`, `deep_right_sMon`, `deep_right_sD1`, `deep_right_sD2`,
`deep_right_sCut_of_passive`.  The dispatchers `deep_cut_left_elim` /
`deep_cut_right_elim` assemble them: a root cut whose left (right) premise
satisfies `RectLeft` (`RectRight`) is deleted into a derivation of the *same*
conclusion carrying `SatCl` and the whole component `S`.

`rectLeft_or_usesBelow` / `rectRight_or_usesBelow` are the first-rule dichotomy
that the classification produces: at every derivation either the matrix deletes
the cut at this node, or the formula is used strictly below it.

## §4. The copying rows: the canonical commutant loses the component

For the copying rows with a live use in a premise the cut is *not* deletable in
place: the re-fired rule must carry the other premise's conclusion context in its
explicit tail.  `deep_left_sImpL_commutation_obstructed`,
`deep_left_sT_commutation_obstructed` and
`deep_right_sImpR_commutation_obstructed` build the actual merge-based commutant
and prove that **no inner reduct of that re-firing** carries a component meeting
the conjured context (`T ++ Γ`, resp. `Δ ++ Δ₁`).  They are the kernel form of
"the commuting reduction of this row is obstructed", not a failure to find one.

Rule `4` is *not* obstructed here, and this is worth stating: `4`'s premise
conclusion is `[b]`, so the deletion re-fires `4` at the cut's conclusion without
ever inverting it.  The refutations of the naive route
(`GbMDLCut.four_not_invertible`, `GbMDLMulticut.four_context_not_invertible`) are
about *inversion*, which this route never needs.  What the obstructed rows would
need instead is a same-conclusion **context trim** on the merged reduct; the
uniform trim is refuted (`GbMDLInput.left_tail_trim_false`,
`GbMDLInput.right_tail_trim_false`).

## §5. The descent

* `HasDeepCut` — the search predicate of the descent.
* `eraseDeep_aux` — the size induction: it deletes the first deletable cut,
  re-fires every ancestor with its explicit tails verbatim, carries `S ++ sub a`
  into a cut's premises (the `GbMDLNonRoot.erasePassive_aux` discipline), and keeps
  `SatClS S` with `scrk` weakly decreasing.
* `erase_first_deep`, `erase_first_deep_at_cut` — the same result at the interface
  `SatCl` + `NoCopyAll S`, and at a root cut.
* `deep_cut_left_elim_of_deep`, `deep_cut_right_elim_of_deep` — the deep-use
  reading: used but not at the root, plus the matrix, gives the deletion.

## §6. The passive descent is a fragment

`rectLeft_of_notUses` / `rectRight_of_notUses` (passivity implies the matrix) and
`not_usesRoot_of_notUses` give `hasDeepCut_of_hasPassiveCut`: every passive cut is
a deletable deep cut.  Hence `erase_first_passive_of_deep` re-derives
`GbMDLNonRoot.erase_first_passive` from `erase_first_deep` — the deep-use descent
*contains* the passive descent.

## What remains, exactly

1. **The copying rows with a live use are not deletions.**  At left `→L` / `T` /
   `Cut` with `Uses` in a premise and at right `→R` / `Cut` with `Uses` in a
   premise, the deletion would have to erase the copied occurrence, which is
   exactly passivity (§6 is the exact boundary); with a live use the only reduct
   this module builds is the merge-based commutant, and that reduct merges
   conclusions and loses the component (§4).  Whether some *other*
   same-conclusion reduct exists is not decided here.  Their residual is the
   merged-conclusion rank step
   (`GbMDLNestedCut.SatClSStep`, `GbMDLCbB.ImpRSplice`), not this module.  In
   particular the nested `Cut` rows are component-transparent (a `sCut` node has
   no explicit tail) but retain a cut, whose inner closure is supplied only by the
   trace discipline (`GbMDLNonRoot.smon_mon_clash_trace` and the five siblings).
2. **No measure is claimed.**  `eraseDeep_aux` deletes one deletable cut and
   weakly decreases `scrk`; like `GbMDLNonRoot.erasePassive_aux` it supplies no
   strictly decreasing measure.  The verbatim rows look unproblematic (their
   reduct is the parent re-fired with its premises), but the erasure-based rows
   inherit only `scrk` from `GbMDLCbB.erase_left` / `erase_right`, an interface
   that carries no `cutCount` bound, so no uniform bound is extracted here.  The
   natural candidate measure is `GbMDLInputSat.cutCount`.
3. **The principal cut is untouched**, as in `GbMDLCbB` §13–§16; its component
   discipline is the six `GbMDLNonRoot.*_trace` lemmas and
   `GbMDLCbB`'s five clashes, and it composes with this module only at the merged
   conclusion.

## Build order

1. §1's split and congruence make the *position* of a use explicit.
2. §2–§3 delete the cut at the non-copying rows and at the erasable copying rows,
   at the same conclusion; §6 shows the passive descent of `GbMDLNonRoot` lies
   inside the result.
3. §4 pins the obstruction of the remaining rows, kernel-checked on the actual
   commutants.
4. §5 iterates the deletion one step (no measure), producing a same-conclusion
   reduct with `SatCl` and the component.
5. To close the step: prove `GbMDLCbB.ImpRSplice` (equivalently, a same-conclusion
   trim on the merged reduct of a copying row), then feed §2–§3's deletions plus
   that trim into `GbMDLNestedCut.SatClSStep`.

Axiom profile (kernel-checked with `#print axioms`): every declaration uses a
subset of `[propext, Quot.sound, Classical.choice]`; only `rectLeft_or_usesBelow`
and `rectRight_or_usesBelow` (which `by_cases` on `Uses`) use `Classical.choice`,
everything else at most `[propext, Quot.sound]`.  No
`sorry`/`admit`/`axiom`/`native_decide`.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLDeepUse

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLNonRoot

/-! ## 1. Root use, deep use, and their split -/

/-- The essential occurrences of `a` at the **root** of a derivation: the
principals of the last rule instance (in either conclusion context) and the
witnesses of the leaf rules.  This is the root-level half of `Uses`. -/
def UsesRoot (a : Formula) : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax (p := p) _ _ => a = Formula.atom p
  | _, _, .botL _ => a = Formula.bot
  | _, _, .sImpL (x := x) (y := y) _ _ _ _ => a = Formula.imp x y
  | _, _, .sImpR (x := x) (y := y) _ _ _ => a = Formula.imp x y
  | _, _, .sFour (b := b) _ _ _ => a = Formula.box b
  | _, _, .sT (b := b) _ _ _ => a = Formula.box b
  | _, _, .sMon (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) _ _ _ _ _ _ =>
      a = Formula.ob φ ψ ∨ a = Formula.ob θ χ
  | _, _, .sD1 (φ := φ) (ψ := ψ) _ _ _ => a = Formula.ob φ ψ
  | _, _, .sD2 (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) _ _ _ _ _ _ =>
      a = Formula.ob φ ψ ∨ a = Formula.ob θ χ
  | _, _, .sCut _ _ _ => False

/-- The essential occurrences of `a` **strictly below** the root: `a` is used in
one of the premises.  This is the premise-level half of `Uses`. -/
def UsesBelow (a : Formula) : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax _ _ => False
  | _, _, .botL _ => False
  | _, _, .sImpL _ _ s1 s2 => Uses a s1 ∨ Uses a s2
  | _, _, .sImpR _ _ s => Uses a s
  | _, _, .sFour _ _ s => Uses a s
  | _, _, .sT _ _ s => Uses a s
  | _, _, .sMon _ _ _ s1 s2 s3 => Uses a s1 ∨ Uses a s2 ∨ Uses a s3
  | _, _, .sD1 _ _ s => Uses a s
  | _, _, .sD2 _ _ _ s1 s2 s3 => Uses a s1 ∨ Uses a s2 ∨ Uses a s3
  | _, _, .sCut _ s1 s2 => Uses a s1 ∨ Uses a s2

/-- **The split of `Uses` into its root part and its strictly-below part.**  This
is the exact sense in which a use is either at the last rule or deep. -/
theorem uses_iff_root_or_below {a : Formula} :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ),
      (Uses a t ↔ UsesRoot a t ∨ UsesBelow a t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => simp only [Uses, UsesRoot, UsesBelow, or_false]
  | botL hb => simp only [Uses, UsesRoot, UsesBelow, or_false]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      simp only [Uses, UsesRoot, UsesBelow]
  | sImpR hm hsub s ih => simp only [Uses, UsesRoot, UsesBelow]
  | sFour hm hsub s ih => simp only [Uses, UsesRoot, UsesBelow]
  | sT hm hsub s ih => simp only [Uses, UsesRoot, UsesBelow]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [Uses, UsesRoot, UsesBelow, or_assoc]
  | sD1 h1 hsub s ih => simp only [Uses, UsesRoot, UsesBelow]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [Uses, UsesRoot, UsesBelow, or_assoc]
  | sCut hc s1 s2 ih1 ih2 =>
      simp only [Uses, UsesRoot, UsesBelow, false_or]

/-- `a` is used **deeply** in `t`: `t` uses `a`, but not at its last rule.  This
is the hypothesis of the deep-use case in `GbMDLCbB`'s residual classification. -/
def DeepUse {Γ Δ : List Formula} (a : Formula) (t : SDer true Γ Δ) : Prop :=
  Uses a t ∧ ¬ UsesRoot a t

/-- The deep-use predicate is the strictly-below use with no root use. -/
theorem deepUse_iff {Γ Δ : List Formula} {a : Formula} (t : SDer true Γ Δ) :
    (DeepUse a t ↔ UsesBelow a t ∧ ¬ UsesRoot a t) := by
  constructor
  · rintro ⟨hu, hr⟩
    rcases (uses_iff_root_or_below t).mp hu with h | h
    · exact absurd h hr
    · exact ⟨h, hr⟩
  · rintro ⟨hb, hr⟩
    exact ⟨(uses_iff_root_or_below t).mpr (Or.inr hb), hr⟩

/-- `Uses` is invariant under weakening/congruence of the conclusion contexts.
The erasure lemmas of `GbMDLCbB` are stated for a head occurrence of the erased
formula, so this lets them be applied to a swapped pre-form. -/
theorem uses_mono_iff {Γ Δ : List Formula} {a : Formula} :
    ∀ (t : SDer true Γ Δ) {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
      (Uses a (SDer.mono t hΓ hΔ) ↔ Uses a t) := by
  intro t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, Uses]
  | botL hb => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, Uses]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih1, ih2]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih1, ih2, ih3]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih1, ih2, ih3]
  | sCut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Uses]
      rw [ih1, ih2]

/-- `Uses` is invariant under context congruence. -/
theorem uses_congr_iff {Γ Δ Γ' Δ' : List Formula} (t : SDer true Γ Δ) {a : Formula}
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    (Uses a (SDer.congr t hΓ hΔ) ↔ Uses a t) :=
  uses_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

/-! ## 2. The left-premise case matrix -/

/-- **The left case matrix.**  `RectLeft a L` says that a cut on `a` with left
premise `L : Γ ⊢ a :: Δ` is deletable at this node: either `L`'s last rule never
copies the cut formula's position into a premise conclusion (leaves, `→R`, `4`,
`Mon`, `D₁`, `D₂`), or it does (`→L`, `T`, `Cut`) and the premise that copies it
is passive in `a`, so the occurrence can be erased.  `→R` is deletable
unconditionally because its explicit right tail is a `NoCopy`-controlled tail. -/
def RectLeft (a : Formula) : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax _ _ => True
  | _, _, .botL _ => True
  | _, _, .sImpL _ _ s1 s2 => ¬ Uses a s1 ∧ ¬ Uses a s2
  | _, _, .sImpR _ _ _ => True
  | _, _, .sFour _ _ _ => True
  | _, _, .sT _ _ s => ¬ Uses a s
  | _, _, .sMon _ _ _ _ _ _ => True
  | _, _, .sD1 _ _ _ => True
  | _, _, .sD2 _ _ _ _ _ _ => True
  | _, _, .sCut _ u v => ¬ Uses a u ∧ ¬ Uses a v

/-- `ax` on the left: the cut is deleted.  If the witness is the cut formula the
right premise already concludes below it; otherwise the witness survives. -/
theorem deep_left_ax {Γ Δ : List Formula} {a : Formula} {p : Nat}
    (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ a :: Δ)
    (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hcl : SatCl (SDer.sCut rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨-, -, hclR⟩ :=
    (satCl_cut rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R).mp hcl
  obtain ⟨-, hnR⟩ :=
    (noCopyAll_cut_iff rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R).mp hn
  by_cases hpa : a = Formula.atom p
  · refine ⟨SDer.mono R (fun z hz => ?_) (fun z hz => hz), ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · rw [hpa]; exact hp
      · exact hz
    · simp only [scrk_mono, scrk_sCut, scrk_ax]; omega
    · exact (satCl_mono_iff R _ _).mpr hclR
    · exact (noCopyAll_mono_iff R _ _).mpr hnR
  · exact ⟨SDer.ax hp (mem_of_cons_of_ne hq (fun h => hpa h.symm)),
      by simp only [scrk_sCut, scrk_ax]; omega, by simp only [SatCl],
      fun z hz => by simp only [NoCopy]⟩

/-- `⊥`-left on the left: the cut is deleted, the rule is already the conclusion. -/
theorem deep_left_botL {Γ Δ : List Formula} {a : Formula}
    (hb : Formula.bot ∈ Γ) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (_hcl : SatCl (SDer.sCut rfl (SDer.botL hb : SDer true Γ (a :: Δ)) R))
    (_hn : NoCopyAll S (SDer.sCut rfl (SDer.botL hb : SDer true Γ (a :: Δ)) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.botL hb : SDer true Γ (a :: Δ)) R) ∧
      SatCl t' ∧ NoCopyAll S t' :=
  ⟨SDer.botL hb, by simp only [scrk_sCut, scrk_botL]; omega, by simp only [SatCl],
    fun z hz => by simp only [NoCopy]⟩

/-- `→L` on the left with both premises passive: the copied occurrence is erased
from both premises and `→L` re-fires at the cut's conclusion. -/
theorem deep_left_sImpL_of_passive {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hnot1 : ¬ Uses a P1) (hnot2 : ¬ Uses a P2)
    (hcl : SatCl (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sImpL hm hsub P1 P2) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sImpL hm hsub P1 P2) R).mp hn
  obtain ⟨hcl1, hcl2⟩ := (satCl_sImpL).mp hclL
  have hncL : NoCopy a (SDer.sImpL hm hsub P1 P2) := (hclob a (self_mem_sub a)).1
  obtain ⟨-, hnc1, hnc2⟩ := (noCopy_sImpL_iff (a := a)).mp hncL
  have htail : ∀ z ∈ S, z ∉ T := tail_avoids_sImpL hnL
  have hn1 : NoCopyAll S P1 := fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnL z hz)).2.1
  have hn2 : NoCopyAll S P2 := fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnL z hz)).2.2
  have hsw : ∀ z, z ∈ x :: a :: Δ ↔ z ∈ a :: (x :: Δ) := fun z => mem_cons_swap x a Δ z
  obtain ⟨P1', hP1s, hP1c, hP1n⟩ :=
    erase_right (SDer.congr P1 (fun _ => Iff.rfl) hsw)
      (fun h => hnot1 ((uses_congr_iff P1 (fun _ => Iff.rfl) hsw).mp h))
      (NoCopy_congr P1 hnc1 (fun _ => Iff.rfl) hsw)
      ((satCl_congr_iff P1 (fun _ => Iff.rfl) hsw).mpr hcl1)
  obtain ⟨P2', hP2s, hP2c, hP2n⟩ := erase_right P2 hnot2 hnc2 hcl2
  have hn1' : NoCopyAll S P1' :=
    fun z hz => hP1n z ((noCopyAll_congr_iff P1 (fun _ => Iff.rfl) hsw).mpr hn1 z hz)
  have hn2' : NoCopyAll S P2' := fun z hz => hP2n z (hn2 z hz)
  refine ⟨SDer.sImpL hm hsub P1' P2', ?_, ?_, ?_⟩
  · simp only [scrk_sImpL, scrk_sCut, hP1s, hP2s, scrk_congr]; omega
  · exact (satCl_sImpL).mpr ⟨hP1c, hP2c⟩
  · intro z hz
    exact (noCopy_sImpL_iff (a := z)).mpr ⟨htail z hz, hn1' z hz, hn2' z hz⟩

/-- `→R` on the left: the cut is deleted unconditionally.  The node's explicit
right tail is `NoCopy`-controlled, so it misses `a` and the tail relation passes
from `a :: Δ` to `Δ`; the premise is reused verbatim. -/
theorem deep_left_sImpR {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (P : SDer true (x :: Γ) (y :: Δ₁))
    (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sImpR hm hsub P))
    (hcl : SatCl (SDer.sCut rfl (SDer.sImpR hm hsub P) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sImpR hm hsub P) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.sImpR hm hsub P) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sImpR hm hsub P) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sImpR hm hsub P) R).mp hn
  have hnc : NoCopy a (SDer.sImpR hm hsub P) := (hclob a (self_mem_sub a)).1
  have hne : a ∉ Δ₁ := ((noCopy_sImpR_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.imp x y ∈ Δ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  refine ⟨SDer.sImpR hm' hsub' P, ?_, ?_, ?_⟩
  · simp only [scrk_sImpR, scrk_sCut]; omega
  · exact (satCl_sImpR).mpr ((satCl_sImpR).mp hclL)
  · exact (noCopyAll_sImpR_iff).mpr
      ⟨tail_avoids_sImpR hnL, ((noCopyAll_sImpR_iff).mp hnL).2⟩

/-- `4` on the left: the cut is deleted unconditionally.  The premise lives at
`[b]` and its tail is related to `boxes Γ`, so no position is copied. -/
theorem deep_left_sFour {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ a :: Δ) (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (A : SDer true T [b]) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sFour hm hsub A))
    (hcl : SatCl (SDer.sCut rfl (SDer.sFour hm hsub A) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sFour hm hsub A) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.sFour hm hsub A) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨-, hclL, -⟩ := (satCl_cut rfl (SDer.sFour hm hsub A) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sFour hm hsub A) R).mp hn
  have hm' : Formula.box b ∈ Δ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sFour hm' hsub A, by simp only [scrk_sFour, scrk_sCut]; omega,
    (satCl_sFour).mpr ((satCl_sFour).mp hclL),
    fun z hz => (noCopy_sFour_iff).mpr ((noCopy_sFour_iff).mp (hnL z hz))⟩

/-- `T` on the left with a passive premise: the copied occurrence is erased from
the premise's right context and `T` re-fires at the cut's conclusion. -/
theorem deep_left_sT_of_passive {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hnot : ¬ Uses a B)
    (hcl : SatCl (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sT hm hsub B) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.sT hm hsub B) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sT hm hsub B) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sT hm hsub B) R).mp hn
  have hnc : NoCopy a (SDer.sT hm hsub B) := (hclob a (self_mem_sub a)).1
  obtain ⟨-, hncB⟩ := (noCopy_sT_iff (a := a)).mp hnc
  have htail : ∀ z ∈ S, z ∉ T := tail_avoids_sT hnL
  have hnB : NoCopyAll S B := fun z hz => ((noCopy_sT_iff (a := z)).mp (hnL z hz)).2
  obtain ⟨B', hBs, hBc, hBn⟩ := erase_right B hnot hncB ((satCl_sT).mp hclL)
  refine ⟨SDer.sT hm hsub B', ?_, ?_, ?_⟩
  · simp only [scrk_sT, scrk_sCut, hBs]; omega
  · exact (satCl_sT).mpr hBc
  · intro z hz
    exact (noCopy_sT_iff (a := z)).mpr ⟨htail z hz, hBn z (hnB z hz)⟩

/-- `Mon` on the left: the cut is deleted unconditionally; the premise side
formulas sit at `[θ]`, `[χ]`, `[ψ]` and the tail is related to `boxes Γ`. -/
theorem deep_left_sMon {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ a :: Δ)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sMon h1 h2 hsub P1 P2 P3))
    (hcl : SatCl (SDer.sCut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨-, hclL, -⟩ := (satCl_cut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hn
  have h2' : Formula.ob θ χ ∈ Δ := mem_of_cons_of_ne h2 (fun h => hroot (Or.inr h.symm))
  exact ⟨SDer.sMon h1 h2' hsub P1 P2 P3,
    by simp only [scrk_sMon, scrk_sCut]; omega,
    (satCl_sMon).mpr ((satCl_sMon).mp hclL),
    fun z hz => (noCopy_sMon_iff).mpr ((noCopy_sMon_iff).mp (hnL z hz))⟩

/-- `D₁` on the left: the cut is deleted unconditionally (the premise's right
context is `[]`, the principal is the left-context `O(φ/ψ)`). -/
theorem deep_left_sD1 {Γ Δ T : List Formula} {a φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P : SDer true (φ :: T) []) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hcl : SatCl (SDer.sCut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨-, hclL, -⟩ :=
    (satCl_cut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hcl
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hn
  exact ⟨SDer.sD1 (Δ := Δ) h1 hsub P, by simp only [scrk_sD1, scrk_sCut]; omega,
    (satCl_sD1).mpr ((satCl_sD1).mp hclL),
    fun z hz => (noCopy_sD1_iff).mpr ((noCopy_sD1_iff).mp (hnL z hz))⟩

/-- `D₂` on the left: the cut is deleted unconditionally (both principals are
left-context `O(·/·)` formulas). -/
theorem deep_left_sD2 {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hcl : SatCl (SDer.sCut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤
        scrk (SDer.sCut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨-, hclL, -⟩ :=
    (satCl_cut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hcl
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hn
  exact ⟨SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3,
    by simp only [scrk_sD2, scrk_sCut]; omega,
    (satCl_sD2).mpr ((satCl_sD2).mp hclL),
    fun z hz => (noCopy_sD2_iff).mpr ((noCopy_sD2_iff).mp (hnL z hz))⟩

/-- `Cut` on the left with both premises passive: the copied occurrence is erased
from both premises' right contexts and the nested cut re-fires at the cut's
conclusion. -/
theorem deep_left_sCut_of_passive {Γ Δ : List Formula} {a b : Formula}
    (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hnotU : ¬ Uses a u) (hnotV : ¬ Uses a v)
    (hcl : SatCl (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sCut hc u v) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl (SDer.sCut hc u v) R) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sCut hc u v) R).mp hcl
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sCut hc u v) R).mp hn
  have hncL : NoCopy a (SDer.sCut hc u v) := (hclob a (self_mem_sub a)).1
  obtain ⟨hncU, hncV⟩ := (noCopy_sCut_iff hc u v).mp hncL
  obtain ⟨hcob, hclU, hclV⟩ := (satCl_cut hc u v).mp hclL
  obtain ⟨hnU, hnV⟩ := (noCopyAll_cut_iff hc u v).mp hnL
  have hsw : ∀ z, z ∈ b :: a :: Δ ↔ z ∈ a :: (b :: Δ) := fun z => mem_cons_swap b a Δ z
  obtain ⟨u', hus, huc, hun⟩ :=
    erase_right (SDer.congr u (fun _ => Iff.rfl) hsw)
      (fun h => hnotU ((uses_congr_iff u (fun _ => Iff.rfl) hsw).mp h))
      (NoCopy_congr u hncU (fun _ => Iff.rfl) hsw)
      ((satCl_congr_iff u (fun _ => Iff.rfl) hsw).mpr hclU)
  obtain ⟨v', hvs, hvc, hvn⟩ := erase_right v hnotV hncV hclV
  have hnuU : NoCopyAll S u' :=
    fun z hz => hun z ((noCopyAll_congr_iff u (fun _ => Iff.rfl) hsw).mpr hnU z hz)
  have hnuV : NoCopyAll S v' := fun z hz => hvn z (hnV z hz)
  refine ⟨SDer.sCut hc u' v', ?_, ?_, ?_⟩
  · simp only [scrk_sCut, hus, hvs, scrk_congr]; omega
  · refine (satCl_cut hc u' v').mpr ⟨fun c hc' => ⟨?_, ?_⟩, huc, hvc⟩
    · exact hun c (NoCopy_congr u ((hcob c hc').1) (fun _ => Iff.rfl) hsw)
    · exact hvn c ((hcob c hc').2)
  · exact (noCopyAll_cut_iff hc u' v').mpr ⟨hnuU, hnuV⟩

/-- **The left dispatcher: the deep-use cut is deleted, at the same conclusion.**
For a root cut whose left premise `L` satisfies the case matrix `RectLeft a L`, the
cut is deleted into a derivation of the very conclusion `Γ ⊢ Δ`, preserving
`SatCl` and the whole component `S`, with the cut rank of the left premise. -/
theorem deep_cut_left_elim {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectLeft a L) (hroot : ¬ UsesRoot a L)
    (hcl : SatCl (SDer.sCut rfl L R)) (hn : NoCopyAll S (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sCut rfl L R) ∧ SatCl t' ∧
      NoCopyAll S t' := by
  cases L with
  | ax hp hq => exact deep_left_ax hp hq R hcl hn
  | botL hb => exact deep_left_botL hb R hcl hn
  | sImpL hm hsub P1 P2 =>
      have hd : ¬ Uses a P1 ∧ ¬ Uses a P2 := by simpa only [RectLeft] using hdel
      exact deep_left_sImpL_of_passive hm hsub P1 P2 R hd.1 hd.2 hcl hn
  | sImpR hm hsub P => exact deep_left_sImpR hm hsub P R hroot hcl hn
  | sFour hm hsub A => exact deep_left_sFour hm hsub A R hroot hcl hn
  | sT hm hsub B =>
      have hd : ¬ Uses a B := by simpa only [RectLeft] using hdel
      exact deep_left_sT_of_passive hm hsub B R hd hcl hn
  | sMon h1 h2 hsub P1 P2 P3 =>
      exact deep_left_sMon h1 h2 hsub P1 P2 P3 R hroot hcl hn
  | sD1 h1 hsub P => exact deep_left_sD1 h1 hsub P R hcl hn
  | sD2 h1 h2 hsub P1 P2 P3 => exact deep_left_sD2 h1 h2 hsub P1 P2 P3 R hcl hn
  | sCut hc u v =>
      have hd : ¬ Uses a u ∧ ¬ Uses a v := by simpa only [RectLeft] using hdel
      exact deep_left_sCut_of_passive hc u v R hd.1 hd.2 hcl hn

/-- **The first-rule dichotomy, left.**  At every derivation either the left case
matrix deletes the cut at this node, or the formula is used strictly below it. -/
theorem rectLeft_or_usesBelow {a : Formula} :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), RectLeft a t ∨ UsesBelow a t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => exact Or.inl (by simp only [RectLeft])
  | botL hb => exact Or.inl (by simp only [RectLeft])
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      by_cases h1 : Uses a s1
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : Uses a s2
        · exact Or.inr (Or.inr h2)
        · exact Or.inl (by simpa only [RectLeft] using And.intro h1 h2)
  | sImpR hm hsub s ih => exact Or.inl (by simp only [RectLeft])
  | sFour hm hsub s ih => exact Or.inl (by simp only [RectLeft])
  | sT hm hsub s ih =>
      by_cases h : Uses a s
      · exact Or.inr h
      · exact Or.inl (by simpa only [RectLeft] using h)
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => exact Or.inl (by simp only [RectLeft])
  | sD1 h1 hsub s ih => exact Or.inl (by simp only [RectLeft])
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => exact Or.inl (by simp only [RectLeft])
  | sCut hc u v ihu ihv =>
      by_cases h1 : Uses a u
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : Uses a v
        · exact Or.inr (Or.inr h2)
        · exact Or.inl (by simpa only [RectLeft] using And.intro h1 h2)

/-! ## 3. The right-premise case matrix -/

/-- **The right case matrix.**  `RectRight a R` says that a cut on `a` with right
premise `R : a :: Γ ⊢ Δ` is deletable at this node: either `R`'s last rule relates
its premise's left tail to `a :: Γ` by a `NoCopy`-controlled tail (`→L`, `T`, `4`,
`Mon`, `D₁`, `D₂`, leaves), or it copies `a :: Γ` verbatim (`→R`, `Cut`) and the
premise is passive in `a`, so the occurrence can be erased. -/
def RectRight (a : Formula) : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax _ _ => True
  | _, _, .botL _ => True
  | _, _, .sImpL _ _ _ _ => True
  | _, _, .sImpR _ _ s => ¬ Uses a s
  | _, _, .sFour _ _ _ => True
  | _, _, .sT _ _ _ => True
  | _, _, .sMon _ _ _ _ _ _ => True
  | _, _, .sD1 _ _ _ => True
  | _, _, .sD2 _ _ _ _ _ _ => True
  | _, _, .sCut _ u v => ¬ Uses a u ∧ ¬ Uses a v

/-- `ax` on the right: the cut is deleted.  If the witness is the cut formula it
survives into the conclusion; otherwise the left premise already concludes below
it. -/
theorem deep_right_ax {Γ Δ : List Formula} {a : Formula} {p : Nat}
    (hp : Formula.atom p ∈ a :: Γ) (hq : Formula.atom p ∈ Δ)
    (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hcl : SatCl (SDer.sCut rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  by_cases hpa : a = Formula.atom p
  · obtain ⟨-, hclL, -⟩ :=
      (satCl_cut rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)).mp hcl
    obtain ⟨hnL, -⟩ :=
      (noCopyAll_cut_iff rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)).mp hn
    have haΔ : a ∈ Δ := by rw [hpa]; exact hq
    refine ⟨SDer.mono L (fun z hz => hz) (fun z hz => ?_), ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact haΔ
      · exact hz
    · simp only [scrk_mono, scrk_sCut]; omega
    · exact (satCl_mono_iff L _ _).mpr hclL
    · exact (noCopyAll_mono_iff L _ _).mpr hnL
  · exact ⟨SDer.ax (mem_of_cons_of_ne hp (fun h => hpa h.symm)) hq,
      by simp only [scrk_sCut, scrk_ax]; omega, by simp only [SatCl],
      fun z hz => by simp only [NoCopy]⟩

/-- `⊥`-left on the right: the cut is deleted, the rule is already the
conclusion. -/
theorem deep_right_botL {Γ Δ : List Formula} {a : Formula}
    (hb : Formula.bot ∈ a :: Γ) (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.botL hb : SDer true (a :: Γ) Δ))
    (_hcl : SatCl (SDer.sCut rfl L (SDer.botL hb : SDer true (a :: Γ) Δ)))
    (_hn : NoCopyAll S (SDer.sCut rfl L (SDer.botL hb : SDer true (a :: Γ) Δ))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.botL hb : SDer true (a :: Γ) Δ)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  have hb' : Formula.bot ∈ Γ := mem_of_cons_of_ne hb (fun h => hroot h.symm)
  exact ⟨SDer.botL hb', by simp only [scrk_sCut, scrk_botL]; omega,
    by simp only [SatCl], fun z hz => by simp only [NoCopy]⟩

/-- `→L` on the right: the cut is deleted; the tail avoids the cut formula by
`NoCopy`, so `→L` re-fires at the cut's conclusion with the same premises. -/
theorem deep_right_sImpL {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ a :: Γ)
    (Q1 : SDer true T (x :: Δ)) (Q2 : SDer true (y :: T) Δ)
    (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sImpL hm hsub Q1 Q2))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sImpL hm hsub Q1 Q2)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sImpL hm hsub Q1 Q2))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sImpL hm hsub Q1 Q2)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sImpL hm hsub Q1 Q2)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sImpL hm hsub Q1 Q2)).mp hn
  have hnc : NoCopy a (SDer.sImpL hm hsub Q1 Q2) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sImpL_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.imp x y ∈ Γ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sImpL hm' hsub' Q1 Q2,
    by simp only [scrk_sImpL, scrk_sCut]; omega,
    (satCl_sImpL).mpr ((satCl_sImpL).mp hclR),
    fun z hz => (noCopy_sImpL_iff).mpr ((noCopy_sImpL_iff).mp (hnR z hz))⟩

/-- `→R` on the right with a passive premise: the copied occurrence is erased from
the premise's left context and `→R` re-fires at the cut's conclusion. -/
theorem deep_right_sImpR_of_passive {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁))
    (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hnot : ¬ Uses a Q)
    (hcl : SatCl (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sImpR hm hsub Q))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sImpR hm hsub Q)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sImpR hm hsub Q)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sImpR hm hsub Q)).mp hn
  have hnc : NoCopy a (SDer.sImpR hm hsub Q) := (hclob a (self_mem_sub a)).2
  obtain ⟨-, hncQ⟩ := (noCopy_sImpR_iff (a := a)).mp hnc
  have htail : ∀ z ∈ S, z ∉ Δ₁ := tail_avoids_sImpR hnR
  have hnQ : NoCopyAll S Q := ((noCopyAll_sImpR_iff).mp hnR).2
  have hsw : ∀ z, z ∈ x :: a :: Γ ↔ z ∈ a :: (x :: Γ) := fun z => mem_cons_swap x a Γ z
  obtain ⟨Q', hQs, hQc, hQn⟩ :=
    erase_left (SDer.congr Q hsw (fun _ => Iff.rfl))
      (fun h => hnot ((uses_congr_iff Q hsw (fun _ => Iff.rfl)).mp h))
      (NoCopy_congr Q hncQ hsw (fun _ => Iff.rfl))
      ((satCl_congr_iff Q hsw (fun _ => Iff.rfl)).mpr ((satCl_sImpR).mp hclR))
  have hnQ' : NoCopyAll S Q' :=
    fun z hz => hQn z ((noCopyAll_congr_iff Q hsw (fun _ => Iff.rfl)).mpr hnQ z hz)
  exact ⟨SDer.sImpR hm hsub Q', by simp only [scrk_sImpR, scrk_sCut, hQs, scrk_congr]; omega,
    (satCl_sImpR).mpr hQc, (noCopyAll_sImpR_iff).mpr ⟨htail, hnQ'⟩⟩

/-- `4` on the right: the cut is deleted unconditionally.  The premise's tail is
related to `boxes (a :: Γ)` and avoids `a` by `NoCopy`, so it lands in
`boxes Γ`. -/
theorem deep_right_sFour {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Δ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (A : SDer true T [b]) (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hcl : SatCl (SDer.sCut rfl L (SDer.sFour hm hsub A)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sFour hm hsub A))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sFour hm hsub A)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sFour hm hsub A)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sFour hm hsub A)).mp hn
  have hnc : NoCopy a (SDer.sFour hm hsub A) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sFour_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  exact ⟨SDer.sFour hm hsub' A, by simp only [scrk_sFour, scrk_sCut]; omega,
    (satCl_sFour).mpr ((satCl_sFour).mp hclR),
    fun z hz => (noCopy_sFour_iff).mpr ((noCopy_sFour_iff).mp (hnR z hz))⟩

/-- `T` on the right: the cut is deleted; the premise's tail lies in `a :: Γ` and
avoids `a`, hence lies in `Γ`. -/
theorem deep_right_sT {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ a :: Γ)
    (B : SDer true (b :: T) Δ) (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sT (Δ := Δ) hm hsub B))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sT (Δ := Δ) hm hsub B)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sT (Δ := Δ) hm hsub B))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sT (Δ := Δ) hm hsub B)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sT (Δ := Δ) hm hsub B)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sT (Δ := Δ) hm hsub B)).mp hn
  have hnc : NoCopy a (SDer.sT (Δ := Δ) hm hsub B) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sT_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.box b ∈ Γ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sT hm' hsub' B, by simp only [scrk_sT, scrk_sCut]; omega,
    (satCl_sT).mpr ((satCl_sT).mp hclR),
    fun z hz => (noCopy_sT_iff).mpr ((noCopy_sT_iff).mp (hnR z hz))⟩

/-- `Mon` on the right: the cut is deleted; the boxed tail drops `a` by `NoCopy`. -/
theorem deep_right_sMon {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (h2 : Formula.ob θ χ ∈ Δ)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sMon h1 h2 hsub P1 P2 P3))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)).mp hn
  have hnc : NoCopy a (SDer.sMon h1 h2 hsub P1 P2 P3) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sMon_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hroot (Or.inl h.symm))
  exact ⟨SDer.sMon h1' h2 hsub' P1 P2 P3,
    by simp only [scrk_sMon, scrk_sCut]; omega,
    (satCl_sMon).mpr ((satCl_sMon).mp hclR),
    fun z hz => (noCopy_sMon_iff).mpr ((noCopy_sMon_iff).mp (hnR z hz))⟩

/-- `D₁` on the right: the cut is deleted. -/
theorem deep_right_sD1 {Γ Δ T : List Formula} {a φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P : SDer true (φ :: T) []) (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sD1 (Δ := Δ) h1 hsub P))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hn
  have hnc : NoCopy a (SDer.sD1 (Δ := Δ) h1 hsub P) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sD1_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hroot h.symm)
  exact ⟨SDer.sD1 (Δ := Δ) h1' hsub' P,
    by simp only [scrk_sD1, scrk_sCut]; omega,
    (satCl_sD1).mpr ((satCl_sD1).mp hclR),
    fun z hz => (noCopy_sD1_iff).mpr ((noCopy_sD1_iff).mp (hnR z hz))⟩

/-- `D₂` on the right: the cut is deleted. -/
theorem deep_right_sD2 {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (h2 : Formula.ob θ χ ∈ a :: Γ)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hroot : ¬ UsesRoot a (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3))
    (hcl : SatCl (SDer.sCut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)) ∧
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
  exact ⟨SDer.sD2 (Δ := Δ) h1' h2' hsub' P1 P2 P3,
    by simp only [scrk_sD2, scrk_sCut]; omega,
    (satCl_sD2).mpr ((satCl_sD2).mp hclR),
    fun z hz => (noCopy_sD2_iff).mpr ((noCopy_sD2_iff).mp (hnR z hz))⟩

/-- `Cut` on the right with both premises passive: erase the copied occurrence
from both premises' left contexts and re-fire the nested cut. -/
theorem deep_right_sCut_of_passive {Γ Δ : List Formula} {a b : Formula}
    (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ)) {S : List Formula}
    (hnotU : ¬ Uses a u) (hnotV : ¬ Uses a v)
    (hcl : SatCl (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sCut hc u v))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ scrk (SDer.sCut rfl L (SDer.sCut hc u v)) ∧
      SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sCut hc u v)).mp hcl
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sCut hc u v)).mp hn
  have hncR : NoCopy a (SDer.sCut hc u v) := (hclob a (self_mem_sub a)).2
  obtain ⟨hncU, hncV⟩ := (noCopy_sCut_iff hc u v).mp hncR
  obtain ⟨hcob, hclU, hclV⟩ := (satCl_cut hc u v).mp hclR
  obtain ⟨hnU, hnV⟩ := (noCopyAll_cut_iff hc u v).mp hnR
  have hsw : ∀ z, z ∈ b :: a :: Γ ↔ z ∈ a :: (b :: Γ) := fun z => mem_cons_swap b a Γ z
  obtain ⟨u', hus, huc, hun⟩ := erase_left u hnotU hncU hclU
  obtain ⟨v', hvs, hvc, hvn⟩ :=
    erase_left (SDer.congr v hsw (fun _ => Iff.rfl))
      (fun h => hnotV ((uses_congr_iff v hsw (fun _ => Iff.rfl)).mp h))
      (NoCopy_congr v hncV hsw (fun _ => Iff.rfl))
      ((satCl_congr_iff v hsw (fun _ => Iff.rfl)).mpr hclV)
  have hnvV : NoCopyAll S v' :=
    fun z hz => hvn z ((noCopyAll_congr_iff v hsw (fun _ => Iff.rfl)).mpr hnV z hz)
  refine ⟨SDer.sCut hc u' v', ?_, ?_, ?_⟩
  · simp only [scrk_sCut, hus, hvs, scrk_congr]; omega
  · refine (satCl_cut hc u' v').mpr ⟨fun c hc' => ⟨?_, ?_⟩, huc, hvc⟩
    · exact hun c ((hcob c hc').1)
    · exact hvn c (NoCopy_congr v ((hcob c hc').2) hsw (fun _ => Iff.rfl))
  · exact (noCopyAll_cut_iff hc u' v').mpr ⟨fun z hz => hun z (hnU z hz), hnvV⟩

/-- **The right dispatcher: the deep-use cut is deleted, at the same
conclusion.**  For a root cut whose right premise `R` satisfies the case matrix
`RectRight a R`, the cut is deleted into a derivation of `Γ ⊢ Δ`, preserving
`SatCl` and the whole component `S`. -/
theorem deep_cut_right_elim {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectRight a R) (hroot : ¬ UsesRoot a R)
    (hcl : SatCl (SDer.sCut rfl L R)) (hn : NoCopyAll S (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sCut rfl L R) ∧ SatCl t' ∧
      NoCopyAll S t' := by
  cases R with
  | ax hp hq => exact deep_right_ax hp hq L hcl hn
  | botL hb => exact deep_right_botL hb L hroot hcl hn
  | sImpL hm hsub Q1 Q2 => exact deep_right_sImpL hm hsub Q1 Q2 L hroot hcl hn
  | sImpR hm hsub Q =>
      have hd : ¬ Uses a Q := by simpa only [RectRight] using hdel
      exact deep_right_sImpR_of_passive hm hsub Q L hd hcl hn
  | sFour hm hsub A => exact deep_right_sFour hm hsub A L hcl hn
  | sT hm hsub B => exact deep_right_sT hm hsub B L hroot hcl hn
  | sMon h1 h2 hsub P1 P2 P3 => exact deep_right_sMon h1 h2 hsub P1 P2 P3 L hroot hcl hn
  | sD1 h1 hsub P => exact deep_right_sD1 h1 hsub P L hroot hcl hn
  | sD2 h1 h2 hsub P1 P2 P3 => exact deep_right_sD2 h1 h2 hsub P1 P2 P3 L hroot hcl hn
  | sCut hc u v =>
      have hd : ¬ Uses a u ∧ ¬ Uses a v := by simpa only [RectRight] using hdel
      exact deep_right_sCut_of_passive hc u v L hd.1 hd.2 hcl hn

/-- **The first-rule dichotomy, right.** -/
theorem rectRight_or_usesBelow {a : Formula} :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), RectRight a t ∨ UsesBelow a t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => exact Or.inl (by simp only [RectRight])
  | botL hb => exact Or.inl (by simp only [RectRight])
  | sImpL hm hsub s1 s2 ih1 ih2 => exact Or.inl (by simp only [RectRight])
  | sImpR hm hsub s ih =>
      by_cases h : Uses a s
      · exact Or.inr h
      · exact Or.inl h
  | sFour hm hsub s ih => exact Or.inl (by simp only [RectRight])
  | sT hm hsub s ih => exact Or.inl (by simp only [RectRight])
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => exact Or.inl (by simp only [RectRight])
  | sD1 h1 hsub s ih => exact Or.inl (by simp only [RectRight])
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => exact Or.inl (by simp only [RectRight])
  | sCut hc u v ihu ihv =>
      by_cases h1 : Uses a u
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : Uses a v
        · exact Or.inr (Or.inr h2)
        · exact Or.inl ⟨h1, h2⟩

/-! ## 4. The copying rows: the canonical commutant and its exact obstruction

Where the case matrix is `False` (the copying rows with a live use in a premise),
the cut cannot be deleted in place: the re-fired rule must carry the other
premise's conclusion context in its explicit tail.  The three theorems below
build the actual merge-based commutant of the deep-use cut and prove that **no
inner reduct whatsoever** satisfies the component once it meets that context.
They are the kernel-checked form of the obstruction: not "this reduction was not
found" but "every reduct of this shape loses the component". -/

/-- **Left `→L`: the commutant loses the component.**  The deep-use cut past a
left `→L` cuts both premises against the right premise and re-fires `→L` at the
merged tail `T ++ Γ`, where `Γ` is the right premise's conclusion context.  Any
component formula occurring in `Γ` therefore breaks `NoCopyAll`, whatever the two
inner reducts are. -/
theorem deep_left_sImpL_commutation_obstructed {Γ Δ T : List Formula} {a x y : Formula}
    {S : List Formula} (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) {z : Formula} (hzS : z ∈ S) (hzΓ : z ∈ Γ) :
    ¬ NoCopyAll S
      (SDer.sImpL (Γ := T ++ Γ) (Δ := Δ ++ Δ) (Γ₁ := T ++ Γ) (x := x) (y := y)
        (List.mem_append_right _ hm) (fun w hw => hw)
        (SDer.merge (SDer.congr P1 (fun _ => Iff.rfl)
          (fun w => mem_cons_swap x a Δ w)) R)
        (SDer.merge P2 R)) := by
  intro h
  exact tail_avoids_sImpL h z hzS (List.mem_append_right _ hzΓ)

/-- **Left `T`: the commutant loses the component.**  The deep-use cut past a left
`T` cuts the premise against the right premise and re-fires `T` at the merged tail
`T ++ Γ`; any component formula in `Γ` breaks `NoCopyAll`. -/
theorem deep_left_sT_commutation_obstructed {Γ Δ T : List Formula} {a b : Formula}
    {S : List Formula} (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    {z : Formula} (hzS : z ∈ S) (hzΓ : z ∈ Γ) :
    ¬ NoCopyAll S
      (SDer.sT (Γ := T ++ Γ) (Δ := Δ ++ Δ) (Γ₁ := T ++ Γ) (b := b)
        (List.mem_append_right _ hm) (fun w hw => hw) (SDer.merge B R)) := by
  intro h
  exact tail_avoids_sT h z hzS (List.mem_append_right _ hzΓ)

/-- **Right `→R`: the commutant loses the component.**  The deep-use cut past a
right `→R` merges the left premise into the `→R` premise and re-fires `→R` at the
tail `Δ ++ Δ₁`, which contains the cut's own right context `Δ`.  Any component
formula occurring in `Δ` breaks `NoCopyAll`, whatever the inner reduct is. -/
theorem deep_right_sImpR_commutation_obstructed {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    {S : List Formula} (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    {z : Formula} (hzS : z ∈ S) (hzΔ : z ∈ Δ) :
    ¬ NoCopyAll S
      (SDer.sImpR (Γ := Γ ++ Γ) (Δ := Δ ++ Δ₁) (Δ₁ := Δ ++ Δ₁) (x := x) (y := y)
        (List.mem_append_left _ hm) (fun w hw => hw)
        (SDer.congr
          (SDer.merge L (SDer.congr Q (fun w => mem_cons_swap x a Γ w)
            (fun _ => Iff.rfl)))
          (fun w => mem_append_cons (A := Γ) (B := Γ) (c := x) (x := w))
          (fun w => mem_append_cons (A := Δ) (B := Δ₁) (c := y) (x := w)))) := by
  intro h
  exact tail_avoids_sImpR h z hzS (List.mem_append_left _ hzΔ)

/-! ## 5. The descent: deleting the first deletable deep cut

`HasDeepCut` is the search predicate of the descent — a cut whose formula is not
root-essential in a premise that satisfies the case matrix, or such a cut deeper
in a premise.  `eraseDeep_aux` is the size induction that deletes the first one,
re-firing every ancestor with its tails verbatim (exactly the discipline of
`GbMDLNonRoot.erasePassive_aux`) and carrying the component list `S ++ sub a` into
a cut's premises. -/

/-- The search predicate of the deep-use descent: the first rule (reading down)
at which the cut is deletable. -/
def HasDeepCut : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax _ _ => False
  | _, _, .botL _ => False
  | _, _, .sImpL _ _ s1 s2 => HasDeepCut s1 ∨ HasDeepCut s2
  | _, _, .sImpR _ _ s => HasDeepCut s
  | _, _, .sFour _ _ s => HasDeepCut s
  | _, _, .sT _ _ s => HasDeepCut s
  | _, _, .sMon _ _ _ s1 s2 s3 => HasDeepCut s1 ∨ HasDeepCut s2 ∨ HasDeepCut s3
  | _, _, .sD1 _ _ s => HasDeepCut s
  | _, _, .sD2 _ _ _ s1 s2 s3 => HasDeepCut s1 ∨ HasDeepCut s2 ∨ HasDeepCut s3
  | _, _, @SDer.sCut _ _ _ a _ u v =>
      (¬ UsesRoot a u ∧ RectLeft a u) ∨ (¬ UsesRoot a v ∧ RectRight a v)
        ∨ HasDeepCut u ∨ HasDeepCut v

/-- **The descent.**  A derivation carrying `SatCl` and the component `S` that has
a deletable deep cut anywhere has a same-conclusion reduct, of no larger cut rank,
still carrying `SatCl` and the component.  The cut is **deleted**, never
commuted: every ancestor rule is re-fired with its explicit tails verbatim, and a
rebuilt `sCut` on `a` obtains the obligation `NoCopyAll (sub a)` of the replaced
premise by running the induction hypothesis at `S ++ sub a`. -/
theorem eraseDeep_aux {Γ Δ : List Formula} (t : SDer true Γ Δ) :
    ∀ (S : List Formula), SatClS S t → HasDeepCut t →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk t ∧ SatClS S t' := by
  induction t with
  | ax hp hq =>
      intro S _ h
      simp only [HasDeepCut] at h
  | botL hb =>
      intro S _ h
      simp only [HasDeepCut] at h
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro S hcl hpc
      rw [satClS_sImpL_iff] at hcl
      obtain ⟨htail, hcs1, hcs2⟩ := hcl
      rcases hpc with hpc1 | hpc2
      · obtain ⟨s1', hlt, hcs1'⟩ := ih1 S hcs1 hpc1
        refine ⟨SDer.sImpL hm hsub s1' s2, ?_, ?_⟩
        · simp only [scrk_sImpL]; omega
        · rw [satClS_sImpL_iff]; exact ⟨htail, hcs1', hcs2⟩
      · obtain ⟨s2', hlt, hcs2'⟩ := ih2 S hcs2 hpc2
        refine ⟨SDer.sImpL hm hsub s1 s2', ?_, ?_⟩
        · simp only [scrk_sImpL]; omega
        · rw [satClS_sImpL_iff]; exact ⟨htail, hcs1, hcs2'⟩
  | sImpR hm hsub s ih =>
      intro S hcl hpc
      rw [satClS_sImpR_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sImpR hm hsub s', ?_, ?_⟩
      · simp only [scrk_sImpR]; omega
      · rw [satClS_sImpR_iff]; exact ⟨htail, hcs'⟩
  | sFour hm hsub s ih =>
      intro S hcl hpc
      rw [satClS_sFour_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sFour hm hsub s', ?_, ?_⟩
      · simp only [scrk_sFour]; omega
      · rw [satClS_sFour_iff]; exact ⟨htail, hcs'⟩
  | sT hm hsub s ih =>
      intro S hcl hpc
      rw [satClS_sT_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sT hm hsub s', ?_, ?_⟩
      · simp only [scrk_sT]; omega
      · rw [satClS_sT_iff]; exact ⟨htail, hcs'⟩
  | sMon h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro S hcl hpc
      rw [satClS_sMon_iff] at hcl
      obtain ⟨htail, hc1, hc2, hc3⟩ := hcl
      rcases hpc with hpc1 | hpc2 | hpc3
      · obtain ⟨P1', hlt, hc1'⟩ := ih1 S hc1 hpc1
        refine ⟨SDer.sMon h1 h2 hsub P1' P2 P3, ?_, ?_⟩
        · simp only [scrk_sMon]; omega
        · rw [satClS_sMon_iff]; exact ⟨htail, hc1', hc2, hc3⟩
      · obtain ⟨P2', hlt, hc2'⟩ := ih2 S hc2 hpc2
        refine ⟨SDer.sMon h1 h2 hsub P1 P2' P3, ?_, ?_⟩
        · simp only [scrk_sMon]; omega
        · rw [satClS_sMon_iff]; exact ⟨htail, hc1, hc2', hc3⟩
      · obtain ⟨P3', hlt, hc3'⟩ := ih3 S hc3 hpc3
        refine ⟨SDer.sMon h1 h2 hsub P1 P2 P3', ?_, ?_⟩
        · simp only [scrk_sMon]; omega
        · rw [satClS_sMon_iff]; exact ⟨htail, hc1, hc2, hc3'⟩
  | sD1 h1 hsub s ih =>
      intro S hcl hpc
      rw [satClS_sD1_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sD1 h1 hsub s', ?_, ?_⟩
      · simp only [scrk_sD1]; omega
      · rw [satClS_sD1_iff]; exact ⟨htail, hcs'⟩
  | sD2 h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro S hcl hpc
      rw [satClS_sD2_iff] at hcl
      obtain ⟨htail, hc1, hc2, hc3⟩ := hcl
      rcases hpc with hpc1 | hpc2 | hpc3
      · obtain ⟨P1', hlt, hc1'⟩ := ih1 S hc1 hpc1
        refine ⟨SDer.sD2 h1 h2 hsub P1' P2 P3, ?_, ?_⟩
        · simp only [scrk_sD2]; omega
        · rw [satClS_sD2_iff]; exact ⟨htail, hc1', hc2, hc3⟩
      · obtain ⟨P2', hlt, hc2'⟩ := ih2 S hc2 hpc2
        refine ⟨SDer.sD2 h1 h2 hsub P1 P2' P3, ?_, ?_⟩
        · simp only [scrk_sD2]; omega
        · rw [satClS_sD2_iff]; exact ⟨htail, hc1, hc2', hc3⟩
      · obtain ⟨P3', hlt, hc3'⟩ := ih3 S hc3 hpc3
        refine ⟨SDer.sD2 h1 h2 hsub P1 P2 P3', ?_, ?_⟩
        · simp only [scrk_sD2]; omega
        · rw [satClS_sD2_iff]; exact ⟨htail, hc1, hc2, hc3'⟩
  | sCut hc u v ihu ihv =>
      rename_i a
      intro S hcl hpc
      obtain ⟨hcob, hcsu, hcsv⟩ := (satClS_cut_iff hc u v).mp hcl
      rcases hpc with hdel | hdel | hpu | hpv
      · obtain ⟨t', hlt, hcl', hn'⟩ :=
          deep_cut_left_elim u v (hdel.2) (hdel.1) hcl.1 hcl.2
        exact ⟨t', by simp only [scrk_sCut]; simpa only [scrk_sCut] using hlt, hcl', hn'⟩
      · obtain ⟨t', hlt, hcl', hn'⟩ :=
          deep_cut_right_elim u v (hdel.2) (hdel.1) hcl.1 hcl.2
        exact ⟨t', by simp only [scrk_sCut]; simpa only [scrk_sCut] using hlt, hcl', hn'⟩
      · have hcsu' : SatClS (S ++ sub a) u :=
          ⟨hcsu.1, (noCopyAll_append_iff u).mpr
            ⟨hcsu.2, fun b hb => (hcob b hb).1⟩⟩
        obtain ⟨u', hlt, hcu'⟩ := ihu (S ++ sub a) hcsu' hpu
        refine ⟨SDer.sCut hc u' v, ?_, ?_⟩
        · rw [scrk_sCut hc, scrk_sCut hc]; omega
        · rw [satClS_cut_iff hc u' v]
          refine ⟨fun b hb => ⟨?_, (hcob b hb).2⟩, ?_, hcsv⟩
          · exact ((noCopyAll_append_iff u').mp hcu'.2).2 b hb
          · exact ⟨hcu'.1,
              noCopyAll_of_imp u' (fun x hx => List.mem_append_left _ hx) hcu'.2⟩
      · have hcsv' : SatClS (S ++ sub a) v :=
          ⟨hcsv.1, (noCopyAll_append_iff v).mpr
            ⟨hcsv.2, fun b hb => (hcob b hb).2⟩⟩
        obtain ⟨v', hlt, hcv'⟩ := ihv (S ++ sub a) hcsv' hpv
        refine ⟨SDer.sCut hc u v', ?_, ?_⟩
        · rw [scrk_sCut hc, scrk_sCut hc]; omega
        · rw [satClS_cut_iff hc u v']
          refine ⟨fun b hb => ⟨(hcob b hb).1, ?_⟩, hcsu, ?_⟩
          · exact ((noCopyAll_append_iff v').mp hcv'.2).2 b hb
          · exact ⟨hcv'.1,
              noCopyAll_of_imp v' (fun x hx => List.mem_append_left _ hx) hcv'.2⟩

/-- **The deep-use deletion descent.**  A `SatCl` derivation carrying the
component `S` and containing a deletable deep cut has a same-conclusion reduct of
no larger cut rank that still carries `SatCl` and `S`.  Nothing is commuted, so
no tail is conjured. -/
theorem erase_first_deep {Γ Δ : List Formula} (t : SDer true Γ Δ) {S : List Formula}
    (hcl : SatCl t) (hn : NoCopyAll S t) (hpc : HasDeepCut t) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk t ∧ SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨t', hlt, hc'⟩ := eraseDeep_aux t S ⟨hcl, hn⟩ hpc
  exact ⟨t', hlt, hc'.1, hc'.2⟩

/-- The root shape of the descent: at a cut node whose left premise is deletable
and not root-essential in the cut formula, `HasDeepCut` holds by the first
disjunct of its cut clause. -/
theorem erase_first_deep_at_cut {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    {S : List Formula} (hcl : SatCl (SDer.sCut hc u v))
    (hn : NoCopyAll S (SDer.sCut hc u v)) (hdel : RectLeft a u)
    (hroot : ¬ UsesRoot a u) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sCut hc u v) ∧ SatCl t' ∧
      NoCopyAll S t' :=
  erase_first_deep (SDer.sCut hc u v) hcl hn (Or.inl ⟨hroot, hdel⟩)

/-- The deep-use reading of the left matrix: a root cut whose formula is used but
not at the root of the left premise, and whose left matrix is deletable, is
deleted at the cut's own conclusion. -/
theorem deep_cut_left_elim_of_deep {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectLeft a L) (hdeep : DeepUse a L)
    (hcl : SatCl (SDer.sCut rfl L R)) (hn : NoCopyAll S (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sCut rfl L R) ∧ SatCl t' ∧
      NoCopyAll S t' :=
  deep_cut_left_elim L R hdel hdeep.2 hcl hn

/-- The deep-use reading of the right matrix. -/
theorem deep_cut_right_elim_of_deep {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectRight a R) (hdeep : DeepUse a R)
    (hcl : SatCl (SDer.sCut rfl L R)) (hn : NoCopyAll S (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sCut rfl L R) ∧ SatCl t' ∧
      NoCopyAll S t' :=
  deep_cut_right_elim L R hdel hdeep.2 hcl hn

/-! ## 6. The passive descent is a fragment

Passivity (`¬ Uses a`) is exactly the erasure condition that the copying rows of
the case matrix demand, so every passive cut is a deletable deep cut.  The
deep-use descent therefore *contains* the passive descent of
`GbMDLNonRoot.erasePassive_aux`. -/

/-- A derivation in which the cut formula is passive satisfies the left case
matrix: passivity is precisely the condition the copying rows demand, and the
other rows are `True`. -/
theorem rectLeft_of_notUses {a : Formula} :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), ¬ Uses a t → RectLeft a t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro _; simp only [RectLeft]
  | botL hb => intro _; simp only [RectLeft]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro h
      simp only [RectLeft]
      exact ⟨fun h1 => h (Or.inr (Or.inl h1)), fun h2 => h (Or.inr (Or.inr h2))⟩
  | sImpR hm hsub s ih => intro _; simp only [RectLeft]
  | sFour hm hsub s ih => intro _; simp only [RectLeft]
  | sT hm hsub s ih =>
      intro h
      simp only [RectLeft]
      exact fun hs => h (Or.inr hs)
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => intro _; simp only [RectLeft]
  | sD1 h1 hsub s ih => intro _; simp only [RectLeft]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => intro _; simp only [RectLeft]
  | sCut hc u v ihu ihv =>
      intro h
      simp only [RectLeft]
      exact ⟨fun hu => h (Or.inl hu), fun hv => h (Or.inr hv)⟩

/-- The dual of `rectLeft_of_notUses`. -/
theorem rectRight_of_notUses {a : Formula} :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), ¬ Uses a t → RectRight a t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro _; simp only [RectRight]
  | botL hb => intro _; simp only [RectRight]
  | sImpL hm hsub s1 s2 ih1 ih2 => intro _; simp only [RectRight]
  | sImpR hm hsub s ih =>
      intro h
      simp only [RectRight]
      exact fun hs => h (Or.inr hs)
  | sFour hm hsub s ih => intro _; simp only [RectRight]
  | sT hm hsub s ih => intro _; simp only [RectRight]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => intro _; simp only [RectRight]
  | sD1 h1 hsub s ih => intro _; simp only [RectRight]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 => intro _; simp only [RectRight]
  | sCut hc u v ihu ihv =>
      intro h
      simp only [RectRight]
      exact ⟨fun hu => h (Or.inl hu), fun hv => h (Or.inr hv)⟩

/-- Passivity rules out a root use: the root part of `Uses` is a disjunct of it. -/
theorem not_usesRoot_of_notUses {Γ Δ : List Formula} {a : Formula} {t : SDer true Γ Δ}
    (h : ¬ Uses a t) : ¬ UsesRoot a t :=
  fun hr => h ((uses_iff_root_or_below t).mpr (Or.inl hr))

/-- **The deep-cut search contains the passive-cut search.**  Every derivation with
a passive cut (`GbMDLNonRoot.HasPassiveCut`) has a deletable deep cut, so
`eraseDeep_aux` subsumes the passive descent. -/
theorem hasDeepCut_of_hasPassiveCut :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), HasPassiveCut t → HasDeepCut t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro h; simp only [HasPassiveCut] at h
  | botL hb => intro h; simp only [HasPassiveCut] at h
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro h
      rcases h with h | h
      · exact Or.inl (ih1 h)
      · exact Or.inr (ih2 h)
  | sImpR hm hsub s ih => intro h; exact ih h
  | sFour hm hsub s ih => intro h; exact ih h
  | sT hm hsub s ih => intro h; exact ih h
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h
      rcases h with h | h | h
      · exact Or.inl (ih1 h)
      · exact Or.inr (Or.inl (ih2 h))
      · exact Or.inr (Or.inr (ih3 h))
  | sD1 h1 hsub s ih => intro h; exact ih h
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h
      rcases h with h | h | h
      · exact Or.inl (ih1 h)
      · exact Or.inr (Or.inl (ih2 h))
      · exact Or.inr (Or.inr (ih3 h))
  | sCut hc u v ihu ihv =>
      intro h
      rcases h with h | h | h | h
      · exact Or.inl ⟨not_usesRoot_of_notUses h, rectLeft_of_notUses u h⟩
      · exact Or.inr (Or.inl ⟨not_usesRoot_of_notUses h, rectRight_of_notUses v h⟩)
      · exact Or.inr (Or.inr (Or.inl (ihu h)))
      · exact Or.inr (Or.inr (Or.inr (ihv h)))

/-- **The passive descent as an instance of the deep-use descent**:
`GbMDLNonRoot.erase_first_passive`'s statement, derived from `erase_first_deep`. -/
theorem erase_first_passive_of_deep {Γ Δ : List Formula} (t : SDer true Γ Δ)
    {S : List Formula} (hcl : SatCl t) (hn : NoCopyAll S t) (hpc : HasPassiveCut t) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk t ∧ SatCl t' ∧ NoCopyAll S t' :=
  erase_first_deep t hcl hn (hasDeepCut_of_hasPassiveCut t hpc)
