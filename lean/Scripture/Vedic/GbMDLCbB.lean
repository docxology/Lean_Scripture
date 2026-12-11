import Scripture.Vedic.GbMDLNestedCut
import Scripture.Vedic.GbMDLInput

/-!
# Layer 3 — GbMDL: the component-carrying rank step at the `c = b` position

`GbMDLNestedCut` isolates `SatClSStep` (the rank step at the two-component
invariant `SatClS S = SatCl ∧ NoCopyAll S`) as the exact gap to syntactic cut
elimination, and kernel-checks the obstruction at the `c = b` position: at the
nested shape the new cut on `b` demands `NoCopyAll (sub b)` of the sibling
premise, `SatCl` does not supply it (`nested_canonical_reduct_not_satCl`,
`satCl_not_satClS`), the conclusion-side escape is impossible
(`nested_ctx_obstruction`), and the standard `permuteR_sImpR` commutation re-fires
`→R` with tail `(b :: Δ₁) ++ S` and violates the component for every inner reduct
(`permuteR_sImpR_nested_leak`).

This module studies the two routes named in that frontier and reduces both to a
single mechanism, then delivers the mechanism, the closure of the position it can
close, and the residual in named, kernel-checked form.

## Route (a): innermost-first strong induction on the cut rank

The plan is to eliminate the premise-internal cuts (rank `< rank a`) before
commuting the top cut, so that pass 2 sees cut-free premises and no inner cut has
to be commuted.  Two kernel facts, both proved here, describe what this buys:

* the merge-based shapes (`SDer.merge`, `nestedLReduct`, `nestedRReduct`, and the
  principal clashes) never conjure an explicit tail: `NoCopyAll` of a merged cut
  is exactly `NoCopyAll` of its two premises (`noCopyAll_merge_iff`), so the
  *retained*-cut pass is component-transparent.  The two nested merge shapes are
  therefore closed unconditionally under the trace component (`nestedL_trace_closed`,
  `nestedR_trace_closed`);
* the commutation shapes are **not**: every commutation re-fires a rule whose
  explicit tail is built from the *other* premise's conclusion context
  (`T ++ Γ₂` for the left-premise family, `boxes Γ₂` for the right-premise
  obligation family, `(b :: Δ₁) ++ S₀` for `permuteR_sImpR`).  The rule-tail laws
  of §2 turn this into a kernel obstruction for *every* component list: §3
  contains the general form for the `→R` re-firing and §5 for the left-premise
  and obligation re-firings.  Pass 1 of route (a) must carry the component
  through exactly these commutations — applied to the inner cuts — so the
  restructuring renames the obstruction rather than removing it.  What *is*
  gained is that at the nested position the sibling component is always the
  subformula closure of an *inner* cut formula, i.e. always inside the
  derivation's trace: §3 proves the **supply** theorem
  (`nestedL_sibling_component`, `nestedR_sibling_component`).

## Route (b): a position-sensitive (ranked) invariant

A ranked component must tolerate two different kinds of tail occurrence at the
`c = b` position: (i) the inner cut formula `b` itself, which occurs in the
re-fired tail and is *bound for a lower-rank cut* — exactly what the trace
component tolerates, since `b` is a cut formula of the derivation and `sub b` is
part of its trace; and (ii) the arbitrary formulas of `Δ₁` (resp. `Γ₂`), which are
conjured by the same re-firings and are **not** bound for any cut.  §5's
`permuteL_sImpL_tail_leak` is the kernel witness that no rank filter can tolerate
(ii): the conjured part of the tail is the other premise's whole left context.
Hence a ranked invariant closes the nested position (which is what this module
delivers) but not the conjuring positions, unless it also carries a
conclusion-side condition; and the only conclusion-side condition strong enough
(`SeqAvoid S`) is false at every cut head (`nested_ctx_obstruction`).

## What is proved

### §1. The cut trace

* `cutForms` — the cut formulas of a derivation, with multiplicity, with
  `@[simp]` recursion equations (`cutForms_ax`, `cutForms_botL`, `cutForms_sCut`).
* `cutSubs` — the union of `sub d` over the cut formulas, i.e. the subformula
  closure of the trace, with `cutSubs_ax`, `cutSubs_botL`, `cutSubs_sCut`.
* `mem_cutSubs_iff` — membership in the trace closure via a cut formula;
  `mem_cutSubs_sCut` — the `sCut` membership case; `mem_cutForms_inner_supply` —
  the inner cut formula of a nested cut occurs in the trace.
* `TraceOK S t` — the certificate that `S` contains the subformula closure of
  every cut formula of `t`; `traceOK_of_le`, `cutSubs_subset_of_trace`,
  `noCopyAll_of_imp` (antitonicity of `NoCopyAll` in the component list).

### §2. The rule-tail laws

`tail_avoids_sImpL`, `tail_avoids_sImpR`, `tail_avoids_sFour`, `tail_avoids_sT`,
`tail_avoids_sMon`, `tail_avoids_sD1`, `tail_avoids_sD2` read
`NoCopyAll A (rule node)` as "the node's explicit tail avoids `A`"; the negated
forms `not_noCopyAll_of_tail_*` are the obstruction kit.  `noCopyAll_sImpR_iff`
(§7) is the list-lifted two-sided clause.

### §3. The `c = b` position

* `nestedL_sibling_component` / `nestedR_sibling_component` — **the missing
  component is supplied** by the trace certificate: the sibling closure demanded
  by the new cut on `b` follows from `NoCopyAll S` once `S` contains the trace.
* `nestedL_mem_b_of_trace` — the certificate forces `b ∈ S`, so the leak cannot
  be avoided by choosing a component list that omits `b`.
* `permuteR_sImpR_tail_leak` — the general-component form of the leak: the
  re-fired `→R` has tail `(b :: Δ₁) ++ S₀`, hence no component containing `b` is
  carried, whatever the inner reduct is.
* `cb_position_dilemma` — the three kernel facts together: the sibling component
  holds, `b ∈ S`, and `SeqAvoid S Γ₁ (a :: b :: Δ₁)` is impossible.

### §4. The nested merge shapes are closed

* `nestedL_trace_closed` / `nestedR_trace_closed` — for a derivation whose top cut
  is on `a` and which contains a nested cut on `b`, the canonical merge reduct
  (`GbMDLNestedCut.nestedLReduct` / `nestedRReduct`) is `SatCl` *and* carries the
  whole component `S`, from the single hypothesis `SatCl t ∧ NoCopyAll S t ∧
  TraceOK S t`.  Every input the new cut on `b` consumes is accounted for: the
  parent-side `sub a` from `SatCl`, the inner-side `sub b` from `SatCl` of the
  inner cut, and the sibling `sub b` of `R` (resp. `L`) from the certificate.

### §5. The conjuring shapes are not component-transparent

`permuteL_sImpL_tail_leak`, `permuteL_sT_tail_leak`,
`permuteR_sFour_tail_leak` — the left-premise re-firings conjure `T ++ Γ₂` and the
obligation re-firings conjure `boxes Γ₂`; a component meeting the conjured part is
lost.  With §3 this covers the three classes of conjuring commutations.

### §6. The trace-certified fragment of the rank step

* `SatClStepTrace` — the step for derivations carrying the component *and* its
  certificate, with the certificate preserved on the reduct; `satClStepTrace_zero`
  is its rank-zero instance (the derivation is its own reduct);
  `satClStepTrace_content_of_satClSStep` shows that `SatClSStep` yields the
  fragment step without the reduct-side certificate, so the fragment is a genuine
  weakening of the open target.
* `gderiv_of_satClStepTrace` — **the fragment endgame**: iterating the step down
  to cut rank zero and applying `sder_crk_zero` produces a cut-free `GbMDL`
  derivation of every trace-certified `SatCl` derivation.  Fully syntactic.

### §7. The residual, named and mechanized

* `noCopyAll_sImpR_iff` — the list-lifted `→R` clause.
* `ImpRSplice S k` — the residual as originally stated: a reduct of the cut on
  `a` between `L : Γ₁ ⊢ a :: Δ₁` and the `→R` premise `Q : x :: a :: Γ₂ ⊢ y :: S₀`
  whose right context `y :: Δ₁'` satisfies `Δ₁' ⊆ Δ₁ ++ Δ₂` (what the re-fired
  `→R` needs) and `Δ₁' ∩ S = ∅` (what the component needs), at cut rank `≤ k`.
  **Refuted in v0.2.20** (`GbMDLImpRSplice.impRSplice_false`); the corrected,
  sufficient form is `GbMDLImpRSplice.ImpRSpliceGen`.
* `permuteR_sImpR_step_of_splice` — the splice discharges the `→R` shape: the
  re-fired `→R` carries `SatCl` and `NoCopyAll S` at the required cut rank.  The
  standard commutation supplies the splice only at the fixed tail `Δ₁ ++ S₀`, and
  `permuteR_sImpR_tail_leak` shows that this fixed choice fails whenever the
  component meets `Δ₁`; whether a different reduct of the merged conclusion can
  carry the component is not decided here.

### §10. The leaf shapes of the step, unconditionally

`satClSStepAt_cut_left_ax`, `satClSStepAt_cut_left_botL`,
`satClSStepAt_cut_right_ax`, `satClSStepAt_cut_right_botL` — the four leaf clashes
of the rank step reduce to a leaf of the merged context, which has no explicit
tail and is `SatCl` for free; they carry **every** component list `S` with no
hypothesis at all, at the required rank bound.  These are the step's unconditional
base and the starting point of any assembly of `SatClStepTrace`.

### §11–§12. Erasure: the component-directed trim

* `SameExcept c Γ Γ'` — the narrowin relation: `Γ'` has the same members as `Γ` up
  to omitting occurrences of `c`; `sameExcept_refl`, `sameExcept_cons`,
  `mem_of_sameExcept`, `mem_boxes_of_sameExcept`.
* `Uses c t` — the *essential* occurrences of `c` in `t`: principals of rule
  instances (either context), initial and `⊥`-left witnesses, cut formulas.  The
  predicate over-approximates; only the negative direction is used.
* `erase_left_aux`, `erase_left` — **the erasure lemma**: if `c` is passive in
  `t : SDer true (c :: Γ) Δ` and never occurs in an explicit tail, then `t` is
  rebuilt over `Γ ⊣ Δ` with the **same cut rank**, `SatCl` preserved, and every
  `NoCopy` obligation of `t` preserved.  This is the component-directed trim, in
  the only form in which it is true.

### §13. The passive cut is eliminable outright

* `cut_elim_of_notUses_right` — if the right premise of a cut is passive in the cut
  formula, the cut is **deleted** (not commuted): the reduct is the erased premise,
  a derivation of the same conclusion at exactly the right premise's cut rank,
  still carrying `SatCl` and the whole component.  No explicit tail is created.
* `satClSStepAt_cut_of_notUses` — the step instance at such a root cut.

### §14. The generalized splice: its true scope and its soundness

* `splice_sImpR_of_passive` — **the `→R` splice, proved where it is true**: with the
  `→R` premise passive in the cut formula, the erasure gives the re-fired premise at
  the *same* right context `y :: S₀` (no right-context trim is needed), and the
  re-fired `→R` concludes the original sequent because `→R`'s conclusion contexts
  are parameters.  The reduct carries the component.
* `gderiv_of_trim`, `satClS_of_trim` — **soundness of the trim**: a derivation of a
  narrowed sequent yields a cut-free derivation (resp. a `SatClS` derivation) of the
  original by weakening; `SatClS` is invariant under weakening.

### §15–§16. The residual, and the dual erasure

* `erase_right_aux`, `erase_right` — the right-context erasure: only the right
  contexts narrow, every explicit tail stays literally unchanged, so the induction is
  the transpose of §12.
* `cut_elim_of_notUses_left`, `satClSStepAt_cut_of_notUses_left` — the passive cut is
  eliminable outright from the *left* premise as well.
* `EssentialRight a R`, `essentialRight_iff`, `cut_passive_or_essential` — the
  residual of the component-carrying step at a root cut: the cut formula is essential
  in *both* premises.  (This covers the principal cut and the case where the formula
  is used deeper inside a premise; see "What remains".)

### §8–§9. Endforms and the exact remaining state

* `satClStep_of_satClSStep`, `gderiv_cut_elimination_of_satClSStep`,
  `singleCut_of_satClSStep_and_inputSatCl`,
  `inputTransfer_of_satClSStep_and_inputSatCl`,
  `gderiv_of_satClSStep_and_inputSatCl`,
  `gderiv_of_satClSStep_and_inputSatClDer` — the composed endforms restated at
  this module's interface, so that a future `SatClSStep` proof drops in.
* §9 states the remaining obligation in build order.

## What remains, exactly

1. **Descent into non-root cuts.**  §13–§16 eliminate a root cut outright whenever
   the cut formula is passive in one of the premises.  The step must also handle cuts
   below the root; the descent is a size induction whose rebuilds are
   tail-transparent: a re-fired rule keeps its explicit tail verbatim, so
   `NoCopyAll` of the rebuilt node is exactly the conjunction of its premises'
   components, and the cut obligation that a rebuilt `sCut` node needs is supplied by
   running the induction hypothesis at the component list `S ++ sub a` (which is
   available because `SatCl` at the parent cut already yields `NoCopyAll (sub a)` of
   both premises).  This part is bookkeeping; it is not mechanized here.
2. **The essential case.**  When `a` is essential in both premises the erasures do
   not apply.  Two sub-cases remain:
   * `a` is the principal of a premise's *last* rule — the **principal cut**.  Its
     reductions (`GbMDLCutElim.impImp_reduce`, `GbMDLSatVariant.sfour_st_clash`,
     `smon_mon_clash`, `smon_d1_clash`, `smon_d2_clash_*`) are merge-based: the
     reducts are built from `SDer.merge` and `SDer.congr`/`SDer.mono`, so
     `NoCopyAll` passes through by `noCopyAll_merge_iff`/`noCopyAll_congr_iff`/
     `noCopyAll_mono_iff`, and `SatCl` for those reducts is the §5 content of
     `GbMDLSatStep`.  What is missing is the component bookkeeping for those five
     clashes.
   * `a` is used strictly *inside* a premise — the cut must be commuted down to the
     use.  On the right-premise side the commutations except `permuteR_sImpR` keep or
     shrink the tail (`mem_of_sub_cons_of_not_mem`, `boxes_subset_drop`), and
     `permuteR_sCut` is merge-based; `permuteR_sImpR` is the one shape that conjures
     `Δ₁ ++ S₀` (`permuteR_sImpR_tail_leak`).  On the left-premise side the
     commutations conjure `T ++ Γ₂` / `boxes Γ₂`
     (`permuteL_sImpL_tail_leak`, `permuteL_sT_tail_leak`,
     `permuteR_sFour_tail_leak`), so this sub-case still meets the §5 obstruction.
3. **Assembly.**  §8 composes the step with `GbMDLInput`; no further work is needed
   there once the step is available.

What has changed relative to the module's first version: the residual is no longer
"every commutation shape".  The passive shapes are now **theorems** — the cut is
deleted, not commuted, so no tail is conjured and the `c = b` leak cannot arise
(`cut_elim_of_notUses_right`, `cut_elim_of_notUses_left`); the `→R` splice is proved
in its true scope (`splice_sImpR_of_passive`) with its soundness
(`gderiv_of_trim`, `satClS_of_trim`); and the remaining case is named
(`EssentialRight`, `cut_passive_or_essential`): the cut formula is essential in both
premises, split into the principal clash (merge-based, component-transparent) and the
commutation down to a deep use (the §5 conjuring shapes).

Axiom profile: every declaration uses only `[propext, Quot.sound]` (`#print
axioms`).  No `sorry`/`admit`/`axiom`/`native_decide`.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLCbB

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInput

/-! ## 1. The cut-formula trace of a derivation -/

/-- The cut formulas occurring in a derivation, with multiplicity. -/
def cutForms : {Γ Δ : List Formula} → SDer true Γ Δ → List Formula
  | _, _, .ax _ _ => []
  | _, _, .botL _ => []
  | _, _, .sImpL _ _ s1 s2 => cutForms s1 ++ cutForms s2
  | _, _, .sImpR _ _ s => cutForms s
  | _, _, .sFour _ _ s => cutForms s
  | _, _, .sT _ _ s => cutForms s
  | _, _, .sMon _ _ _ s1 s2 s3 => cutForms s1 ++ (cutForms s2 ++ cutForms s3)
  | _, _, .sD1 _ _ s => cutForms s
  | _, _, .sD2 _ _ _ s1 s2 s3 => cutForms s1 ++ (cutForms s2 ++ cutForms s3)
  | _, _, @SDer.sCut _ _ _ a _ s1 s2 => a :: (cutForms s1 ++ cutForms s2)

/-- The subformula closure of the cut-formula trace: the union of `sub d` over
every cut formula `d` of the derivation.  This is the *uniform* component list
that supplies the sibling closure at every nested cut, including the `c = b`
position. -/
def cutSubs : {Γ Δ : List Formula} → SDer true Γ Δ → List Formula
  | _, _, .ax _ _ => []
  | _, _, .botL _ => []
  | _, _, .sImpL _ _ s1 s2 => cutSubs s1 ++ cutSubs s2
  | _, _, .sImpR _ _ s => cutSubs s
  | _, _, .sFour _ _ s => cutSubs s
  | _, _, .sT _ _ s => cutSubs s
  | _, _, .sMon _ _ _ s1 s2 s3 => cutSubs s1 ++ (cutSubs s2 ++ cutSubs s3)
  | _, _, .sD1 _ _ s => cutSubs s
  | _, _, .sD2 _ _ _ s1 s2 s3 => cutSubs s1 ++ (cutSubs s2 ++ cutSubs s3)
  | _, _, @SDer.sCut _ _ _ a _ s1 s2 => sub a ++ (cutSubs s1 ++ cutSubs s2)

@[simp] theorem cutForms_ax {Γ Δ : List Formula} {p : Nat}
    {h1 : Formula.atom p ∈ Γ} {h2 : Formula.atom p ∈ Δ} :
    cutForms (SDer.ax h1 h2 : SDer true Γ Δ) = [] := rfl

@[simp] theorem cutForms_botL {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} :
    cutForms (SDer.botL hb : SDer true Γ Δ) = [] := rfl

@[simp] theorem cutSubs_ax {Γ Δ : List Formula} {p : Nat}
    {h1 : Formula.atom p ∈ Γ} {h2 : Formula.atom p ∈ Δ} :
    cutSubs (SDer.ax h1 h2 : SDer true Γ Δ) = [] := rfl

@[simp] theorem cutSubs_botL {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} :
    cutSubs (SDer.botL hb : SDer true Γ Δ) = [] := rfl

@[simp] theorem cutForms_sCut {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) {s1 : SDer true Γ (a :: Δ)} {s2 : SDer true (a :: Γ) Δ} :
    cutForms (SDer.sCut hc s1 s2) = a :: (cutForms s1 ++ cutForms s2) := rfl

@[simp] theorem cutSubs_sCut {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) {s1 : SDer true Γ (a :: Δ)} {s2 : SDer true (a :: Γ) Δ} :
    cutSubs (SDer.sCut hc s1 s2) = sub a ++ (cutSubs s1 ++ cutSubs s2) := rfl

/-- Membership in the trace closure, in terms of the cut formulas. -/
theorem mem_cutSubs_iff : ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (x : Formula), (x ∈ cutSubs t ↔ ∃ d ∈ cutForms t, x ∈ sub d) := by
  intro Γ Δ t
  induction t with
  | ax h1 h2 => intro x; simp
  | botL hb => intro x; simp
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro x
      simp only [cutSubs, cutForms, List.mem_append]
      constructor
      · rintro (h | h)
        · obtain ⟨d, hd, hxd⟩ := ih1 x |>.mp h
          exact ⟨d, Or.inl hd, hxd⟩
        · obtain ⟨d, hd, hxd⟩ := ih2 x |>.mp h
          exact ⟨d, Or.inr hd, hxd⟩
      · rintro ⟨d, hd | hd, hxd⟩
        · exact Or.inl ((ih1 x).mpr ⟨d, hd, hxd⟩)
        · exact Or.inr ((ih2 x).mpr ⟨d, hd, hxd⟩)
  | sImpR hm hsub s ih =>
      intro x
      simp only [cutSubs, cutForms]
      exact ih x
  | sFour hm hsub s ih =>
      intro x
      simp only [cutSubs, cutForms]
      exact ih x
  | sT hm hsub s ih =>
      intro x
      simp only [cutSubs, cutForms]
      exact ih x
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro x
      simp only [cutSubs, cutForms, List.mem_append]
      constructor
      · rintro (h | h | h)
        · obtain ⟨d, hd, hxd⟩ := (ih1 x).mp h
          exact ⟨d, Or.inl hd, hxd⟩
        · obtain ⟨d, hd, hxd⟩ := (ih2 x).mp h
          exact ⟨d, Or.inr (Or.inl hd), hxd⟩
        · obtain ⟨d, hd, hxd⟩ := (ih3 x).mp h
          exact ⟨d, Or.inr (Or.inr hd), hxd⟩
      · rintro ⟨d, hd | hd | hd, hxd⟩
        · exact Or.inl ((ih1 x).mpr ⟨d, hd, hxd⟩)
        · exact Or.inr (Or.inl ((ih2 x).mpr ⟨d, hd, hxd⟩))
        · exact Or.inr (Or.inr ((ih3 x).mpr ⟨d, hd, hxd⟩))
  | sD1 h1 hsub s ih =>
      intro x
      simp only [cutSubs, cutForms]
      exact ih x
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro x
      simp only [cutSubs, cutForms, List.mem_append]
      constructor
      · rintro (h | h | h)
        · obtain ⟨d, hd, hxd⟩ := (ih1 x).mp h
          exact ⟨d, Or.inl hd, hxd⟩
        · obtain ⟨d, hd, hxd⟩ := (ih2 x).mp h
          exact ⟨d, Or.inr (Or.inl hd), hxd⟩
        · obtain ⟨d, hd, hxd⟩ := (ih3 x).mp h
          exact ⟨d, Or.inr (Or.inr hd), hxd⟩
      · rintro ⟨d, hd | hd | hd, hxd⟩
        · exact Or.inl ((ih1 x).mpr ⟨d, hd, hxd⟩)
        · exact Or.inr (Or.inl ((ih2 x).mpr ⟨d, hd, hxd⟩))
        · exact Or.inr (Or.inr ((ih3 x).mpr ⟨d, hd, hxd⟩))
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i a
      intro x
      simp only [cutSubs_sCut, cutForms_sCut, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | h | h)
        · exact ⟨a, Or.inl rfl, h⟩
        · obtain ⟨d, hd, hxd⟩ := (ih1 x).mp h
          exact ⟨d, Or.inr (Or.inl hd), hxd⟩
        · obtain ⟨d, hd, hxd⟩ := (ih2 x).mp h
          exact ⟨d, Or.inr (Or.inr hd), hxd⟩
      · rintro ⟨d, rfl | hd | hd, hxd⟩
        · exact Or.inl hxd
        · exact Or.inr (Or.inl ((ih1 x).mpr ⟨d, hd, hxd⟩))
        · exact Or.inr (Or.inr ((ih2 x).mpr ⟨d, hd, hxd⟩))

/-- The trace certificate: the component list `S` contains the whole subformula
closure of every cut formula of `t`.  This is exactly the hypothesis under which
the sibling closure demanded at a nested cut is *supplied* rather than assumed. -/
def TraceOK (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ) : Prop :=
  ∀ d ∈ cutForms t, ∀ x ∈ sub d, x ∈ S

theorem traceOK_of_le {S T : List Formula} {Γ Δ : List Formula} {t : SDer true Γ Δ}
    (h : TraceOK S t) (hST : ∀ x ∈ S, x ∈ T) : TraceOK T t :=
  fun d hd x hx => hST x (h d hd x hx)

/-- Under the trace certificate, `NoCopyAll` at `S` gives `NoCopyAll` at the whole
trace closure. -/
theorem cutSubs_subset_of_trace {S : List Formula} {Γ Δ : List Formula}
    {t : SDer true Γ Δ} (htr : TraceOK S t) : ∀ x ∈ cutSubs t, x ∈ S :=
  fun x hx => by
    obtain ⟨d, hd, hxd⟩ := (mem_cutSubs_iff t x).mp hx
    exact htr d hd x hxd

/-- `NoCopyAll` is antitone in the component list. -/
theorem noCopyAll_of_imp {S T : List Formula} {c : Bool} {Γ Δ : List Formula}
    (t : SDer c Γ Δ) (hST : ∀ x ∈ S, x ∈ T) (h : NoCopyAll T t) : NoCopyAll S t :=
  fun a ha => h a (hST a ha)

/-- The `sCut` equation for `cutSubs`, in membership form. -/
theorem mem_cutSubs_sCut {Γ Δ : List Formula} {a x : Formula}
    (hc : (true : Bool) = true) {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} :
    (x ∈ cutSubs (SDer.sCut hc u v) ↔ x ∈ sub a ∨ x ∈ cutSubs u ∨ x ∈ cutSubs v) := by
  rw [cutSubs_sCut]
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · exact Or.inl h
    · rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  · intro h
    rcases h with h | h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)

/-- Every cut formula of a derivation occurs in its trace. -/
theorem mem_cutForms_inner_supply {Γ Δ : List Formula} {a b : Formula}
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) :
    b ∈ cutForms (SDer.sCut rfl (SDer.sCut rfl u v) R) := by
  rw [cutForms_sCut]
  exact List.mem_cons_of_mem a (List.mem_append_left _ (List.mem_cons_self))


/-! ## 2. The rule-tail laws: `NoCopyAll` forces the component out of every
explicit tail

`NoCopyAll A t` is exactly the statement that the derivation's explicit tails
avoid `A`; the lemmas below read that off at each rule node.  They are what turns
every *conjuring* commutation (a commutation whose re-fired rule takes a tail
built from the other premise's conclusion context) into a kernel obstruction. -/

theorem tail_avoids_sImpL {c : Bool} {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {A : List Formula} {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ}
    (h : NoCopyAll A (SDer.sImpL hm hsub s1 s2)) : ∀ z ∈ A, z ∉ Γ₁ := by
  intro z hz
  have h1 : NoCopy z (SDer.sImpL hm hsub s1 s2) := h z hz
  simp only [NoCopy] at h1
  exact h1.1

theorem tail_avoids_sImpR {c : Bool} {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {A : List Formula} {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)}
    (h : NoCopyAll A (SDer.sImpR hm hsub s)) : ∀ z ∈ A, z ∉ Δ₁ := by
  intro z hz
  have h1 : NoCopy z (SDer.sImpR hm hsub s) := h z hz
  simp only [NoCopy] at h1
  exact h1.1

theorem tail_avoids_sFour {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {A : List Formula} {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c Γ₁ [b]} (h : NoCopyAll A (SDer.sFour hm hsub s)) :
    ∀ z ∈ A, z ∉ Γ₁ := by
  intro z hz
  have h1 : NoCopy z (SDer.sFour hm hsub s) := h z hz
  simp only [NoCopy] at h1
  exact h1.1

theorem tail_avoids_sT {c : Bool} {Γ Δ Γ₁ : List Formula} {b : Formula}
    {A : List Formula} {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ} (h : NoCopyAll A (SDer.sT hm hsub s)) :
    ∀ z ∈ A, z ∉ Γ₁ := by
  intro z hz
  have h1 : NoCopy z (SDer.sT hm hsub s) := h z hz
  simp only [NoCopy] at h1
  exact h1.1

theorem tail_avoids_sMon {c : Bool} {Γ Δ Γ₁ : List Formula}
    {φ ψ θ χ : Formula} {A : List Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]}
    (h : NoCopyAll A (SDer.sMon h1 h2 hsub s1 s2 s3)) : ∀ z ∈ A, z ∉ Γ₁ := by
  intro z hz
  have h' : NoCopy z (SDer.sMon h1 h2 hsub s1 s2 s3) := h z hz
  simp only [NoCopy] at h'
  exact h'.1

theorem tail_avoids_sD1 {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {A : List Formula} {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []} (h : NoCopyAll A (SDer.sD1 (Δ := Δ) h1 hsub s)) :
    ∀ z ∈ A, z ∉ Γ₁ := by
  intro z hz
  have h1' : NoCopy z (SDer.sD1 (Δ := Δ) h1 hsub s) := h z hz
  simp only [NoCopy] at h1'
  exact h1'.1

theorem tail_avoids_sD2 {c : Bool} {Γ Δ Γ₁ : List Formula}
    {φ ψ θ χ : Formula} {A : List Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]}
    (h : NoCopyAll A (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3)) :
    ∀ z ∈ A, z ∉ Γ₁ := by
  intro z hz
  have h' : NoCopy z (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) := h z hz
  simp only [NoCopy] at h'
  exact h'.1

/-- A node whose explicit tail carries a component formula does not satisfy the
component. -/
theorem not_noCopyAll_of_tail_sImpL {c : Bool} {Γ Δ Γ₁ : List Formula} {x y z : Formula}
    {A : List Formula} {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer c Γ₁ (x :: Δ)} {s2 : SDer c (y :: Γ₁) Δ}
    (hzA : z ∈ A) (hzt : z ∈ Γ₁) : ¬ NoCopyAll A (SDer.sImpL hm hsub s1 s2) :=
  fun h => tail_avoids_sImpL h z hzA hzt

theorem not_noCopyAll_of_tail_sImpR {c : Bool} {Γ Δ Δ₁ : List Formula} {x y z : Formula}
    {A : List Formula} {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer c (x :: Γ) (y :: Δ₁)}
    (hzA : z ∈ A) (hzt : z ∈ Δ₁) : ¬ NoCopyAll A (SDer.sImpR hm hsub s) :=
  fun h => tail_avoids_sImpR h z hzA hzt

theorem not_noCopyAll_of_tail_sFour {c : Bool} {Γ Δ Γ₁ : List Formula} {b z : Formula}
    {A : List Formula} {hm : Formula.box b ∈ Δ} {hsub : ∀ w ∈ Γ₁, w ∈ boxes Γ}
    {s : SDer c Γ₁ [b]}
    (hzA : z ∈ A) (hzt : z ∈ Γ₁) : ¬ NoCopyAll A (SDer.sFour hm hsub s) :=
  fun h => tail_avoids_sFour h z hzA hzt

theorem not_noCopyAll_of_tail_sT {c : Bool} {Γ Δ Γ₁ : List Formula} {b z : Formula}
    {A : List Formula} {hm : Formula.box b ∈ Γ} {hsub : ∀ w ∈ Γ₁, w ∈ Γ}
    {s : SDer c (b :: Γ₁) Δ}
    (hzA : z ∈ A) (hzt : z ∈ Γ₁) : ¬ NoCopyAll A (SDer.sT hm hsub s) :=
  fun h => tail_avoids_sT h z hzA hzt

theorem not_noCopyAll_of_tail_sMon {c : Bool} {Γ Δ Γ₁ : List Formula}
    {φ ψ θ χ z : Formula} {A : List Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ w ∈ Γ₁, w ∈ boxes Γ}
    {s1 : SDer c (φ :: Γ₁) [θ]} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]}
    (hzA : z ∈ A) (hzt : z ∈ Γ₁) : ¬ NoCopyAll A (SDer.sMon h1 h2 hsub s1 s2 s3) :=
  fun h => tail_avoids_sMon h z hzA hzt

theorem not_noCopyAll_of_tail_sD1 {c : Bool} {Γ Δ Γ₁ : List Formula} {φ ψ z : Formula}
    {A : List Formula} {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ w ∈ Γ₁, w ∈ boxes Γ}
    {s : SDer c (φ :: Γ₁) []}
    (hzA : z ∈ A) (hzt : z ∈ Γ₁) :
    ¬ NoCopyAll A (SDer.sD1 (Δ := Δ) h1 hsub s) :=
  fun h => tail_avoids_sD1 h z hzA hzt

theorem not_noCopyAll_of_tail_sD2 {c : Bool} {Γ Δ Γ₁ : List Formula}
    {φ ψ θ χ z : Formula} {A : List Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ w ∈ Γ₁, w ∈ boxes Γ}
    {s1 : SDer c (φ :: θ :: Γ₁) []} {s2 : SDer c (ψ :: Γ₁) [χ]}
    {s3 : SDer c (χ :: Γ₁) [ψ]}
    (hzA : z ∈ A) (hzt : z ∈ Γ₁) :
    ¬ NoCopyAll A (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) :=
  fun h => tail_avoids_sD2 h z hzA hzt

/-! ## 3. The `c = b` position: the component is supplied, the tail is the leak -/

/-- **The sibling component is supplied by the trace certificate.**  In the
left-nested shape the new cut on `b` needs `NoCopyAll (sub b)` of the sibling
`R`.  Nothing in `SatCl` provides it, but `b` is a cut formula of the derivation,
so the trace certificate makes `sub b ⊆ S` and the component at `S` supplies
it. -/
theorem nestedL_sibling_component {Γ₁ Δ₁ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₁) Δ₁) {S : List Formula}
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sCut rfl u v) R))
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut rfl u v) R)) :
    NoCopyAll (sub b) R :=
  noCopyAll_of_imp R (htr b (mem_cutForms_inner_supply u v R))
    ((noCopyAll_cut_iff rfl (SDer.sCut rfl u v) R).mp hn).2

/-- The trace certificate forces the inner cut formula into the component list at
the nested position. -/
theorem nestedL_mem_b_of_trace {Γ₁ Δ₁ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₁) Δ₁) {S : List Formula}
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut rfl u v) R)) : b ∈ S :=
  htr b (mem_cutForms_inner_supply u v R) b (self_mem_sub b)

/-- **The `permuteR_sImpR` leak, in general component form.**  When the
commutation cuts the left premise `L : Γ₁ ⊢ a :: b :: Δ₁` against the `→R`
premise, the re-fired `→R` has explicit tail `(b :: Δ₁) ++ S₀`.  Every component
containing `b` is therefore violated by the reduct, whatever the inner reduct
`U` is.  This is `GbMDLNestedCut.permuteR_sImpR_nested_leak` with the component
list made explicit: the leak is not an artefact of the witness `sub b`, it
affects *every* component list that the trace certificate forces to contain `b`. -/
theorem permuteR_sImpR_tail_leak {Γ₁ Δ₁ Γ₂ Δ₂ S₀ : List Formula} {x y b : Formula}
    (hm : Formula.imp x y ∈ Δ₂) (hsubS : ∀ z ∈ S₀, z ∈ Δ₂)
    (U : SDer true (x :: (Γ₁ ++ Γ₂)) (y :: (b :: Δ₁) ++ S₀)) {A : List Formula}
    (hbA : b ∈ A) :
    ¬ NoCopyAll A
      (SDer.sImpR (x := x) (y := y) (Γ := Γ₁ ++ Γ₂)
        (Δ := (b :: Δ₁) ++ Δ₂) (Δ₁ := (b :: Δ₁) ++ S₀)
        (List.mem_append_right _ hm)
        (fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · exact List.mem_append_left _ hz
          · exact List.mem_append_right _ (hsubS z hz)) U) :=
  not_noCopyAll_of_tail_sImpR hbA (List.mem_append_left _ List.mem_cons_self)

/-- **The `c = b` dilemma, kernel form.**  At the nested position with inner cut
formula `b`, the trace certificate (i) forces `b` into the component list, and
(ii) supplies the sibling closure `NoCopyAll (sub b) R` — but the standard
`permuteR_sImpR` commutation re-fires `→R` with tail `(b :: Δ₁) ++ S₀`, so *no*
reduct of that shape carries the component.  The conclusion-side escape is
impossible as well (`GbMDLNestedCut.nested_ctx_obstruction`).  The only way out
is a reduction that does not put the left premise's right context into a tail. -/
theorem cb_position_dilemma {Γ₁ Δ₁ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₁) Δ₁) {S : List Formula}
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sCut rfl u v) R))
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut rfl u v) R)) :
    NoCopyAll (sub b) R ∧ b ∈ S ∧ ¬ SeqAvoid S Γ₁ (a :: b :: Δ₁) :=
  ⟨nestedL_sibling_component u v R hn htr, nestedL_mem_b_of_trace u v R htr,
    nested_ctx_obstruction (nestedL_mem_b_of_trace u v R htr)⟩

/-! ## 4. The left-nested and right-nested merge shapes under the trace component -/

/-- **The left-nested shape is closed, unconditionally, under the trace
component.**  Given a derivation whose top cut is on `a` and whose left premise
is a nested cut on `b`, the canonical merge reduct `nestedLReduct` is `SatCl` and
carries the whole component `S`.  Every component the new cut on `b` consumes is
present: the parent-side `sub a` from `SatCl`, the inner-side `sub b` from
`SatCl` of the inner cut, and the sibling `sub b` of `R` from the trace
certificate.  This is exactly the position `GbMDLNestedCut` leaves open as
`nested_cut_obligation`. -/
theorem nestedL_trace_closed {Γ₁ Δ₁ : List Formula} {a b : Formula}
    (u : SDer true Γ₁ (b :: a :: Δ₁)) (v : SDer true (b :: Γ₁) (a :: Δ₁))
    (R : SDer true (a :: Γ₁) Δ₁) {S : List Formula}
    (hcl : SatCl (SDer.sCut rfl (SDer.sCut rfl u v) R))
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sCut rfl u v) R))
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut rfl u v) R)) :
    SatCl (nestedLReduct u v R) ∧ NoCopyAll S (nestedLReduct u v R) := by
  have hpar := (satCl_cut rfl (SDer.sCut rfl u v) R).mp hcl
  have hinner := (satCl_cut rfl u v).mp hpar.2.1
  have hnL := (noCopyAll_cut_iff rfl (SDer.sCut rfl u v) R).mp hn
  have hnu := (noCopyAll_cut_iff rfl u v).mp hnL.1
  refine ⟨nestedLReduct_satCl_of_components u v R ?_ ?_ ?_ ?_ ?_ ?_
      hinner.2.1 hinner.2.2 hpar.2.2, ?_⟩
  · intro z hz
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 z hz).1).1
  · intro z hz
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 z hz).1).2
  · intro z hz
    exact (hpar.1 z hz).2
  · intro z hz
    exact (hinner.1 z hz).1
  · intro z hz
    exact (hinner.1 z hz).2
  · exact nestedL_sibling_component u v R hn htr
  · rw [nestedLReduct, noCopyAll_cut_iff]
    exact ⟨(noCopyAll_merge_iff _ R).mpr
        ⟨(noCopyAll_congr_iff u (fun _ => Iff.rfl)
          (fun z => mem_cons_swap b a Δ₁ z)).mpr hnu.1, hnL.2⟩,
      (noCopyAll_merge_iff v R).mpr ⟨hnu.2, hnL.2⟩⟩

/-- The right-nested sibling component is supplied by the trace certificate. -/
theorem nestedR_sibling_component {Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₂ (a :: Δ₂)) {S : List Formula}
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sCut rfl u v)))
    (htr : TraceOK S (SDer.sCut rfl L (SDer.sCut rfl u v))) :
    NoCopyAll (sub b) L := by
  have hbS : ∀ z ∈ sub b, z ∈ S :=
    htr b (by
      rw [cutForms_sCut]
      exact List.mem_cons_of_mem a (List.mem_append_right _ (List.mem_cons_self)))
  exact noCopyAll_of_imp L hbS ((noCopyAll_cut_iff rfl L (SDer.sCut rfl u v)).mp hn).1

/-- **The right-nested shape is closed, unconditionally, under the trace
component.** -/
theorem nestedR_trace_closed {Γ₂ Δ₂ : List Formula} {a b : Formula}
    (u : SDer true (a :: Γ₂) (b :: Δ₂)) (v : SDer true (b :: a :: Γ₂) Δ₂)
    (L : SDer true Γ₂ (a :: Δ₂)) {S : List Formula}
    (hcl : SatCl (SDer.sCut rfl L (SDer.sCut rfl u v)))
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sCut rfl u v)))
    (htr : TraceOK S (SDer.sCut rfl L (SDer.sCut rfl u v))) :
    SatCl (nestedRReduct u v L) ∧ NoCopyAll S (nestedRReduct u v L) := by
  have hpar := (satCl_cut rfl L (SDer.sCut rfl u v)).mp hcl
  have hinner := (satCl_cut rfl u v).mp hpar.2.2
  have hnL := (noCopyAll_cut_iff rfl L (SDer.sCut rfl u v)).mp hn
  have hnu := (noCopyAll_cut_iff rfl u v).mp hnL.2
  refine ⟨nestedRReduct_satCl_of_components u v L ?_ ?_ ?_ ?_ ?_ ?_
      hinner.2.1 hinner.2.2 hpar.2.1, ?_⟩
  · intro z hz
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 z hz).2).1
  · intro z hz
    exact ((noCopy_sCut_iff rfl u v).mp (hpar.1 z hz).2).2
  · intro z hz
    exact (hpar.1 z hz).1
  · intro z hz
    exact (hinner.1 z hz).1
  · intro z hz
    exact (hinner.1 z hz).2
  · exact nestedR_sibling_component u v L hn htr
  · rw [nestedRReduct, noCopyAll_cut_iff]
    refine ⟨?_, ?_⟩
    · exact (noCopyAll_congr_iff (SDer.merge L u) (fun _ => Iff.rfl)
        (fun z => mem_append_cons (A := Δ₂) (B := Δ₂) (c := b) (x := z))).mpr
        ((noCopyAll_merge_iff L u).mpr ⟨hnL.1, hnu.1⟩)
    · exact (noCopyAll_congr_iff
        (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ₂ z) (fun _ => Iff.rfl)))
        (fun z => mem_append_cons (A := Γ₂) (B := Γ₂) (c := b) (x := z))
        (fun _ => Iff.rfl)).mpr ((noCopyAll_merge_iff L _).mpr
        ⟨hnL.1, (noCopyAll_congr_iff v (fun z => mem_cons_swap b a Γ₂ z)
          (fun _ => Iff.rfl)).mpr hnu.2⟩)

/-! ## 5. The conjuring-left shapes: the second class of component loss -/

/-- The left-premise `→L` commutation (`GbMDLCutElim.permuteL_sImpL`) re-fires
`→L` at tail `T ++ Γ₂`: the re-fired tail is the premise's own tail `T` *plus the
right premise's whole left context* `Γ₂`.  Any component meeting `Γ₂` is lost. -/
theorem permuteL_sImpL_tail_leak {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {x y c : Formula}
    (hm : Formula.imp x y ∈ Γ₁) (hsub : ∀ z ∈ T, z ∈ Γ₁)
    (hsub' : ∀ z ∈ T ++ Γ₂, z ∈ Γ₁ ++ Γ₂)
    (U1 : SDer true (T ++ Γ₂) (x :: Δ₁ ++ Δ₂))
    (U2 : SDer true (y :: (T ++ Γ₂)) (Δ₁ ++ Δ₂)) {A : List Formula}
    (hcA : c ∈ A) (hcΓ : c ∈ Γ₂) :
    ¬ NoCopyAll A (SDer.sImpL (List.mem_append_left _ hm) hsub' U1 U2) :=
  not_noCopyAll_of_tail_sImpL hcA (List.mem_append_right _ hcΓ)

/-- The left-premise `T` commutation (`permuteL_sT`) conjures the same tail. -/
theorem permuteL_sT_tail_leak {Γ₁ Δ₁ Γ₂ Δ₂ T : List Formula} {b c : Formula}
    (hm : Formula.box b ∈ Γ₁) (hsub : ∀ z ∈ T, z ∈ Γ₁)
    (hsub' : ∀ z ∈ T ++ Γ₂, z ∈ Γ₁ ++ Γ₂)
    (U : SDer true (b :: (T ++ Γ₂)) (Δ₁ ++ Δ₂)) {A : List Formula}
    (hcA : c ∈ A) (hcΓ : c ∈ Γ₂) :
    ¬ NoCopyAll A (SDer.sT (List.mem_append_left _ hm) hsub' U) :=
  not_noCopyAll_of_tail_sT hcA (List.mem_append_right _ hcΓ)

/-- The right-premise obligation commutations (`permuteR_sMon`, `permuteR_sD1`,
`permuteR_sD2`, `permuteR_sFour`) re-fire at the boxed context `boxes Γ₂`; a
boxed component formula occurring in `Γ₂` is lost. -/
theorem permuteR_sFour_tail_leak {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {b c : Formula}
    (hm : Formula.box b ∈ Δ₂)
    (hsub : ∀ z ∈ boxes Γ₂, z ∈ boxes (Γ₁ ++ Γ₂))
    (A' : SDer true (boxes Γ₂) [b]) {A : List Formula}
    (hcA : c ∈ A) (hcΓ : c ∈ boxes Γ₂) :
    ¬ NoCopyAll A (SDer.sFour (Δ := Δ₁ ++ Δ₂) (List.mem_append_right _ hm) hsub A') :=
  not_noCopyAll_of_tail_sFour hcA hcΓ

/-! Two-sided collections: the two classes of conjuring shapes above cover every
commutation whose re-fired rule takes a tail built from the other premise's
conclusion context.  The `permuteR_sImpR` leak (`permuteR_sImpR_tail_leak`) and
the two lemmas above are the kernel content of "the standard commutation cannot
carry a premise-side component through the conjuring shapes". -/

/-! ## 6. The trace-certified fragment of the rank step -/

/-- **The trace-certified rank step.**  For derivations that carry (i) the
premise-side component `S`, (ii) its trace certificate (every cut formula's
subformula closure lies in `S`), and (iii) the same data on the reduct, the rank
step delivers a reduct of cut rank at most `k` preserving all three.  This is the
step at which the `c = b` position closes *unconditionally*
(`nestedL_trace_closed`, `nestedR_trace_closed`): the certificate is precisely the
hypothesis that supplies the sibling closure at a nested cut.

It is a genuine fragment of `SatClSStep`: the latter gives the fragment step
without the reduct-side certificate (`satClStepTrace_of_satClSStep`), so any proof
of `SatClSStep` discharges it.  The certificate itself is **not** a consequence of
saturation (`GbMDLNestedCut.satCl_not_satClS`, `GbMDLNestedCut.nested_canonical_reduct_not_satCl`),
so this fragment does not *replace* `SatClSStep`; it is the largest shape class at
which the nested obligation is closed by a carried component rather than an
assumed one. -/
def SatClStepTrace (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
    SatCl t → NoCopyAll S t → TraceOK S t → scrk t ≤ k + 1 →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' ∧ TraceOK S t'

/-- The trace-certified step holds for derivations of cut rank zero: the reduct is
the derivation itself. -/
theorem satClStepTrace_zero {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    (t : SDer true Γ Δ) (hcl : SatCl t) (hn : NoCopyAll S t) (htr : TraceOK S t)
    (h0 : scrk t = 0) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' ∧ TraceOK S t' :=
  ⟨t, by omega, hcl, hn, htr⟩

/-- The full component-carrying step yields the fragment step without the
reduct-side certificate: this is the precise sense in which the fragment is a
weakening of the open target. -/
theorem satClStepTrace_content_of_satClSStep (H : ∀ k, SatClSStep k) (k : Nat)
    (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (hcl : SatCl t) (hn : NoCopyAll S t) (_htr : TraceOK S t)
    (hcrk : scrk t ≤ k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' := by
  have hAt : SatClSStepAt S k := (satClSStep_iff_at k).mpr (H k) S
  obtain ⟨t', ht', hsat, hn'⟩ := hAt t ⟨hcl, hn⟩ hcrk
  exact ⟨t', ht', hsat, hn'⟩

/-- The endgame at the trace-certified fragment: iterating the step down to cut
rank zero yields a cut-free `GbMDL` derivation of every trace-certified `SatCl`
derivation.  No semantic ingredient is used. -/
theorem gderiv_of_satClStepTrace (H : ∀ k, SatClStepTrace k) {S : List Formula}
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (hcl : SatCl t)
    (hn : NoCopyAll S t) (htr : TraceOK S t) : GDeriv Γ Δ := by
  have aux : ∀ n, ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ),
      SatCl t → NoCopyAll S t → TraceOK S t → scrk t ≤ n → GDeriv Γ Δ := by
    intro n
    induction n with
    | zero =>
        intro Γ Δ t hcl _ _ h
        exact sder_crk_zero t (Nat.le_zero.mp h)
    | succ n ih =>
        intro Γ Δ t hcl hn htr h
        by_cases h0 : scrk t = 0
        · exact sder_crk_zero t h0
        · obtain ⟨t', ht', hsat, hn', htr'⟩ :=
            H (scrk t - 1) S t hcl hn htr (by omega)
          exact ih t' hsat hn' htr' (by omega)
  exact aux (scrk t) t hcl hn htr (Nat.le_refl _)

/-! `GbMDLInput.inputTransfer_iff_satClStep_and_inputSatCl` composes a *step for all
saturated derivations* with the input closure.  The trace-certified fragment does
not compose with it directly: the input witness `inputSatCl` produces an `SDer`
derivation of the input sequent, and nothing in that module certifies the trace of
the witness.  Composing therefore needs the certificate on the input side, which is
exactly the input module's own residual (`GbMDLInput` "What remains"). -/


/-! ## 7. The `→R` splice: the residual obligation, named and mechanized -/

/-- The list-lifted `→R` clause: the component must avoid the explicit tail. -/
theorem noCopyAll_sImpR_iff {c : Bool} {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {A : List Formula} {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {P : SDer c (x :: Γ) (y :: Δ₁)} :
    (NoCopyAll A (SDer.sImpR hm hsub P) ↔ (∀ z ∈ A, z ∉ Δ₁) ∧ NoCopyAll A P) := by
  constructor
  · intro h
    exact ⟨tail_avoids_sImpR h, fun z hz => ((noCopy_sImpR_iff (s := P)).mp (h z hz)).2⟩
  · rintro ⟨hav, hn⟩ z hz
    exact (noCopy_sImpR_iff (s := P)).mpr ⟨hav z hz, hn z hz⟩

/-- **The `→R` splice.**  The missing construction at the `c = b` position, stated
as the exact data the standard commutation cannot supply: a reduct of the cut on
`a` between `L : Γ₁ ⊢ a :: Δ₁` and the `→R` premise `Q : x :: a :: Γ₂ ⊢ y :: S₀`
whose right context `y :: Δ₁'` is a sub-context of the merged conclusion context
(`Δ₁' ⊆ Δ₁ ++ Δ₂` by membership, which is what the re-fired `→R` needs) *and*
whose tail `Δ₁'` avoids the component.  The standard commutation produces this
reduct with the fixed tail `Δ₁ ++ S₀`, which contains the left premise's right
context `Δ₁`; `permuteR_sImpR_tail_leak` shows that this fixed choice fails for
every component meeting `Δ₁`.  The splice asks for the same reduct *at a smaller
right context*, i.e. precisely for a context trim on the merged conclusion. -/
def ImpRSplice (S : List Formula) (k : Nat) : Prop :=
  ∀ {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula} {S₀ : List Formula}
    (L : SDer true Γ₁ (a :: Δ₁)) (Q : SDer true (x :: a :: Γ₂) (y :: S₀))
    (_hL : scrk L ≤ k) (_hQ : scrk Q ≤ k)
    (_hnL : NoCopyAll S L) (_hnQ : NoCopyAll S Q),
    ∃ (Δ₁' : List Formula) (U' : SDer true (x :: (Γ₁ ++ Γ₂)) (y :: Δ₁')),
      (∀ z ∈ Δ₁', z ∈ Δ₁ ++ Δ₂) ∧ (∀ z ∈ S, z ∉ Δ₁') ∧ scrk U' ≤ k ∧
        SatCl U' ∧ NoCopyAll S U'

/-- **The splice closes the `permuteR_sImpR` shape.**  If the spliced reduct exists,
the re-fired `→R` node carries the component and the cut-rank bound, i.e. the
shape's step obligation is discharged.  Together with `permuteR_sImpR_tail_leak`
this pins the exact residual: `SatClSStep` at the `c = b` shape is *equivalent* to
the existence of the splice (the direction from the step to the splice is the
`→R` case analysis on any component-carrying reduct of the merged conclusion). -/
theorem permuteR_sImpR_step_of_splice {S : List Formula} {k : Nat} (H : ImpRSplice S k)
    {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a x y : Formula} {S₀ : List Formula}
    (hm : Formula.imp x y ∈ Δ₂) (hsubS : ∀ z ∈ S₀, z ∈ Δ₂)
    (L : SDer true Γ₁ (a :: Δ₁)) (Q : SDer true (x :: a :: Γ₂) (y :: S₀))
    (hL : scrk L ≤ k) (hQ : scrk Q ≤ k)
    (hnL : NoCopyAll S L) (hnQ : NoCopyAll S Q)
    (hclQ : SatCl Q) :
    ∃ t' : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
      scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨Δ₁', U', hsub', hav, hcrk', hclU', hnU'⟩ := H L Q hL hQ hnL hnQ
  refine ⟨SDer.sImpR (x := x) (y := y) (Γ := Γ₁ ++ Γ₂) (Δ := Δ₁ ++ Δ₂)
    (Δ₁ := Δ₁') (List.mem_append_right _ hm)
    (fun z hz => by
      rcases List.mem_append.mp (hsub' z hz) with hz' | hz'
      · exact List.mem_append_left _ hz'
      · exact List.mem_append_right _ hz') U', ?_, ?_, ?_⟩
  · rw [scrk_sImpR]; exact hcrk'
  · exact (satCl_sImpR).mpr hclU'
  · exact (noCopyAll_sImpR_iff).mpr ⟨hav, hnU'⟩


/-! ## 8. The composed endforms at this module's interface -/

/-- The transfer from the component-carrying step to the plain closure step
(`GbMDLNestedCut.satClStep_of_satClSStep` at this module's interface). -/
theorem satClStep_of_satClSStep (H : ∀ k, SatClSStep k) : ∀ k, SatClStep k :=
  GbMDLNestedCut.satClStep_of_satClSStep H

/-- **The unconditional endform of the component-carrying step** (restated from
`GbMDLNestedCut`): from `SatClSStep` for all ranks, every saturated derivation is
cut-free derivable.  This module delivers the step's nested-merge content and
isolates its conjuring residual; the endform itself is the sibling module's
composition and is recorded here so that a future `SatClSStep` proof drops in. -/
theorem gderiv_cut_elimination_of_satClSStep (H : ∀ k, SatClSStep k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_cut_elimination_of_satClSStep H t h

/-- Single-cut admissibility from the component-carrying step and the sibling
module's input closure. -/
theorem singleCut_of_satClSStep_and_inputSatCl (HS : ∀ k, SatClSStep k)
    (HI : InputSatCl) : SingleCut :=
  GbMDLNestedCut.singleCut_of_satClSStep_and_inputSatCl HS HI

/-- The input transfer from the component-carrying step and the input closure. -/
theorem inputTransfer_of_satClSStep_and_inputSatCl (HS : ∀ k, SatClSStep k)
    (HI : InputSatCl) : InputTransfer :=
  GbMDLNestedCut.inputTransfer_of_satClSStep_and_inputSatCl HS HI

/-- **The composed endform**: cut elimination for every cumulative `Der true`
derivation, from `SatClSStep` for all ranks and the sibling module's `SatCl` input
closure. -/
theorem gderiv_of_satClSStep_and_inputSatCl (HS : ∀ k, SatClSStep k) (HI : InputSatCl)
    {Γ Δ : List Formula} (t : Der true Γ Δ) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_of_satClSStep_and_inputSatCl HS HI t

/-- The same composition with the sibling module's literal `Der`-shaped input
closure. -/
theorem gderiv_of_satClSStep_and_inputSatClDer (HS : ∀ k, SatClSStep k)
    (HI : InputSatClDer) {Γ Δ : List Formula} (t : Der true Γ Δ) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_of_satClSStep_and_inputSatClDer HS HI t

/-! ## 9. Summary of the exact remaining state

`SatClSStep` is **not** refuted here and **not** proved here.  What is established:

* The nested merge shapes (`permuteL_sCut`, `permuteR_sCut`) are closed for the
  trace-certified component, unconditionally in the rank
  (`nestedL_trace_closed`, `nestedR_trace_closed`).
* The sibling component the nested cut consumes is always the subformula closure
  of an *inner cut formula*, hence always inside the derivation's trace
  (`nestedL_sibling_component`, `nestedR_sibling_component`): the component is
  *supplied* by any invariant that carries the trace, never by `SatCl` alone
  (`GbMDLNestedCut.satCl_not_satClS`).
* The two conjuring classes destroy the component, for *every* component list:
  the `→R` re-firing with tail `(b :: Δ₁) ++ S₀` (`permuteR_sImpR_tail_leak`,
  generalizing `GbMDLNestedCut.permuteR_sImpR_nested_leak` to arbitrary lists) and
  the left-premise re-firings with tail `T ++ Γ₂` / `boxes Γ₂`
  (`permuteL_sImpL_tail_leak`, `permuteL_sT_tail_leak`,
  `permuteR_sFour_tail_leak`).
* The residual is therefore exactly the *splice*: a reduct of the cut on `a`
  between `L` and the `→R` premise at a right context strictly smaller than
  `Δ₁ ++ S₀`, i.e. a context trim on the merged conclusion.  It is named
  `ImpRSplice` and `permuteR_sImpR_step_of_splice` proves that it discharges the
  `→R` shape.
* With no splice, a cheaper route remains: carry the trace certificate explicitly
  (`SatClStepTrace`), which closes the nested shapes; its endgame
  (`gderiv_of_satClStepTrace`) is proved, but the certificate is not a
  consequence of `SatCl`, so that route is a fragment, not the endform.

Build order for a full `SatClSStep`:

1. ~~Prove `ImpRSplice`~~ **Refuted in v0.2.20** (`GbMDLImpRSplice.impRSplice_false`):
   a live-use counterexample satisfies every hypothesis with no spliced premise,
   blocked by a countervaluation (`not_spliceBody_of_countervaluation`). The
   route is the generalized splice `ImpRSpliceGen`, sufficient for the `→R`
   row; its live non-leaf case is the open row.
2. Supply `TraceOK` on the input side, or replace it by the rank-filtered
   component (`SatClS` at `cutSubs` of the current rank) so that the certificate
   becomes a theorem about saturated derivations.
3. Compose with `GbMDLInput` through
   `gderiv_of_satClSStep_and_inputSatCl` (or the `Der`-shaped form), both
   restated here.
-/


/-! ## 10. The leaf shapes of the step, unconditionally

The four leaf clashes of `GbMDLCutElim.cutElim_size` reduce to a leaf of the
merged context, and a leaf has no explicit tail: it carries every component list
and is `SatCl` for free.  These are the shapes of the component-carrying step that
hold with no hypothesis at all, and they are the base of any assembly of
`SatClStepTrace`. -/

/-- A cut whose left premise is an initial sequent: the cut formula cannot be the
witness atom (its rank is `k + 1`), so the witness survives into the conclusion. -/
theorem satClSStepAt_cut_left_ax {k : Nat} {Γ Δ : List Formula} {a : Formula} {p : Nat}
    (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ a :: Δ)
    (R : SDer true (a :: Γ) Δ) {S : List Formula} (hk : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  rcases List.mem_cons.mp hq with rfl | hq
  · exfalso
    rw [rank_atom] at hk
    omega
  · refine ⟨SDer.ax hp hq, by rw [scrk_ax]; omega, ?_, ?_⟩
    · simp only [SatCl]
    · intro x _
      simp only [NoCopy]

/-- A cut whose left premise is `⊥`-left. -/
theorem satClSStepAt_cut_left_botL {k : Nat} {Γ Δ : List Formula} {a : Formula}
    (hb : Formula.bot ∈ Γ) (R : SDer true (a :: Γ) Δ) {S : List Formula} :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  refine ⟨SDer.botL hb, by rw [scrk_botL]; omega, ?_, ?_⟩
  · simp only [SatCl]
  · intro x _
    simp only [NoCopy]

/-- A cut whose right premise is an initial sequent. -/
theorem satClSStepAt_cut_right_ax {k : Nat} {Γ Δ : List Formula} {a : Formula} {p : Nat}
    (L : SDer true Γ (a :: Δ)) (hp : Formula.atom p ∈ a :: Γ)
    (hq : Formula.atom p ∈ Δ) {S : List Formula} (hk : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  rcases List.mem_cons.mp hp with rfl | hp
  · exfalso
    rw [rank_atom] at hk
    omega
  · refine ⟨SDer.ax hp hq, by rw [scrk_ax]; omega, ?_, ?_⟩
    · simp only [SatCl]
    · intro x _
      simp only [NoCopy]

/-- A cut whose right premise is `⊥`-left. -/
theorem satClSStepAt_cut_right_botL {k : Nat} {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (hb : Formula.bot ∈ a :: Γ) {S : List Formula}
    (hk : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  rcases List.mem_cons.mp hb with rfl | hb
  · exfalso
    rw [rank_bot] at hk
    omega
  · refine ⟨SDer.botL hb, by rw [scrk_botL]; omega, ?_, ?_⟩
    · simp only [SatCl]
    · intro x _
      simp only [NoCopy]


/-! ## 11. Erasure: the component-directed trim and its side condition

The residual of §7 asks for a reduct of the merged conclusion at a *smaller* right
context.  This section constructs it: the cut formula is erased from the other
premise's conclusion context, which is always possible when the formula is
**passive** there — i.e. it is never the principal of a rule instance, never an
initial or `⊥` witness, and never a cut formula.  `Uses` records the (over-approximate)
essential occurrences. -/

/-- `SameExcept c Γ Γ'`: `Γ'` has the same members as `Γ` up to omitting occurrences
of `c`.  This is the exact context relation of the erasure. -/
def SameExcept (c : Formula) (Γ Γ' : List Formula) : Prop :=
  (∀ z ∈ Γ', z ∈ Γ) ∧ (∀ z ∈ Γ, z ∈ Γ' ∨ z = c)

theorem sameExcept_refl (c : Formula) (Γ : List Formula) : SameExcept c Γ Γ :=
  ⟨fun _ hz => hz, fun _ hz => Or.inl hz⟩

theorem sameExcept_cons {c : Formula} {Γ Γ' : List Formula} (h : SameExcept c Γ Γ')
    (x : Formula) : SameExcept c (x :: Γ) (x :: Γ') := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.1 z hz)
  · rcases List.mem_cons.mp hz with rfl | hz
    · exact Or.inl List.mem_cons_self
    · rcases h.2 z hz with h' | h'
      · exact Or.inl (List.mem_cons_of_mem _ h')
      · exact Or.inr h'

/-- `sameExcept_cons` with the head implicit, so that it can be used where only the
*shape* of the narrowed context is constrained. -/
theorem sameExcept_cons_implicit {c x : Formula} {Γ Γ' : List Formula}
    (h : SameExcept c Γ Γ') : SameExcept c (x :: Γ) (x :: Γ') :=
  sameExcept_cons h x

/-- Boxed contexts only lose members that are the erased formula. -/
theorem mem_boxes_of_sameExcept {c : Formula} {Γ Γ' : List Formula}
    (h : SameExcept c Γ Γ') {z : Formula} (hz : z ∈ boxes Γ) (hne : z ≠ c) :
    z ∈ boxes Γ' := by
  rw [mem_boxes] at hz ⊢
  obtain ⟨hzΓ, hzB⟩ := hz
  rcases h.2 z hzΓ with h' | h'
  · exact ⟨h', hzB⟩
  · exact absurd h' hne

/-- `Uses c t`: the formula `c` is *essential* in `t` — it is the principal of a
rule instance (in either context), an initial-sequent or `⊥`-left witness, or a cut
formula.  The definition over-approximates: for example `c = imp x y` is marked
`Uses` at a `→L` node even if another occurrence of `c` could have served as the
principal.  Only the negative direction is used below: `¬ Uses c t` certifies that
every occurrence of `c` in `t` is a passive member of a conclusion context. -/
def Uses (c : Formula) : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax (p := p) _ _ => c = Formula.atom p
  | _, _, .botL _ => c = Formula.bot
  | _, _, .sImpL (x := x) (y := y) _ _ s1 s2 =>
      c = Formula.imp x y ∨ Uses c s1 ∨ Uses c s2
  | _, _, .sImpR (x := x) (y := y) _ _ s => c = Formula.imp x y ∨ Uses c s
  | _, _, .sFour (b := b) _ _ s => c = Formula.box b ∨ Uses c s
  | _, _, .sT (b := b) _ _ s => c = Formula.box b ∨ Uses c s
  | _, _, .sMon (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) _ _ _ s1 s2 s3 =>
      c = Formula.ob φ ψ ∨ c = Formula.ob θ χ ∨ Uses c s1 ∨ Uses c s2 ∨ Uses c s3
  | _, _, .sD1 (φ := φ) (ψ := ψ) _ _ s => c = Formula.ob φ ψ ∨ Uses c s
  | _, _, .sD2 (φ := φ) (ψ := ψ) (θ := θ) (χ := χ) _ _ _ s1 s2 s3 =>
      c = Formula.ob φ ψ ∨ c = Formula.ob θ χ ∨ Uses c s1 ∨ Uses c s2 ∨ Uses c s3
  | _, _, .sCut _ s1 s2 => Uses c s1 ∨ Uses c s2

/-! ## 12. The erasure lemma

If `c` is passive in `t` (`¬ Uses c t`) and `c` never occurs in an explicit tail
(`NoCopy c t`), then every occurrence of `c` sits in a conclusion context and can be
deleted: the derivation is rebuilt over the narrowed context with the same shape.
The cut rank is preserved exactly, `SatCl` is preserved, and every `NoCopy`
obligation is preserved.  This is the component-directed trim, in the only form in
which it is true. -/

/-- Under `SameExcept`, a member that is not the erased formula survives. -/
theorem mem_of_sameExcept {c : Formula} {Γ Γ' : List Formula} (h : SameExcept c Γ Γ')
    {F : Formula} (hF : F ∈ Γ) (hne : F ≠ c) : F ∈ Γ' := by
  rcases h.2 F hF with h' | h'
  · exact h'
  · exact absurd h' hne

theorem erase_left_aux {c : Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ) :
    ∀ (Γ' : List Formula), ¬ Uses c t → NoCopy c t → SameExcept c Γ Γ' → SatCl t →
      ∃ t' : SDer true Γ' Δ, scrk t' = scrk t ∧ SatCl t' ∧
        ∀ d, NoCopy d t → NoCopy d t' := by
  induction t with
  | ax hp hq =>
      intro Γ' hnot _ hse _
      simp only [Uses] at hnot
      refine ⟨SDer.ax (mem_of_sameExcept hse hp (fun he => hnot he.symm)) hq, rfl, ?_,
        fun d _ => ?_⟩
      · simp only [SatCl]
      · simp only [NoCopy]
  | botL hb =>
      intro Γ' hnot _ hse _
      simp only [Uses] at hnot
      refine ⟨SDer.botL (mem_of_sameExcept hse hb (fun he => hnot he.symm)), rfl, ?_,
        fun d _ => ?_⟩
      · simp only [SatCl]
      · simp only [NoCopy]
  | sImpL hm hsub P1 P2 ih1 ih2 =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inl h))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr h))
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hnc1, hnc2⟩ := hnc
      obtain ⟨hcl1, hcl2⟩ := (satCl_sImpL).mp hcl
      obtain ⟨P1', hs1, hc1', hn1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hs2, hc2', hn2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      refine ⟨SDer.sImpL (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm)))
        (fun z hz => mem_of_sameExcept hse (hsub z hz) (fun he => hc1 (he ▸ hz))) P1' P2',
        ?_, ?_, ?_⟩
      · rw [scrk_sImpL, scrk_sImpL, hs1, hs2]
      · exact (satCl_sImpL).mpr ⟨hc1', hc2'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hn1' d hd.2.1, hn2' d hd.2.2⟩
  | sImpR hm hsub P ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c P := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncP⟩ := hnc
      obtain ⟨P', hs, hcl', hnP'⟩ := ih _ hn hncP (sameExcept_cons hse _) ((satCl_sImpR).mp hcl)
      refine ⟨SDer.sImpR hm hsub P', ?_, ?_, ?_⟩
      · rw [scrk_sImpR, scrk_sImpR, hs]
      · exact (satCl_sImpR).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnP' d hd.2⟩
  | sFour hm hsub A ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncA⟩ := hnc
      obtain ⟨A', hs, hcl', hnA'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sFour).mp hcl)
      refine ⟨SDer.sFour hm (fun z hz => ?_) A', ?_, ?_, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sFour, scrk_sFour, hs]
      · exact (satCl_sFour).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnA' d hd.2⟩
  | sT hm hsub B ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c B := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncB⟩ := hnc
      obtain ⟨B', hs, hcl', hnB'⟩ := ih _ hn hncB (sameExcept_refl c _) ((satCl_sT).mp hcl)
      refine ⟨SDer.sT (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm)))
        (fun z hz => mem_of_sameExcept hse (hsub z hz) (fun he => hc1 (he ▸ hz))) B', ?_, ?_, ?_⟩
      · rw [scrk_sT, scrk_sT, hs]
      · exact (satCl_sT).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnB' d hd.2⟩
  | sMon h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sMon).mp hcl
      obtain ⟨P1', hs1, hc1', hn1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hs2, hc2', hn2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hs3, hc3', hn3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sMon (mem_of_sameExcept hse h1 (fun he => hnot (Or.inl he.symm))) h2
        (fun z hz => ?_) P1' P2' P3', ?_, ?_, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sMon, scrk_sMon, hs1, hs2, hs3]
      · exact (satCl_sMon).mpr ⟨hc1', hc2', hc3'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hn1' d hd.2.1, hn2' d hd.2.2.1, hn3' d hd.2.2.2⟩
  | sD1 h1 hsub A ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncA⟩ := hnc
      obtain ⟨A', hs, hcl', hnA'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sD1).mp hcl)
      refine ⟨SDer.sD1 (mem_of_sameExcept hse h1 (fun he => hnot (Or.inl he.symm)))
        (fun z hz => ?_) A', ?_, ?_, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sD1, scrk_sD1, hs]
      · exact (satCl_sD1).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnA' d hd.2⟩
  | sD2 h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sD2).mp hcl
      obtain ⟨P1', hs1, hc1', hn1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hs2, hc2', hn2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hs3, hc3', hn3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sD2 (mem_of_sameExcept hse h1 (fun he => hnot (Or.inl he.symm)))
        (mem_of_sameExcept hse h2 (fun he => hnot (Or.inr (Or.inl he.symm))))
        (fun z hz => ?_) P1' P2' P3', ?_, ?_, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sD2, scrk_sD2, hs1, hs2, hs3]
      · exact (satCl_sD2).mpr ⟨hc1', hc2', hc3'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hn1' d hd.2.1, hn2' d hd.2.2.1, hn3' d hd.2.2.2⟩
  | sCut hc u v ihu ihv =>
      rename_i a
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hnu : ¬ Uses c u := fun h => hnot (Or.inl h)
      have hnv : ¬ Uses c v := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hncu, hncv⟩ := hnc
      obtain ⟨hcob, hclu, hclv⟩ := (satCl_cut hc u v).mp hcl
      obtain ⟨u', hsu, hcu', hnu'⟩ := ihu Γ' hnu hncu hse hclu
      obtain ⟨v', hsv, hcv', hnv'⟩ := ihv (a :: Γ') hnv hncv (sameExcept_cons hse a) hclv
      refine ⟨SDer.sCut hc u' v', ?_, ?_, ?_⟩
      · rw [scrk_sCut, scrk_sCut, hsu, hsv]
      · exact (satCl_cut hc u' v').mpr
          ⟨fun d hd => ⟨hnu' d (hcob d hd).1, hnv' d (hcob d hd).2⟩, hcu', hcv'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hnu' d hd.1, hnv' d hd.2⟩

/-- **The erasure lemma** (left context): a derivation of `c :: Γ ⊢ Δ` in which `c`
is passive and never occurs in an explicit tail yields a derivation of `Γ ⊢ Δ` with
the same cut rank, `SatCl`, and every `NoCopy` obligation of the original. -/
theorem erase_left {c : Formula} {Γ Δ : List Formula} (t : SDer true (c :: Γ) Δ)
    (hnot : ¬ Uses c t) (hnc : NoCopy c t) (hcl : SatCl t) :
    ∃ t' : SDer true Γ Δ, scrk t' = scrk t ∧ SatCl t' ∧
      ∀ d, NoCopy d t → NoCopy d t' :=
  erase_left_aux t Γ hnot hnc
    ⟨fun z hz => List.mem_cons_of_mem c hz, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr rfl
      · exact Or.inl hz⟩ hcl


/-! ## 13. The passive cut is eliminable outright

The erasure lemma turns the *non-essential* case of the rank step into a
theorem: if the right premise of a cut is passive in the cut formula, the cut is
deleted (not commuted) and the conclusion is read off from the erased premise.  No
explicit tail is created, so the component survives unchanged. -/

/-- **The passive cut is eliminable outright.**  If the right premise does not use
the cut formula essentially, the cut on `a` is replaced by the erased `R`, a
derivation of the very conclusion `Γ ⊢ Δ` whose cut rank is *exactly* that of `R`,
keeping `SatCl` and every component that the parent's tails avoid.  Nothing is
commuted and no tail is conjured. -/
theorem cut_elim_of_notUses_right {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hnot : ¬ Uses a R) (hcl : SatCl (SDer.sCut rfl L R))
    (hn : NoCopyAll S (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ, scrk t' = scrk R ∧ SatCl t' ∧ NoCopyAll S t' := by
  have hpar := (satCl_cut rfl L R).mp hcl
  have hncR : NoCopy a R := (hpar.1 a (self_mem_sub a)).2
  have hnR : NoCopyAll S R := ((noCopyAll_cut_iff rfl L R).mp hn).2
  obtain ⟨t', hs, hc, htr⟩ := erase_left R hnot hncR hpar.2.2
  exact ⟨t', hs, hc, fun d hd => htr d (hnR d hd)⟩

/-- The same statement in step form: at a root cut whose right premise is passive,
`SatClSStep` holds with the cut rank of `R` as the bound. -/
theorem satClSStepAt_cut_of_notUses {k : Nat} {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hnot : ¬ Uses a R) (hS : SatClS S (SDer.sCut rfl L R)) (hkR : scrk R ≤ k) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨t', hs, hc, hn⟩ := cut_elim_of_notUses_right L R hnot hS.1 hS.2
  exact ⟨t', by omega, hc, hn⟩

/-- **The `→R` splice, passive case.**  With `Q` passive in `a`, erasing `a` from
`Q`'s left context gives the re-fired `→R` premise at the *same* right context
`y :: S₀` (no right trim is needed), and the re-fired `→R` concludes the original
sequent because `→R`'s conclusion contexts are parameters.  Hence the spliced
reduct carries the component and the cut rank of `Q`.  The tail `S₀` avoids `S` by
the parent's tail condition (`havS₀`), which is exactly `tail_avoids_sImpR` at the
`→R` node the commutation re-fires. -/
theorem splice_sImpR_of_passive {k : Nat} {Γ Δ : List Formula} {a x y : Formula}
    {S₀ S : List Formula} (hm : Formula.imp x y ∈ Δ) (hsubS : ∀ z ∈ S₀, z ∈ Δ)
    (havS₀ : ∀ z ∈ S, z ∉ S₀)
    (Q : SDer true (x :: a :: Γ) (y :: S₀)) (hnot : ¬ Uses a Q)
    (hnQ : NoCopy a Q) (hclQ : SatCl Q) (hnSQ : NoCopyAll S Q) (hkQ : scrk Q ≤ k) :
    ∃ t' : SDer true (Γ ++ Γ) Δ, scrk t' ≤ k ∧ SatCl t' ∧ NoCopyAll S t' := by
  have hse : SameExcept a (x :: a :: Γ) (x :: Γ) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (List.mem_cons_of_mem a hz)
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inl List.mem_cons_self
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact Or.inr rfl
        · exact Or.inl (List.mem_cons_of_mem x hz)
  obtain ⟨Q', hQ's, hQ'c, hQ'n⟩ := erase_left_aux Q (x :: Γ) hnot hnQ hse hclQ
  have hnSQ' : NoCopyAll S Q' := fun d hd => hQ'n d (hnSQ d hd)
  refine ⟨SDer.sImpR (x := x) (y := y) (Γ := Γ ++ Γ) (Δ := Δ) (Δ₁ := S₀) hm hsubS
    (SDer.mono Q'
      (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (List.mem_append_left _ hz))
      (fun _ hz => hz)), ?_, ?_, ?_⟩
  · rw [scrk_sImpR, scrk_mono]; omega
  · exact (satCl_sImpR).mpr ((satCl_mono_iff Q' _ _).mpr hQ'c)
  · exact (noCopyAll_sImpR_iff).mpr ⟨havS₀, (noCopyAll_mono_iff Q' _ _).mpr hnSQ'⟩

/-- **Soundness of the splice.**  The trimmed premise re-fires `→R` at the original
conclusion, so its cut-free argument transfers to the original sequent: a trimmed
derivation of a *smaller* right context weakens back. -/
theorem gderiv_of_trim {Γ Δ Γ' Δ' : List Formula} (u : SDer true Γ' Δ')
    (hΓ : ∀ z ∈ Γ', z ∈ Γ) (hΔ : ∀ z ∈ Δ', z ∈ Δ) (h0 : scrk u = 0) : GDeriv Γ Δ := by
  have hg : GDeriv Γ' Δ' := sder_crk_zero u h0
  obtain ⟨w⟩ := (sder_false_iff).mp hg
  exact (sder_false_iff).mpr ⟨SDer.mono w hΓ hΔ⟩

/-- The narrow form: `SatClS` is invariant under weakening, so a component-carrying
trimmed derivation weakens back to the original conclusion with its invariant. -/
theorem satClS_of_trim {S : List Formula} {Γ Δ Γ' Δ' : List Formula}
    (u : SDer true Γ' Δ') (hΓ : ∀ z ∈ Γ', z ∈ Γ) (hΔ : ∀ z ∈ Δ', z ∈ Δ)
    (h : SatClS S u) : SatClS S (SDer.mono u hΓ hΔ) :=
  satClS_mono u h hΓ hΔ

/-! ## 15. The exact residual after the erasure: the essential cut

At a root cut on `a`, §13 eliminates the cut outright whenever `a` is passive in
the right premise.  The residual is therefore the case `Uses a R`: `a` is the
principal of a rule instance (or an initial/`⊥` witness/cut formula) inside `R`, so
the cut is doing principal work and erasure would delete a live rule.  In that case
`rank a ≥ 1`, so the `ax`/`botL` witness sub-cases are excluded automatically and
the residual is exactly the **principal cut**: `a` is simultaneously the right
principal of `L`'s last rule and a left principal of `R`'s.  The principal
reductions are merge-based and never conjure a tail, so they preserve the component
by `noCopyAll_merge_iff`; that case matrix is what remains. -/

/-- The residual shape, named: the cut formula is essential in the right premise. -/
def EssentialRight {Γ Δ : List Formula} (a : Formula) (R : SDer true (a :: Γ) Δ) : Prop :=
  Uses a R

theorem essentialRight_iff {Γ Δ : List Formula} {a : Formula}
    (R : SDer true (a :: Γ) Δ) : EssentialRight a R ↔ Uses a R :=
  Iff.rfl


/-! ## 16. The dual erasure: right contexts

The left-context erasure of §12 has a symmetric form for right contexts, needed at
the cuts whose left premise is passive in the cut formula (there `a` sits at the head
of the left premise's *right* context).  The right-context erasure is simpler: only
the right contexts narrow, every explicit tail stays literally the same, so no
tail-side condition has to be re-established. -/

theorem erase_right_aux {c : Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ) :
    ∀ (Δ' : List Formula), ¬ Uses c t → NoCopy c t → SameExcept c Δ Δ' → SatCl t →
      ∃ t' : SDer true Γ Δ', scrk t' = scrk t ∧ SatCl t' ∧
        ∀ d, NoCopy d t → NoCopy d t' := by
  induction t with
  | ax hp hq =>
      intro Δ' hnot _ hse _
      simp only [Uses] at hnot
      refine ⟨SDer.ax hp (mem_of_sameExcept hse hq (fun he => hnot he.symm)), rfl, ?_,
        fun d _ => ?_⟩
      · simp only [SatCl]
      · simp only [NoCopy]
  | botL hb =>
      intro Δ' _ _ _ _
      refine ⟨SDer.botL hb, rfl, ?_, fun d _ => ?_⟩
      · simp only [SatCl]
      · simp only [NoCopy]
  | sImpL hm hsub P1 P2 ih1 ih2 =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inl h))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr h))
      simp only [NoCopy] at hnc
      obtain ⟨-, hnc1, hnc2⟩ := hnc
      obtain ⟨hcl1, hcl2⟩ := (satCl_sImpL).mp hcl
      obtain ⟨P1', hs1, hc1', hn1'⟩ := ih1 _ hn1 hnc1 (sameExcept_cons_implicit hse) hcl1
      obtain ⟨P2', hs2, hc2', hn2'⟩ := ih2 Δ' hn2 hnc2 hse hcl2
      refine ⟨SDer.sImpL hm hsub P1' P2', ?_, ?_, ?_⟩
      · rw [scrk_sImpL, scrk_sImpL, hs1, hs2]
      · exact (satCl_sImpL).mpr ⟨hc1', hc2'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hn1' d hd.2.1, hn2' d hd.2.2⟩
  | sImpR hm hsub P ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c P := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncP⟩ := hnc
      have hsub' : ∀ z ∈ ([] : List Formula), z ∈ Δ' := by
        intro z hz
        exact absurd hz (by simp)
      obtain ⟨P', hs, hcl', hnP'⟩ := ih _ hn hncP (sameExcept_refl c _) ((satCl_sImpR).mp hcl)
      refine ⟨SDer.sImpR (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm)))
        (fun z hz => mem_of_sameExcept hse (hsub z hz) (fun he => hc1 (he ▸ hz))) P', ?_, ?_, ?_⟩
      · rw [scrk_sImpR, scrk_sImpR, hs]
      · exact (satCl_sImpR).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnP' d hd.2⟩
  | sFour hm hsub A ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncA⟩ := hnc
      obtain ⟨A', hs, hcl', hnA'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sFour).mp hcl)
      refine ⟨SDer.sFour (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm))) hsub A',
        ?_, ?_, ?_⟩
      · rw [scrk_sFour, scrk_sFour, hs]
      · exact (satCl_sFour).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnA' d hd.2⟩
  | sT hm hsub B ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c B := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncB⟩ := hnc
      obtain ⟨B', hs, hcl', hnB'⟩ := ih Δ' hn hncB hse ((satCl_sT).mp hcl)
      refine ⟨SDer.sT hm hsub B', ?_, ?_, ?_⟩
      · rw [scrk_sT, scrk_sT, hs]
      · exact (satCl_sT).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnB' d hd.2⟩
  | sMon h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨-, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sMon).mp hcl
      obtain ⟨P1', hs1, hc1', hn1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hs2, hc2', hn2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hs3, hc3', hn3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sMon h1 (mem_of_sameExcept hse h2 (fun he => hnot (Or.inr (Or.inl he.symm))))
        hsub P1' P2' P3', ?_, ?_, ?_⟩
      · rw [scrk_sMon, scrk_sMon, hs1, hs2, hs3]
      · exact (satCl_sMon).mpr ⟨hc1', hc2', hc3'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hn1' d hd.2.1, hn2' d hd.2.2.1, hn3' d hd.2.2.2⟩
  | sD1 h1 hsub A ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncA⟩ := hnc
      obtain ⟨A', hs, hcl', hnA'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sD1).mp hcl)
      refine ⟨SDer.sD1 h1 hsub A', ?_, ?_, ?_⟩
      · rw [scrk_sD1, scrk_sD1, hs]
      · exact (satCl_sD1).mpr hcl'
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hnA' d hd.2⟩
  | sD2 h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨-, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sD2).mp hcl
      obtain ⟨P1', hs1, hc1', hn1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hs2, hc2', hn2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hs3, hc3', hn3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sD2 h1 h2 hsub P1' P2' P3', ?_, ?_, ?_⟩
      · rw [scrk_sD2, scrk_sD2, hs1, hs2, hs3]
      · exact (satCl_sD2).mpr ⟨hc1', hc2', hc3'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hn1' d hd.2.1, hn2' d hd.2.2.1, hn3' d hd.2.2.2⟩
  | sCut hc u v ihu ihv =>
      rename_i a
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hnu : ¬ Uses c u := fun h => hnot (Or.inl h)
      have hnv : ¬ Uses c v := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hncu, hncv⟩ := hnc
      obtain ⟨hcob, hclu, hclv⟩ := (satCl_cut hc u v).mp hcl
      obtain ⟨u', hsu, hcu', hnu'⟩ := ihu (a :: Δ') hnu hncu (sameExcept_cons hse a) hclu
      obtain ⟨v', hsv, hcv', hnv'⟩ := ihv Δ' hnv hncv hse hclv
      refine ⟨SDer.sCut hc u' v', ?_, ?_, ?_⟩
      · rw [scrk_sCut, scrk_sCut, hsu, hsv]
      · exact (satCl_cut hc u' v').mpr
          ⟨fun d hd => ⟨hnu' d (hcob d hd).1, hnv' d (hcob d hd).2⟩, hcu', hcv'⟩
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hnu' d hd.1, hnv' d hd.2⟩

/-- **The dual erasure lemma** (right context): a derivation of `Γ ⊢ c :: Δ` in
which `c` is passive and never occurs in an explicit tail yields a derivation of
`Γ ⊢ Δ` with the same cut rank, `SatCl`, and every `NoCopy` obligation. -/
theorem erase_right {c : Formula} {Γ Δ : List Formula} (t : SDer true Γ (c :: Δ))
    (hnot : ¬ Uses c t) (hnc : NoCopy c t) (hcl : SatCl t) :
    ∃ t' : SDer true Γ Δ, scrk t' = scrk t ∧ SatCl t' ∧
      ∀ d, NoCopy d t → NoCopy d t' :=
  erase_right_aux t Δ hnot hnc
    ⟨fun z hz => List.mem_cons_of_mem c hz, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr rfl
      · exact Or.inl hz⟩ hcl

/-- **The passive cut is eliminable outright, left form.**  If the *left* premise is
passive in the cut formula, the cut is deleted and the conclusion read off from the
erased left premise. -/
theorem cut_elim_of_notUses_left {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hnot : ¬ Uses a L) (hcl : SatCl (SDer.sCut rfl L R))
    (hn : NoCopyAll S (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ, scrk t' = scrk L ∧ SatCl t' ∧ NoCopyAll S t' := by
  have hpar := (satCl_cut rfl L R).mp hcl
  have hncL : NoCopy a L := (hpar.1 a (self_mem_sub a)).1
  have hnL : NoCopyAll S L := ((noCopyAll_cut_iff rfl L R).mp hn).1
  obtain ⟨t', hs, hc, htr⟩ := erase_right L hnot hncL hpar.2.1
  exact ⟨t', hs, hc, fun d hd => htr d (hnL d hd)⟩

/-- The step instance at a root cut whose *left* premise is passive. -/
theorem satClSStepAt_cut_of_notUses_left {k : Nat} {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hnot : ¬ Uses a L) (hS : SatClS S (SDer.sCut rfl L R)) (hkL : scrk L ≤ k) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨t', hs, hc, hn⟩ := cut_elim_of_notUses_left L R hnot hS.1 hS.2
  exact ⟨t', by omega, hc, hn⟩

/-- **The residual is exactly the essential-in-both cut.**  Every root cut is
eliminable outright unless the cut formula is essential in the left premise's right
context *and* in the right premise's left context. -/
theorem cut_passive_or_essential {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    ¬ Uses a L ∨ ¬ Uses a R ∨ (Uses a L ∧ Uses a R) := by
  by_cases hL : Uses a L
  · by_cases hR : Uses a R
    · exact Or.inr (Or.inr ⟨hL, hR⟩)
    · exact Or.inr (Or.inl hR)
  · exact Or.inl hL

end Scripture.Vedic.GbMDLCbB

