import Scripture.Vedic.GbMDLCbB
import Scripture.Vedic.GbMDLInputSat

/-!
# Layer 3 — GbMDL: erasure below the root, and the principal-clash component traces

`Scripture.Vedic.GbMDLCbB` eliminates a **root** cut outright whenever the cut
formula is passive in one of the premises (`cut_elim_of_notUses_right`,
`cut_elim_of_notUses_left`), via the component-directed trim `erase_left` /
`erase_right`, and leaves two items in its "What remains, exactly": (1) the
descent to cuts *below* the root, and (2) the component bookkeeping for the five
obligation principal clashes.  This module mechanizes both, and nothing else.

## §1. Descent into non-root cuts

`HasPassiveCut t` is a `Prop`-valued recursion on the derivation: some cut node
has its cut formula passive in the left premise (`¬ Uses a L`, the §16 shape) or
in the right premise (`¬ Uses a R`, the §13 shape), or a passive cut sits deeper
in a premise.  It mentions no formula and no component list, so it is the search
predicate of the descent.

`erasePassive_aux` is a size induction on the derivation, generalized over the
component list, that erases the **first** passive cut found by `HasPassiveCut`:

* the cut node itself is replaced by the erased premise (`erase_right` /
  `erase_left`), whose conclusion is the cut node's conclusion, whose cut rank
  is *exactly* the premise's, and which preserves `SatCl` and every `NoCopy`
  obligation;
* every other rebuild is tail-transparent: a re-fired rule keeps its explicit
  tail verbatim, so its `SatClS S` is exactly its old tail condition together
  with `SatClS S` of the replaced premise — this is `satClS_sImpL_iff`,
  `satClS_sImpR_iff`, `satClS_sFour_iff`, `satClS_sT_iff`, `satClS_sMon_iff`,
  `satClS_sD1_iff`, `satClS_sD2_iff`;
* a rebuilt `sCut` node on `a` needs `NoCopy b` of both premises for every
  `b ∈ sub a`, which `SatCl` at the parent cut already provides
  (`satClS_cut_iff`), and the descent supplies it on the replaced premise by
  running the induction hypothesis at the component list `S ++ sub a`
  (`noCopyAll_append_iff` weakens it back to `S` for the ancestor rebuilds).

The induction closes **unconditionally**: no class restriction (no analogue of
`GbMDLInputSat.BadCutFree`) is needed, and the cut rank only weakly decreases
(`scrk t' ≤ scrk t`).  `erase_first_passive` states the same result at the
interface of §13–§16 (`SatCl` plus `NoCopyAll S`); `erase_first_passive_at_cut`
records that the root shapes of those sections are its instances.

## §2. The trace discipline

`noCopyAll_sub_of_traceOK` — under the trace certificate `TraceOK S t`, the
component supplies the *whole* subformula closure of every cut formula of `t`
(`NoCopyAll (sub a) t` from `NoCopyAll S t` and `a ∈ cutForms t`).
`noCopy_sub_cut_of_traceOK` evaluates this at a cut node: `TraceOK` plus the
component at `SDer.sCut hc u v` yield the parent closure
`∀ b ∈ sub a, NoCopy b u ∧ NoCopy b v` — exactly the hypothesis that every
principal-clash bookkeeping theorem below consumes.  This is which side
re-supplies the cut formula's obligations: the parent cut node, through the trace.

## §3. Component bookkeeping for the principal clashes

The five obligation clashes (`smon_mon_clash`, `smon_d1_clash`,
`smon_d2_clash_of_mem`, `smon_d2_clash_of_second_eq`, `smon_d2_clash_of_eq` of
`GbMDLSatVariant`) and `sfour_st_clash` build their reducts from `SDer.merge`,
`SDer.congr` and `SDer.mono`, so `NoCopyAll` passes through the merge
(`noCopyAll_merge_iff`), the congruence (`noCopyAll_congr_iff`) and the
weakening (`noCopyAll_mono_iff`).  What the clashes do not record is the
component:

* `noCopyAll_smonMerged`, `noCopyAll_sd1Merged`, `noCopyAll_sd2Merged`
  — the re-fired obligation rule at the *merged* boxed context
  `boxes Γ₁ ++ boxes Γ₂`.  Its explicit tail is conjured from the two
  premises' conclusions, so its component is the conjunction of the three
  premises' components **and** of the new tail condition
  `∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂`.  That condition is not new data in the
  step: it is exactly the pair of tail conditions of the two parent
  `sMon`/`sD1`/`sD2` nodes (`tail_avoids_sMon`, `tail_avoids_sD1`,
  `tail_avoids_sD2` of `GbMDLCbB`), i.e. a projection of the parent cut's
  `NoCopyAll S` through `satClS_sMon_iff` / `satClS_sD1_iff` / `satClS_sD2_iff`
  (`GbMDLInputSat`).  The bookkeeping lemmas therefore take it in the split
  form `hS₁` (`boxes Γ₁`) and `hS₂` (`boxes Γ₂`) and join it by membership;
* `noCopyAll_sfour_st_clash` — `4`/`T` re-fires nothing: its reduct is a
  weakening of the retained merge on `b`, so no tail condition enters at all.

The six trace lemmas `smon_mon_clash_trace`, `smon_d1_clash_trace`,
`smon_d2_clash_of_mem_trace`, `smon_d2_clash_of_second_eq_trace`,
`smon_d2_clash_of_eq_trace`, `sfour_st_clash_trace` mirror the clashes and
`GbMDLCbB.nestedL_trace_closed` / `nestedR_trace_closed`: with the parent
closure (`hc1`/`hc2`/`hc3`, or `hcl`), the premises' `SatCl`, the premises'
components and the parent tail conditions, the reduct carries the clash's rank
bound **and** `SatCl` **and** the component `S`.  The `SatCl` halves are exactly
the §5 content of `GbMDLSatStep` (`smon_mon_clash_satCl`, `smon_d1_clash_satCl`,
`smon_d2_clash_of_mem_satCl`, `smon_d2_clash_of_second_eq_satCl`,
`smon_d2_clash_of_eq_satCl`, `sfour_st_clash_satCl`).

## What remains, exactly

1. **Iterating the descent.**  `erasePassive_aux` erases one passive cut and
   weakly decreases `scrk`; it does not construct a derivation free of passive
   cuts, and no measure strictly decreasing along it is supplied here.  `scrk`
   may stay equal: the deleted cut sat at rank
   `max (max (scrk L) (scrk R)) (rank a)` and the reduct keeps `scrk R`.
   A termination measure (a cut count that the deletion strictly decreases, e.g.
   `GbMDLInputSat.cutCount` if the erasure is proved to decrease it) is the exact
   missing ingredient for iterating §1 to a passive-cut-free derivation.
2. **The essential cuts are untouched.**  Cuts whose formula is `Uses` in both
   premises remain: the principal clashes are component-carrying now, but the
   commutation-into-a-deep-use shapes still meet the conjuring tails of
   `GbMDLCbB` §5 (`permuteL_sImpL_tail_leak`, `permuteL_sT_tail_leak`,
   `permuteR_sFour_tail_leak`, `permuteR_sImpR_tail_leak`).
3. **`SatClSStep` is not proved.**  This module supplies the passive-cut descent
   and the principal-clash component discipline; the rank step's remaining
   `→R` commutation residual (`GbMDLCbB.ImpRSplice`) is unchanged.

Build order for the rest of the step, from this module's interface:

1. `ImpRSplice` (`GbMDLCbB` §7) — the only commutation shape not covered by a
   deletion or a merge.
2. Iterate `erasePassive_aux` with a strictly decreasing measure, so that the
   rank step sees derivations with no passive cut.
3. Combine the six `*_trace` lemmas with `noCopy_sub_cut_of_traceOK` into the
   principal-clash instances of `GbMDLNestedCut.SatClSStep`, then compose with
   `GbMDLCbB.gderiv_of_satClSStep_and_inputSatCl`.

Axiom profile: every declaration uses only a subset of
`[propext, Quot.sound, Classical.choice]`; no `sorry`/`admit`/`axiom`/
`native_decide`.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLNonRoot

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCbB

/-! ## 1. Passive cuts below the root -/

/-- `HasPassiveCut t`: the derivation contains a cut node whose cut formula is
passive in one of its premises (`¬ Uses a` there), or a passive cut deeper in a
premise.  It is a pure `Prop` recursion: no witness formula, no component list. -/
def HasPassiveCut : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax _ _ => False
  | _, _, .botL _ => False
  | _, _, .sImpL _ _ s1 s2 => HasPassiveCut s1 ∨ HasPassiveCut s2
  | _, _, .sImpR _ _ s => HasPassiveCut s
  | _, _, .sFour _ _ s => HasPassiveCut s
  | _, _, .sT _ _ s => HasPassiveCut s
  | _, _, .sMon _ _ _ s1 s2 s3 => HasPassiveCut s1 ∨ HasPassiveCut s2 ∨ HasPassiveCut s3
  | _, _, .sD1 _ _ s => HasPassiveCut s
  | _, _, .sD2 _ _ _ s1 s2 s3 => HasPassiveCut s1 ∨ HasPassiveCut s2 ∨ HasPassiveCut s3
  | _, _, @SDer.sCut _ _ _ a _ u v =>
      (¬ Uses a u) ∨ (¬ Uses a v) ∨ HasPassiveCut u ∨ HasPassiveCut v

/-- The search predicate unfolds at a cut node: the node is passive on the left,
passive on the right, or a passive cut sits in one of the premises. -/
theorem hasPassiveCut_sCut_iff {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    (HasPassiveCut (SDer.sCut hc u v) ↔
      (¬ Uses a u) ∨ (¬ Uses a v) ∨ HasPassiveCut u ∨ HasPassiveCut v) :=
  Iff.rfl

/-- **The descent, at component-list granularity.**  A size induction on the
derivation that finds the first passive cut (`HasPassiveCut`), deletes it with
`erase_left`/`erase_right` when it is the node, and otherwise re-fires the rule
with the recursive reduct in place of the premise.  Every rebuild is
tail-transparent, and a rebuilt `sCut` on `a` obtains the cut obligation
`NoCopyAll (sub a)` of the replaced premise from the induction hypothesis run at
`S ++ sub a`. -/
theorem erasePassive_aux {Γ Δ : List Formula} (t : SDer true Γ Δ) :
    ∀ (S : List Formula), SatClS S t → HasPassiveCut t →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk t ∧ SatClS S t' := by
  induction t with
  | ax hp hq =>
      intro S _ h
      simp only [HasPassiveCut] at h
  | botL hb =>
      intro S _ h
      simp only [HasPassiveCut] at h
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro S hcl hpc
      rw [satClS_sImpL_iff] at hcl
      obtain ⟨htail, hcs1, hcs2⟩ := hcl
      rcases hpc with hpc1 | hpc2
      · obtain ⟨s1', hlt, hcs1'⟩ := ih1 S hcs1 hpc1
        refine ⟨SDer.sImpL hm hsub s1' s2, ?_, ?_⟩
        · simp only [scrk_sImpL]
          omega
        · rw [satClS_sImpL_iff]
          exact ⟨htail, hcs1', hcs2⟩
      · obtain ⟨s2', hlt, hcs2'⟩ := ih2 S hcs2 hpc2
        refine ⟨SDer.sImpL hm hsub s1 s2', ?_, ?_⟩
        · simp only [scrk_sImpL]
          omega
        · rw [satClS_sImpL_iff]
          exact ⟨htail, hcs1, hcs2'⟩
  | sImpR hm hsub s ih =>
      intro S hcl hpc
      rw [satClS_sImpR_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sImpR hm hsub s', ?_, ?_⟩
      · simp only [scrk_sImpR]
        omega
      · rw [satClS_sImpR_iff]
        exact ⟨htail, hcs'⟩
  | sFour hm hsub s ih =>
      intro S hcl hpc
      rw [satClS_sFour_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sFour hm hsub s', ?_, ?_⟩
      · simp only [scrk_sFour]
        omega
      · rw [satClS_sFour_iff]
        exact ⟨htail, hcs'⟩
  | sT hm hsub s ih =>
      intro S hcl hpc
      rw [satClS_sT_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sT hm hsub s', ?_, ?_⟩
      · simp only [scrk_sT]
        omega
      · rw [satClS_sT_iff]
        exact ⟨htail, hcs'⟩
  | sMon h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro S hcl hpc
      rw [satClS_sMon_iff] at hcl
      obtain ⟨htail, hc1, hc2, hc3⟩ := hcl
      rcases hpc with hpc1 | hrest
      · obtain ⟨P1', hlt, hc1'⟩ := ih1 S hc1 hpc1
        refine ⟨SDer.sMon h1 h2 hsub P1' P2 P3, ?_, ?_⟩
        · simp only [scrk_sMon]
          omega
        · rw [satClS_sMon_iff]
          exact ⟨htail, hc1', hc2, hc3⟩
      · rcases hrest with hpc2 | hpc3
        · obtain ⟨P2', hlt, hc2'⟩ := ih2 S hc2 hpc2
          refine ⟨SDer.sMon h1 h2 hsub P1 P2' P3, ?_, ?_⟩
          · simp only [scrk_sMon]
            omega
          · rw [satClS_sMon_iff]
            exact ⟨htail, hc1, hc2', hc3⟩
        · obtain ⟨P3', hlt, hc3'⟩ := ih3 S hc3 hpc3
          refine ⟨SDer.sMon h1 h2 hsub P1 P2 P3', ?_, ?_⟩
          · simp only [scrk_sMon]
            omega
          · rw [satClS_sMon_iff]
            exact ⟨htail, hc1, hc2, hc3'⟩
  | sD1 h1 hsub s ih =>
      intro S hcl hpc
      rw [satClS_sD1_iff] at hcl
      obtain ⟨htail, hcs⟩ := hcl
      obtain ⟨s', hlt, hcs'⟩ := ih S hcs hpc
      refine ⟨SDer.sD1 h1 hsub s', ?_, ?_⟩
      · simp only [scrk_sD1]
        omega
      · rw [satClS_sD1_iff]
        exact ⟨htail, hcs'⟩
  | sD2 h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro S hcl hpc
      rw [satClS_sD2_iff] at hcl
      obtain ⟨htail, hc1, hc2, hc3⟩ := hcl
      rcases hpc with hpc1 | hrest
      · obtain ⟨P1', hlt, hc1'⟩ := ih1 S hc1 hpc1
        refine ⟨SDer.sD2 h1 h2 hsub P1' P2 P3, ?_, ?_⟩
        · simp only [scrk_sD2]
          omega
        · rw [satClS_sD2_iff]
          exact ⟨htail, hc1', hc2, hc3⟩
      · rcases hrest with hpc2 | hpc3
        · obtain ⟨P2', hlt, hc2'⟩ := ih2 S hc2 hpc2
          refine ⟨SDer.sD2 h1 h2 hsub P1 P2' P3, ?_, ?_⟩
          · simp only [scrk_sD2]
            omega
          · rw [satClS_sD2_iff]
            exact ⟨htail, hc1, hc2', hc3⟩
        · obtain ⟨P3', hlt, hc3'⟩ := ih3 S hc3 hpc3
          refine ⟨SDer.sD2 h1 h2 hsub P1 P2 P3', ?_, ?_⟩
          · simp only [scrk_sD2]
            omega
          · rw [satClS_sD2_iff]
            exact ⟨htail, hc1, hc2, hc3'⟩
  | sCut hc u v ihu ihv =>
      rename_i a
      intro S hcl hpc
      rw [satClS_cut_iff hc u v] at hcl
      obtain ⟨hcob, hcsu, hcsv⟩ := hcl
      rcases hpc with hnotu | hrest
      · obtain ⟨hclu, hnSu⟩ := hcsu
        have hncu : NoCopy a u := (hcob a (self_mem_sub a)).1
        obtain ⟨u', hsu, hclu', hnu'⟩ := erase_right u hnotu hncu hclu
        exact ⟨u', by rw [scrk_sCut hc]; omega,
          hclu', fun d hd => hnu' d (hnSu d hd)⟩
      · rcases hrest with hnotv | hrest
        · obtain ⟨hclv, hnSv⟩ := hcsv
          have hn1 : NoCopy a v := (hcob a (self_mem_sub a)).2
          obtain ⟨v', hsv, hclv', hnv'⟩ := erase_left v hnotv hn1 hclv
          exact ⟨v', by rw [scrk_sCut hc]; omega,
            hclv', fun d hd => hnv' d (hnSv d hd)⟩
        · rcases hrest with hpu | hpv
          · have hcsu' : SatClS (S ++ sub a) u :=
              ⟨hcsu.1, (noCopyAll_append_iff u).mpr
                ⟨hcsu.2, fun b hb => (hcob b hb).1⟩⟩
            obtain ⟨u', hlt, hcu'⟩ := ihu (S ++ sub a) hcsu' hpu
            refine ⟨SDer.sCut hc u' v, ?_, ?_⟩
            · rw [scrk_sCut hc, scrk_sCut hc]
              omega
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
            · rw [scrk_sCut hc, scrk_sCut hc]
              omega
            · rw [satClS_cut_iff hc u v']
              refine ⟨fun b hb => ⟨(hcob b hb).1, ?_⟩, hcsu, ?_⟩
              · exact ((noCopyAll_append_iff v').mp hcv'.2).2 b hb
              · exact ⟨hcv'.1,
                  noCopyAll_of_imp v' (fun x hx => List.mem_append_left _ hx) hcv'.2⟩

/-- **The descent lemma.**  A derivation carrying `SatCl` and the component `S`
that contains a passive cut anywhere has a same-conclusion reduct of no larger
cut rank still carrying `SatCl` and the component: the first passive cut is
erased (`Uses`-passive in one premise), never commuted.  Since the theorem is
stated for an arbitrary component list, it preserves every `NoCopy` obligation
of the original in the only form in which that is true: per component list. -/
theorem erase_first_passive {Γ Δ : List Formula} (t : SDer true Γ Δ) {S : List Formula}
    (hcl : SatCl t) (hn : NoCopyAll S t) (hpc : HasPassiveCut t) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk t ∧ SatCl t' ∧ NoCopyAll S t' := by
  obtain ⟨t', hlt, hc'⟩ := erasePassive_aux t S ⟨hcl, hn⟩ hpc
  exact ⟨t', hlt, hc'.1, hc'.2⟩

/-- The root shapes of `GbMDLCbB` §13/§16 are instances of the descent: at a cut
node whose right premise is passive in the cut formula, `HasPassiveCut` holds by
the first disjunct of its cut clause. -/
theorem erase_first_passive_at_cut {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    {S : List Formula} (hcl : SatCl (SDer.sCut hc u v))
    (hn : NoCopyAll S (SDer.sCut hc u v)) (hnot : ¬ Uses a v) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ scrk (SDer.sCut hc u v) ∧ SatCl t' ∧
      NoCopyAll S t' :=
  erase_first_passive (SDer.sCut hc u v) hcl hn (Or.inr (Or.inl hnot))

/-! ## 2. The trace discipline: the parent cut re-supplies its cut obligations -/

/-- Under the trace certificate, the component supplies the whole subformula
closure of any cut formula of the derivation. -/
theorem noCopyAll_sub_of_traceOK {Γ Δ : List Formula} {S : List Formula}
    {t : SDer true Γ Δ} {a : Formula} (htr : TraceOK S t) (ha : a ∈ cutForms t)
    (hn : NoCopyAll S t) : NoCopyAll (sub a) t :=
  noCopyAll_of_imp t (fun x hx => htr a ha x hx) hn

/-- **The trace discipline at a cut node.**  `TraceOK S` and the component at
`SDer.sCut hc u v` yield the parent closure `∀ b ∈ sub a, NoCopy b u ∧
NoCopy b v`, together with the component at both premises.  These are exactly
the hypotheses that the principal-clash bookkeeping lemmas consume, and the exact
sense in which the parent cut re-supplies the cut formula's obligations. -/
theorem noCopy_sub_cut_of_traceOK {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    {S : List Formula} (htr : TraceOK S (SDer.sCut hc u v))
    (hn : NoCopyAll S (SDer.sCut hc u v)) :
    (∀ b ∈ sub a, NoCopy b u ∧ NoCopy b v) ∧ NoCopyAll S u ∧ NoCopyAll S v := by
  have ha : a ∈ cutForms (SDer.sCut hc u v) := by
    rw [cutForms_sCut]
    exact List.mem_cons_self
  have hsub : NoCopyAll (sub a) (SDer.sCut hc u v) := noCopyAll_sub_of_traceOK htr ha hn
  obtain ⟨hu, hv⟩ := (noCopyAll_cut_iff hc u v).mp hsub
  obtain ⟨hnsu, hnsv⟩ := (noCopyAll_cut_iff hc u v).mp hn
  exact ⟨fun b hb => ⟨hu b hb, hv b hb⟩, hnsu, hnsv⟩

/-! ## 3. Component bookkeeping for the principal clashes -/

theorem noCopyAll_merge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula} {S : List Formula}
    {s1 : SDer true Γ₁ (a :: Δ₁)} {s2 : SDer true (a :: Γ₂) Δ₂}
    (h1 : NoCopyAll S s1) (h2 : NoCopyAll S s2) : NoCopyAll S (SDer.merge s1 s2) :=
  (noCopyAll_merge_iff s1 s2).mpr ⟨h1, h2⟩

theorem noCopyAll_smonL3Weaken {S : List Formula} {Γ₁ Γ₂ : List Formula}
    {ψ χ : Formula} {L3 : SDer true (χ :: boxes Γ₁) [ψ]} (h : NoCopyAll S L3) :
    NoCopyAll S (smonL3Weaken (Γ₂ := Γ₂) L3) :=
  (noCopyAll_mono_iff L3 _ _).mpr h

/-- The re-fired `Mon` at the merged boxed context: its component is the three
premises' components together with the new tail condition on
`boxes Γ₁ ++ boxes Γ₂`. -/
theorem noCopyAll_smonMerged {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂)
    (h2 : Formula.ob θ χ ∈ Δ)
    {P1 : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) [θ]}
    {P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ]}
    {P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]}
    (hS : ∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂)
    (hP1 : NoCopyAll S P1) (hP2 : NoCopyAll S P2) (hP3 : NoCopyAll S P3) :
    NoCopyAll S (smonMerged (Δ := Δ) h1 h2 P1 P2 P3) := by
  intro z hz
  simp only [smonMerged, NoCopy]
  exact ⟨hS z hz, hP1 z hz, hP2 z hz, hP3 z hz⟩

/-- The re-fired `D₁` at the merged boxed context. -/
theorem noCopyAll_sd1Merged {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ : Formula} (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂)
    {P : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []}
    (hS : ∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂) (hP : NoCopyAll S P) :
    NoCopyAll S (sd1Merged (Δ := Δ) h1 P) := by
  intro z hz
  simp only [sd1Merged, NoCopy]
  exact ⟨hS z hz, hP z hz⟩

/-- The re-fired `D₂` at the merged boxed context. -/
theorem noCopyAll_sd2Merged {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂)
    (h2 : Formula.ob θ χ ∈ Γ₁ ++ Γ₂)
    {P1 : SDer true (φ :: θ :: boxes Γ₁ ++ boxes Γ₂) []}
    {P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ]}
    {P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]}
    (hS : ∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂)
    (hP1 : NoCopyAll S P1) (hP2 : NoCopyAll S P2) (hP3 : NoCopyAll S P3) :
    NoCopyAll S (sd2Merged (Δ := Δ) h1 h2 P1 P2 P3) := by
  intro z hz
  simp only [sd2Merged, NoCopy]
  exact ⟨hS z hz, hP1 z hz, hP2 z hz, hP3 z hz⟩

/-- Joins the two parent-node tail conditions into the merged boxed context. -/
theorem tailAvoid_append {S Γ₁ Γ₂ : List Formula}
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂) :
    ∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂ := by
  intro z hz hmem
  rcases List.mem_append.mp hmem with h | h
  · exact hS₁ z hz h
  · exact hS₂ z hz h

/-- **`Mon`/`Mon` component bookkeeping.**  The retained merges on `θ`, `χ`
and (after the third `sMon` premise is weakened) `χ` re-supply the premises'
components; the only new demand is the merged boxed tail, supplied here in split
form as the two parent tails `boxes Γ₁`, `boxes Γ₂`. -/
theorem noCopyAll_smon_mon_clash {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ' χ' : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {L2 : SDer true (ψ :: boxes Γ₁) [χ]}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]}
    (hΔ₂ : Formula.ob θ' χ' ∈ Δ)
    {R1 : SDer true (θ :: boxes Γ₂) [θ']}
    {R2 : SDer true (χ :: boxes Γ₂) [χ']}
    {R3 : SDer true (χ' :: boxes Γ₂) [χ]}
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    NoCopyAll S (smonMerged (Δ := Δ) (List.mem_append_left _ hΓ₁) hΔ₂
      (SDer.merge L1 R1) (SDer.merge L2 R2)
      (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
        (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx))) :=
  noCopyAll_smonMerged _ _ (tailAvoid_append hS₁ hS₂)
    (noCopyAll_merge hnL1 hnR1)
    (noCopyAll_merge hnL2 hnR2)
    ((noCopyAll_mono_iff _ _ _).mpr
      (noCopyAll_merge hnR3 (noCopyAll_smonL3Weaken hnL3)))

/-- **`Mon`/`D₁` component bookkeeping.** -/
theorem noCopyAll_smon_d1_clash {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {R1 : SDer true (θ :: boxes Γ₂) []}
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnR1 : NoCopyAll S R1) :
    NoCopyAll S (sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
      (SDer.merge L1 R1)) :=
  noCopyAll_sd1Merged _ (tailAvoid_append hS₁ hS₂) (noCopyAll_merge hnL1 hnR1)

/-- **`Mon`/`D₂` component bookkeeping, second principal in the tail.** -/
theorem noCopyAll_smon_d2_clash_of_mem {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ₂ χ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {L2 : SDer true (ψ :: boxes Γ₁) [χ]}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]}
    (hΓ₂ : Formula.ob θ₂ χ₂ ∈ Γ₂)
    {R1 : SDer true (θ :: θ₂ :: boxes Γ₂) []}
    {R2 : SDer true (χ :: boxes Γ₂) [χ₂]}
    {R3 : SDer true (χ₂ :: boxes Γ₂) [χ]}
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    NoCopyAll S (sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
      (List.mem_append_right _ hΓ₂)
      (SDer.mono (SDer.merge L1 R1)
        (subset_cons_append_cons (A := boxes Γ₁) (c := θ₂) (d := φ)) (fun _ hx => hx))
      (SDer.merge L2 R2)
      (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
        (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx))) :=
  noCopyAll_sd2Merged _ _ (tailAvoid_append hS₁ hS₂)
    ((noCopyAll_mono_iff _ _ _).mpr (noCopyAll_merge hnL1 hnR1))
    (noCopyAll_merge hnL2 hnR2)
    ((noCopyAll_mono_iff _ _ _).mpr
      (noCopyAll_merge hnR3 (noCopyAll_smonL3Weaken hnL3)))

/-- **`Mon`/`D₂` component bookkeeping, cut formula as second principal.** -/
theorem noCopyAll_smon_d2_clash_of_second_eq {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ φ₂ ψ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {L2 : SDer true (ψ :: boxes Γ₁) [χ]}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]}
    (hΓ₂ : Formula.ob φ₂ ψ₂ ∈ Γ₂)
    {R1 : SDer true (φ₂ :: θ :: boxes Γ₂) []}
    {R2 : SDer true (ψ₂ :: boxes Γ₂) [χ]}
    {R3 : SDer true (χ :: boxes Γ₂) [ψ₂]}
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    NoCopyAll S (sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
      (List.mem_append_right _ hΓ₂)
      (SDer.mono
        (SDer.merge L1
          (SDer.congr R1 (fun x => mem_cons_swap φ₂ θ (boxes Γ₂) x) (fun _ => Iff.rfl)))
        (subset_cons_append_cons (A := boxes Γ₁) (c := φ₂) (d := φ)) (fun _ hx => hx))
      (SDer.merge L2 R3)
      (SDer.mono (SDer.merge R2 (smonL3Weaken (Γ₂ := Γ₂) L3))
        (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx))) :=
  noCopyAll_sd2Merged _ _ (tailAvoid_append hS₁ hS₂)
    ((noCopyAll_mono_iff _ _ _).mpr
      (noCopyAll_merge hnL1
        ((noCopyAll_congr_iff R1 (fun x => mem_cons_swap φ₂ θ (boxes Γ₂) x)
          (fun _ => Iff.rfl)).mpr hnR1)))
    (noCopyAll_merge hnL2 hnR3)
    ((noCopyAll_mono_iff _ _ _).mpr
      (noCopyAll_merge hnR2 (noCopyAll_smonL3Weaken hnL3)))

/-- **`Mon`/`D₂` component bookkeeping, both principals the cut formula.** -/
theorem noCopyAll_smon_d2_clash_of_eq {S : List Formula} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {R1 : SDer true (θ :: θ :: boxes Γ₂) []}
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnR1 : NoCopyAll S R1) :
    NoCopyAll S (sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
      (SDer.mono
        (SDer.merge L1
          (SDer.congr (SDer.merge L1 R1)
            (fun x => mem_cons_append_cons (A := boxes Γ₁) (B := boxes Γ₂)
              (c := φ) (d := θ) x) (fun _ => Iff.rfl)))
        (subset_cons_append_self (A := boxes Γ₁) (c := φ)) (fun _ hx => hx))) :=
  noCopyAll_sd1Merged _ (tailAvoid_append hS₁ hS₂)
    ((noCopyAll_mono_iff _ _ _).mpr
      (noCopyAll_merge hnL1
        ((noCopyAll_congr_iff (SDer.merge L1 R1)
          (fun x => mem_cons_append_cons (A := boxes Γ₁) (B := boxes Γ₂)
            (c := φ) (d := θ) x) (fun _ => Iff.rfl)).mpr
          (noCopyAll_merge hnL1 hnR1))))

/-- **`4`/`T` component bookkeeping.**  The reduct is a weakening of the
retained merge on `b`; no explicit tail is conjured, so no tail condition
enters. -/
theorem noCopyAll_sfour_st_clash {S : List Formula} {Γ₁ Γ₂ Δ₁ Δ₂ T₂ : List Formula}
    {b : Formula} {A : SDer true (boxes Γ₁) [b]} {B : SDer true (b :: T₂) Δ₂}
    (hΓ : ∀ z ∈ boxes Γ₁ ++ T₂, z ∈ Γ₁ ++ Γ₂)
    (hΔ : ∀ z ∈ Δ₂, z ∈ Δ₁ ++ Δ₂)
    (hA : NoCopyAll S A) (hB : NoCopyAll S B) :
    NoCopyAll S (SDer.mono (SDer.merge A B) hΓ hΔ) :=
  noCopyAll_mono (SDer.merge A B) (noCopyAll_merge hA hB) hΓ hΔ

/-! ### The six component-trace lemmas -/

/-- **`Mon`/`Mon` trace**: rank bound, `SatCl` and the component. -/
theorem smon_mon_clash_trace {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ' χ' : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΔ₂ : Formula.ob θ' χ' ∈ Δ)
    (R1 : SDer true (θ :: boxes Γ₂) [θ'])
    (R2 : SDer true (χ :: boxes Γ₂) [χ'])
    (R3 : SDer true (χ' :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkL2 : scrk L2 ≤ k) (hcrkL3 : scrk L3 ≤ k)
    (hcrkR1 : scrk R1 ≤ k) (hcrkR2 : scrk R2 ≤ k) (hcrkR3 : scrk R3 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hclL1 : SatCl L1) (hclL2 : SatCl L2) (hclL3 : SatCl L3)
    (hclR1 : SatCl R1) (hclR2 : SatCl R2) (hclR3 : SatCl R3)
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatCl t ∧ NoCopyAll S t := by
  refine ⟨smonMerged (Δ := Δ) (List.mem_append_left _ hΓ₁) hΔ₂
    (SDer.merge L1 R1) (SDer.merge L2 R2)
    (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
      (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx)), ?_, ?_, ?_⟩
  · have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
    have hχ : rank χ ≤ k := by rw [rank_ob] at hk; omega
    rw [scrk_smonMerged]
    simp only [scrk_mono, scrk_merge, scrk_smonL3Weaken]
    omega
  · exact smon_mon_clash_satCl hΓ₁ hΔ₂ hc1 hc2 hc3 hclL1 hclL2 hclL3
      hclR1 hclR2 hclR3
  · exact noCopyAll_smon_mon_clash hΓ₁ hΔ₂ hS₁ hS₂ hnL1 hnL2 hnL3 hnR1 hnR2 hnR3

/-- **`Mon`/`D₁` trace**: rank bound, `SatCl` and the component. -/
theorem smon_d1_clash_trace {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (R1 : SDer true (θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkR1 : scrk R1 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hclL1 : SatCl L1) (hclR1 : SatCl R1)
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnR1 : NoCopyAll S R1) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatCl t ∧ NoCopyAll S t := by
  refine ⟨sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
    (SDer.merge L1 R1), ?_, ?_, ?_⟩
  · have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
    rw [scrk_sd1Merged, scrk_merge]
    omega
  · exact smon_d1_clash_satCl hΓ₁ hc1 hclL1 hclR1
  · exact noCopyAll_smon_d1_clash hΓ₁ hS₁ hS₂ hnL1 hnR1

/-- **`Mon`/`D₂` trace (second principal in the tail)**. -/
theorem smon_d2_clash_of_mem_trace {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ₂ χ₂ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob θ₂ χ₂ ∈ Γ₂)
    (R1 : SDer true (θ :: θ₂ :: boxes Γ₂) [])
    (R2 : SDer true (χ :: boxes Γ₂) [χ₂])
    (R3 : SDer true (χ₂ :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkL2 : scrk L2 ≤ k) (hcrkL3 : scrk L3 ≤ k)
    (hcrkR1 : scrk R1 ≤ k) (hcrkR2 : scrk R2 ≤ k) (hcrkR3 : scrk R3 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hclL1 : SatCl L1) (hclL2 : SatCl L2) (hclL3 : SatCl L3)
    (hclR1 : SatCl R1) (hclR2 : SatCl R2) (hclR3 : SatCl R3)
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatCl t ∧ NoCopyAll S t := by
  refine ⟨sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
    (List.mem_append_right _ hΓ₂)
    (SDer.mono (SDer.merge L1 R1)
      (subset_cons_append_cons (A := boxes Γ₁) (c := θ₂) (d := φ)) (fun _ hx => hx))
    (SDer.merge L2 R2)
    (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
      (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx)), ?_, ?_, ?_⟩
  · have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
    have hχ : rank χ ≤ k := by rw [rank_ob] at hk; omega
    rw [scrk_sd2Merged]
    simp only [scrk_mono, scrk_merge, scrk_smonL3Weaken]
    omega
  · exact smon_d2_clash_of_mem_satCl hΓ₁ hΓ₂ hc1 hc2 hc3 hclL1 hclL2 hclL3
      hclR1 hclR2 hclR3
  · exact noCopyAll_smon_d2_clash_of_mem hΓ₁ hΓ₂ hS₁ hS₂ hnL1 hnL2 hnL3 hnR1 hnR2 hnR3

/-- **`Mon`/`D₂` trace (cut formula as second principal)**. -/
theorem smon_d2_clash_of_second_eq_trace {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ φ₂ ψ₂ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob φ₂ ψ₂ ∈ Γ₂)
    (R1 : SDer true (φ₂ :: θ :: boxes Γ₂) [])
    (R2 : SDer true (ψ₂ :: boxes Γ₂) [χ])
    (R3 : SDer true (χ :: boxes Γ₂) [ψ₂])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkL2 : scrk L2 ≤ k) (hcrkL3 : scrk L3 ≤ k)
    (hcrkR1 : scrk R1 ≤ k) (hcrkR2 : scrk R2 ≤ k) (hcrkR3 : scrk R3 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hclL1 : SatCl L1) (hclL2 : SatCl L2) (hclL3 : SatCl L3)
    (hclR1 : SatCl R1) (hclR2 : SatCl R2) (hclR3 : SatCl R3)
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatCl t ∧ NoCopyAll S t := by
  refine ⟨sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
    (List.mem_append_right _ hΓ₂)
    (SDer.mono
      (SDer.merge L1
        (SDer.congr R1 (fun x => mem_cons_swap φ₂ θ (boxes Γ₂) x) (fun _ => Iff.rfl)))
      (subset_cons_append_cons (A := boxes Γ₁) (c := φ₂) (d := φ)) (fun _ hx => hx))
    (SDer.merge L2 R3)
    (SDer.mono (SDer.merge R2 (smonL3Weaken (Γ₂ := Γ₂) L3))
      (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx)), ?_, ?_, ?_⟩
  · have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
    have hχ : rank χ ≤ k := by rw [rank_ob] at hk; omega
    rw [scrk_sd2Merged]
    simp only [scrk_congr, scrk_mono, scrk_merge, scrk_smonL3Weaken]
    omega
  · exact smon_d2_clash_of_second_eq_satCl hΓ₁ hΓ₂ hc1 hc2 hc3 hclL1 hclL2 hclL3
      hclR1 hclR2 hclR3
  · exact noCopyAll_smon_d2_clash_of_second_eq hΓ₁ hΓ₂ hS₁ hS₂ hnL1 hnL2 hnL3
      hnR1 hnR2 hnR3

/-- **`Mon`/`D₂` trace (both principals the cut formula)**. -/
theorem smon_d2_clash_of_eq_trace {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (R1 : SDer true (θ :: θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkR1 : scrk R1 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hclL1 : SatCl L1) (hclR1 : SatCl R1)
    (hS₁ : ∀ z ∈ S, z ∉ boxes Γ₁) (hS₂ : ∀ z ∈ S, z ∉ boxes Γ₂)
    (hnL1 : NoCopyAll S L1) (hnR1 : NoCopyAll S R1) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatCl t ∧ NoCopyAll S t := by
  refine ⟨sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
    (SDer.mono
      (SDer.merge L1
        (SDer.congr (SDer.merge L1 R1)
          (fun x => mem_cons_append_cons (A := boxes Γ₁) (B := boxes Γ₂)
            (c := φ) (d := θ) x) (fun _ => Iff.rfl)))
      (subset_cons_append_self (A := boxes Γ₁) (c := φ)) (fun _ hx => hx)), ?_, ?_, ?_⟩
  · have hθ : rank θ ≤ k := by rw [rank_ob] at hk; omega
    rw [scrk_sd1Merged]
    simp only [scrk_congr, scrk_mono, scrk_merge]
    omega
  · exact smon_d2_clash_of_eq_satCl hΓ₁ hc1 hclL1 hclR1
  · exact noCopyAll_smon_d2_clash_of_eq hΓ₁ hS₁ hS₂ hnL1 hnR1

/-- **`4`/`T` trace**: the retained cut on `b`, then weakening, at
`max (max (scrk A) (scrk B)) (rank b)`. -/
theorem sfour_st_clash_trace {Γ₁ Γ₂ Δ₁ Δ₂ T₂ : List Formula} {b : Formula}
    {S : List Formula}
    (A : SDer true (boxes Γ₁) [b]) (B : SDer true (b :: T₂) Δ₂)
    (hT : ∀ z ∈ T₂, z ∈ Γ₂)
    (hcl : ∀ c ∈ sub (Formula.box b), NoCopy c A ∧ NoCopy c B)
    (hclA : SatCl A) (hclB : SatCl B)
    (hnA : NoCopyAll S A) (hnB : NoCopyAll S B) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂),
      scrk t ≤ max (max (scrk A) (scrk B)) (rank b) ∧ SatCl t ∧ NoCopyAll S t := by
  refine ⟨SDer.mono (SDer.merge A B) ?_ ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact List.mem_append_left _ (mem_boxes.mp hz).1
    · exact List.mem_append_right _ (hT z hz)
  · intro z hz
    exact List.mem_append_right _ hz
  · rw [scrk_mono, scrk_merge]
    omega
  · exact satCl_mono (Γ' := Γ₁ ++ Γ₂) (Δ' := Δ₁ ++ Δ₂)
      _ (sfour_st_clash_satCl (Γ₂ := Γ₂) (Δ₁ := Δ₁) hcl hclA hclB) _ _
  · exact noCopyAll_sfour_st_clash
      (fun z hz => by
        rcases List.mem_append.mp hz with hz | hz
        · exact List.mem_append_left _ (mem_boxes.mp hz).1
        · exact List.mem_append_right _ (hT z hz))
      (fun z hz => List.mem_append_right _ hz) hnA hnB

end Scripture.Vedic.GbMDLNonRoot

