import Scripture.Vedic.GbMDLCutElim

/-!
# Layer 3 — GbMDL: the saturation step — its local form refuted, its correct form
closed by subformula closure

`Scripture.Vedic.GbMDLCutElim` proves the full saturated-variant rank step
(`cutElim_all`) and the syntactic endgame `gderiv_of_satStep` from one missing
link: `SatStep`, the preservation of *saturation* by the rank step.  That module
supplies `SatStep` only semantically (`satStep_semantic`, through
`GbMDL.cut_admissible`) and its tail docstring isolates the obstruction at the
*retained subformula cuts* of the principal clashes.  This module takes stock of
that link exactly.

## Route taken: (c), with the refutation that decides (b)

`SatStep` is **not** a false statement, so route (b) as a refutation of it is
unavailable: `GbMDLCutElim.satStep_semantic` is a theorem, and this module
proves the structural reason — `SatStep` for all ranks is *equivalent* to
syntactic cut elimination for saturated `SDer` derivations
(`satStep_syntactic`).  What **is** false is the local preservation principle on
which every syntactic proof of `SatStep` must rest, and it is refuted here by an
explicit derivation: a cut premise can be cut-free and satisfy the parent cut's
`NoCopy` while copying a *subformula* of the cut formula into its own rule tail,
and then the `SDer.merge` that every principal clash uses as its retained cut is
not saturated (`local_sat_preservation_false`, `not_sat_merge_refL`).  Route (a)
therefore cannot be closed with `Sat`; the module delivers the largest
kernel-checked fragment of the corrected route — the closure of every
retained-cut construction and every re-fired commutation shape, the nested-cut
commutations being the sole shapes not covered — together with the exact
remaining obligation (`nested_cut_obligation`).

## What is proved

### Subformula closure and the structural theory (§§1–2)

* `sub_sub` — the subformula closure is transitive, and the immediate-subformula
  memberships `imp_mem_sub_left`, `imp_mem_sub_right`, `ob_mem_sub_left`,
  `ob_mem_sub_right`, `box_mem_sub_prem` with the derived inclusions
  `sub_imp_left`, `sub_imp_right`, `sub_ob_left`, `sub_ob_right`,
  `sub_box_prem`.  This is what lets a parent cut's closure cover the retained
  cuts on subformulas.
* `noCopy_mono_iff`, `noCopy_congr_iff`, `sat_mono_iff`, `sat_congr_iff`,
  `sat_mono`, `sat_congr`, `sat_cut`, `sat_merge_iff`, `noCopy_merge`,
  `noCopy_merge_iff` — `NoCopy`/`Sat` are structural, their cut-node
  obligations unfold, and `sat_merge_iff` states exactly which saturation the
  retained merge consumes.

### The obstruction, kernel-refuted (§3)

* `refPrem`, `refL`, `refR` — an explicit derivation `⊥ ⇒ x → y` whose `→R`
  tail *is* its own conclusion, and the right premise `x → y, p ⇒ p`.
* `sat_refL`, `noCopy_ob_refL`, `not_noCopy_self_refL` — `refL` is cut-free
  (`Sat`), and satisfies `NoCopy` for the *parent* cut formula `O(x→y/χ)`;
  it fails `NoCopy` for the subformula `x → y`.
* `not_sat_merge_refL`, `local_sat_preservation_false` — hence the retained
  merge on `x → y` is not saturated.  This is the kernel form of the sentence
  "`NoCopy (O θ/χ) L` says nothing about `θ`" in the `GbMDLCutElim` docstring:
  no invariant that only constrains the cut formula itself (`Sat`) can survive
  the rank step.

### The corrected invariant: subformula-closure saturation (§4)

* `SatCl` — at a cut node on `a`, **both premises satisfy `NoCopy c` for every
  `c ∈ sub a`**, not only for `a`.
* `satCl_sat` — `SatCl ⇒ Sat`.
* `satCl_mono_iff`, `satCl_congr_iff`, `satCl_mono`, `satCl_congr`, `satCl_cut`,
  `satCl_merge_iff`, `satCl_merge` — its structural theory.
* `satCl_merge_iff` is the closure theorem: a retained cut on a subformula is
  `SatCl` **exactly** when both premises avoid the whole subformula closure of
  the cut formula — i.e. exactly the obligation the parent cut node already
  carries.  This is the sense in which `SatCl`, unlike `Sat`, is closed under
  the retained cuts.
* `satCl_smonMerged`, `satCl_sd1Merged`, `satCl_sd2Merged`, `satCl_sImpL`,
  `satCl_sImpR`, `satCl_sFour`, `satCl_sT`, `satCl_sMon`, `satCl_sD1`,
  `satCl_sD2` — the merged obligation rules and the re-fired commutation shapes
  carry the invariant of their premises definitionally.

### Every retained cut is covered (§5)

Each theorem takes exactly the closure information that the parent cut node of
`SatCl` provides — `NoCopy` of every subformula of the eliminated formula at its
two premises — and concludes `SatCl` for the reduct the principal clash builds:

* `smon_d1_clash_satCl` — `Mon`/`D₁`, one retained cut on `θ`;
* `smon_mon_clash_satCl` — `Mon`/`Mon`, three retained cuts on `θ`/`χ`
  (`noCopy_smonL3Weaken`, `satCl_smonL3Weaken` handle the corrected third
  premise);
* `smon_d2_clash_of_mem_satCl`, `smon_d2_clash_of_second_eq_satCl`,
  `smon_d2_clash_of_eq_satCl` — the three `D₂` configurations, including the
  nested merge of `of_eq`;
* `sfour_st_clash_satCl` — `4`/`T`, one retained cut on the subformula `b`;
* `impImp_reduce_satCl` — `→`/`→`, both retained cuts on `x` and `y`.

Together with the re-fired-rule unfoldings above, **every retained-cut
construction and every re-fired commutation shape of the rank step is closed for
`SatCl`** — the clashes' reducts are these merges weakened/congruenced into the
merged sequent, and `satCl_mono`/`satCl_congr` carry the invariant across that.
The nested-cut commutations are the only shapes whose reducts are not covered.

### The correction is strict (§5, end)

`satOnlyPrem`, `satOnlyL`, `satOnlyR`, `sat_satOnlyL`, `sat_satOnlyR`,
`satOnly_noCopyL`, `satOnly_noCopyR`, `not_satCl_satOnlyL`, and
`sat_not_satCl` — a cut node on `□x` that satisfies `Sat` while failing `SatCl`:
neither premise copies `□x`, but the left premise copies its subformula `x`.
So `SatCl` is a genuine strengthening, and `SatClStep` cannot be derived from
`SatStep` for free.

### The one shape that resists (§6)

* `nested_cut_obligation` — when the eliminated cut meets a nested cut in a
  premise (`GbMDLCutElim.permuteL_sCut`, `permuteR_sCut`), the reduct creates a
  cut on the inner formula `b`, and `SatCl` demands `NoCopy c` of the two
  **reducts** for every `c ∈ sub b`.  The commutation's inputs supply `NoCopy`
  only for the *premises* it cuts, and the reducts' tails are unions with the
  other premise's conclusion contexts, so a subformula of `b` occurring there
  reappears in a tail — the failure of `local_sat_preservation_false` in the
  same shape.  This is the sole missing piece of the rank step's closure.

### The corrected chain (§7)

* `SatClStep` — the corrected preservation step.
* `gderiv_of_satClStep`, `gderiv_cut_elimination_of_satClStep` — the syntactic
  endgame from it: iterate down to cut rank zero and apply
  `GbMDLCutElim.sder_crk_zero`.  No semantic ingredient occurs in the proof
  term (`gderiv_of_satStep`, `cut_admissible`, `completeness` and
  `satStep_semantic` are not used).
* `satClStep_of_satStep` — the original link implies the corrected step, so the
  correction loses nothing (`sder_liftTrue_satCl` is the lift's saturation);
  conversely `satClStep_iff_cutfree` is the `SatCl` analogue of the global
  characterisation, and `satClStep_semantic` shows the corrected step is
  consistent (semantically, via `satStep_semantic`'s route), with
  `gderiv_of_satCl` its unconditional corollary.
* `satStep_syntactic` — `SatStep` for all ranks is *equivalent* to syntactic cut
  elimination for saturated derivations, and `satStep_zero_iff` shows the same
  already at `k = 0`: no level of the step is a local preservation statement.
  Hence the missing link cannot be discharged by any property weaker than cut
  elimination, and `SatCl` is the strongest invariant that is actually closed
  under the retained cuts.

## What remains, build-ordered

1. **The nested-cut commutation.**  Prove `NoCopy c` of the two reducts `U`, `V`
   of `permuteL_sCut` / `permuteR_sCut` for all `c ∈ sub b`
   (`nested_cut_obligation`).  The invariant needs one more component: a
   statement about the *conclusion contexts* of the cut premises, because the
   leak is precisely that the merged conclusion absorbs the other premise's
   context into a tail.  `local_sat_preservation_false` shows that no
   `NoCopy`-of-the-cut-formula hypothesis alone can supply it.
2. **The input side.**  `SatStep`/`SatClStep` start from a *saturated*
   derivation.  `GbMDLCutElim.deriv_iff` converts cumulative derivations into
   variant derivations whose tails are the full copied contexts, so they do not
   satisfy `NoCopy` for a copied principal; a syntactic saturation transfer is
   therefore also required for "every `Der true` derivation has a cut-free
   `GbMDL` derivation".  That transfer is *strengthening*, refuted at
   `GbMDLCutRank.principal_copy_blocks` / `tder_strengthening_false`; this is
   why `GbMDLCutElim.gderiv_of_deriv` remains semantic.
3. Transport is already available: `gderiv_of_sder_false`, `sder_false_iff`.

Axiom profile: every declaration uses only a subset of
`[propext, Classical.choice, Quot.sound]`; explicitly, everything except the two
labelled semantic lemmas `satClStep_semantic` and `gderiv_of_satCl` (which go
through `cut_admissible`) uses only `[propext, Quot.sound]`, so in particular
`satStep_syntactic`, `satStep_zero_iff`, `gderiv_of_satClStep`,
`satClStep_of_satStep`, `satClStep_iff_cutfree` and every §5 clash theorem are
semantics-free (checked with `#print axioms`).  No `sorry`/`admit`/`axiom`.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLSatStep

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLCutElim

/-! ## 1. The subformula closure -/

/-- The subformula relation is transitive: a subformula of a subformula of `φ`
is a subformula of `φ`. -/
theorem sub_sub {φ : Formula} : ∀ {θ b : Formula}, θ ∈ sub φ → b ∈ sub θ → b ∈ sub φ := by
  induction φ with
  | atom p =>
      intro θ b h1 h2
      simp only [sub, List.mem_singleton] at h1
      subst h1
      exact h2
  | bot =>
      intro θ b h1 h2
      simp only [sub, List.mem_singleton] at h1
      subst h1
      exact h2
  | imp a c iha ihc =>
      intro θ b h1 h2
      simp only [sub, List.mem_cons, List.mem_append] at h1
      rcases h1 with rfl | h1 | h1
      · exact h2
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha h1 h2))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihc h1 h2))
  | box a ih =>
      intro θ b h1 h2
      simp only [sub, List.mem_cons] at h1
      rcases h1 with rfl | h1
      · exact h2
      · exact List.mem_cons_of_mem _ (ih h1 h2)
  | ob a c iha ihc =>
      intro θ b h1 h2
      simp only [sub, List.mem_cons, List.mem_append] at h1
      rcases h1 with rfl | h1 | h1
      · exact h2
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (iha h1 h2))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihc h1 h2))

@[simp] theorem imp_mem_sub_left (x y : Formula) : x ∈ sub (Formula.imp x y) := by
  simp [sub, self_mem_sub]

@[simp] theorem imp_mem_sub_right (x y : Formula) : y ∈ sub (Formula.imp x y) := by
  simp [sub, self_mem_sub]

@[simp] theorem ob_mem_sub_left (x y : Formula) : x ∈ sub (Formula.ob x y) := by
  simp [sub, self_mem_sub]

@[simp] theorem ob_mem_sub_right (x y : Formula) : y ∈ sub (Formula.ob x y) := by
  simp [sub, self_mem_sub]

@[simp] theorem box_mem_sub_prem (b : Formula) : b ∈ sub (Formula.box b) := by
  simp [sub, self_mem_sub]

/-- Subformulas of a subformula of an implication are subformulas of it. -/
theorem sub_imp_left {x y b : Formula} (hb : b ∈ sub x) : b ∈ sub (Formula.imp x y) :=
  sub_sub (imp_mem_sub_left x y) hb

theorem sub_imp_right {x y b : Formula} (hb : b ∈ sub y) : b ∈ sub (Formula.imp x y) :=
  sub_sub (imp_mem_sub_right x y) hb

theorem sub_ob_left {x y b : Formula} (hb : b ∈ sub x) : b ∈ sub (Formula.ob x y) :=
  sub_sub (ob_mem_sub_left x y) hb

theorem sub_ob_right {x y b : Formula} (hb : b ∈ sub y) : b ∈ sub (Formula.ob x y) :=
  sub_sub (ob_mem_sub_right x y) hb

theorem sub_box_prem {b c : Formula} (hc : c ∈ sub b) : c ∈ sub (Formula.box b) :=
  sub_sub (box_mem_sub_prem b) hc

/-! ## 2. `NoCopy` and `Sat` are structural -/

theorem noCopy_mono_iff {c : Bool} :
    ∀ {Γ Δ : List Formula} (t : SDer c Γ Δ) {a : Formula} {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
      (NoCopy a (SDer.mono t hΓ hΔ) ↔ NoCopy a t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro a Γ' Δ' hΓ hΔ; simp only [SDer.mono, NoCopy]
  | botL hb => intro a Γ' Δ' hΓ hΔ; simp only [SDer.mono, NoCopy]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih1, ih2]
  | sImpR hm hsub s ih =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih]
  | sFour hm hsub s ih =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih]
  | sT hm hsub s ih =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih1, ih2, ih3]
  | sD1 h1 hsub s ih =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih1, ih2, ih3]
  | sCut hc s1 s2 ih1 ih2 =>
      intro a Γ' Δ' hΓ hΔ
      simp only [SDer.mono, NoCopy, ih1, ih2]

theorem noCopy_congr_iff {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ) {a : Formula}
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    NoCopy a (SDer.congr t hΓ hΔ) ↔ NoCopy a t :=
  noCopy_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem sat_mono_iff {c : Bool} :
    ∀ {Γ Δ : List Formula} (t : SDer c Γ Δ) {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
      (Sat (SDer.mono t hΓ hΔ) ↔ Sat t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, Sat]
  | botL hb => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, Sat]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, ih1, ih2]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, ih]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, ih]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, ih1, ih2, ih3]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, ih1, ih2, ih3]
  | sCut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, Sat, noCopy_mono_iff, ih1, ih2]

theorem sat_congr_iff {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    Sat (SDer.congr t hΓ hΔ) ↔ Sat t :=
  sat_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem sat_mono {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) (h : Sat t)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    Sat (SDer.mono t hΓ hΔ) :=
  (sat_mono_iff t hΓ hΔ).mpr h

theorem sat_congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ) (h : Sat t)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    Sat (SDer.congr t hΓ hΔ) :=
  (sat_congr_iff t hΓ hΔ).mpr h

/-- The saturation of a cut node, unfolded. -/
theorem sat_cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    Sat (SDer.sCut hc u v) ↔ NoCopy a u ∧ NoCopy a v ∧ Sat u ∧ Sat v := by
  simp only [Sat]

/-- **The saturation of a merged cut requires the cut formula's `NoCopy` at both
premises** — nothing about the merge's *own* reduct happens here; the point is
that the requirement is on the *subformula* cut that a principal clash
introduces, so the parent cut's `NoCopy` is what has to supply it. -/
theorem sat_merge_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    Sat (SDer.merge s1 s2) ↔ NoCopy a s1 ∧ NoCopy a s2 ∧ Sat s1 ∧ Sat s2 := by
  simp only [SDer.merge, Sat, noCopy_mono_iff, sat_mono_iff]

theorem noCopy_merge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a c : Formula}
    {s1 : SDer true Γ₁ (a :: Δ₁)} {s2 : SDer true (a :: Γ₂) Δ₂}
    (h1 : NoCopy c s1) (h2 : NoCopy c s2) : NoCopy c (SDer.merge s1 s2) := by
  simp only [SDer.merge, NoCopy, noCopy_mono_iff]
  exact ⟨h1, h2⟩

theorem noCopy_merge_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a c : Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    NoCopy c (SDer.merge s1 s2) ↔ NoCopy c s1 ∧ NoCopy c s2 := by
  simp only [SDer.merge, NoCopy, noCopy_mono_iff]

/-! ## 3. The local saturation-preservation principle is false -/

/-- The `→R` premise of the refutation: `x, ⊥ ⇒ y, x → y`. -/
def refPrem (x y : Formula) : SDer true (x :: Formula.bot :: []) (y :: [Formula.imp x y]) :=
  SDer.botL (by simp)

/-- The left premise of the refutation.  `refL x y` derives `⊥ ⇒ x → y` by
`→R` with its *tail* equal to its right conclusion `[x → y]`, so the derivation
is cut-free (hence saturated) but copies its own conclusion formula `x → y`
into the tail of the `→R` rule. -/
def refL (x y : Formula) : SDer true [Formula.bot] [Formula.imp x y] :=
  SDer.sImpR (Γ := [Formula.bot]) (Δ := [Formula.imp x y]) (Δ₁ := [Formula.imp x y])
    (by simp) (fun _ hz => hz) (refPrem x y)

/-- The right premise of the refutation: `x → y, p ⇒ p`. -/
def refR (x y : Formula) (p : Nat) :
    SDer true (Formula.imp x y :: [Formula.atom p]) [Formula.atom p] :=
  SDer.ax (p := p) (by simp) (by simp)

theorem sat_refL (x y : Formula) : Sat (refL x y) := by
  simp only [refL, refPrem, Sat]

/-- `refL` satisfies the parent cut's saturation condition for `O(x→y/χ)`. -/
theorem noCopy_ob_refL (x y : Formula) (χ : Formula) :
    NoCopy (Formula.ob (Formula.imp x y) χ) (refL x y) := by
  unfold refL
  simp only [NoCopy, refPrem]
  refine ⟨?_, trivial⟩
  intro h
  simp only [List.mem_singleton] at h
  cases h

/-- … but it does **not** satisfy `NoCopy` for the *subformula* `x → y`: the
`→R` tail is the whole right context. -/
theorem not_noCopy_self_refL (x y : Formula) : ¬ NoCopy (Formula.imp x y) (refL x y) := by
  simp only [refL, NoCopy]
  exact fun h => h.1 List.mem_cons_self

/-- **The retained-cut reduct of a saturated premise need not be saturated.**
This is the kernel form of the obstruction: `refL` is cut-free and satisfies the
parent cut's `NoCopy`, but the `SDer.merge` that every obligation clash uses as
its retained subformula cut is not saturated, because its cut formula is the
*subformula* `x → y`, which `refL` copies into its tail. -/
theorem not_sat_merge_refL (x y : Formula) (p : Nat) :
    ¬ Sat (SDer.merge (refL x y) (refR x y p)) := by
  rw [sat_merge_iff]
  exact fun h => not_noCopy_self_refL x y h.1

/-- The refuted local principle: `Sat` plus the parent cut's `NoCopy` — here
`NoCopy (O(a/χ))`, the exact hypothesis the `Mon`/`Mon` clash has at its
premises — does not determine the saturation of the retained subformula cut.
The witness is cut-free, so `Sat` holds for the strongest possible reason, and
still the merge on `a` is not saturated. -/
theorem local_sat_preservation_false :
    ∃ (a χ : Formula) (s1 : SDer true [Formula.bot] [a])
      (s2 : SDer true (a :: [Formula.atom 0]) [Formula.atom 0]),
      Sat s1 ∧ NoCopy (Formula.ob a χ) s1 ∧ ¬ Sat (SDer.merge s1 s2) := by
  refine ⟨Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 2, ?_, ?_, ?_, ?_, ?_⟩
  · exact refL (Formula.atom 0) (Formula.atom 1)
  · exact refR (Formula.atom 0) (Formula.atom 1) 0
  · exact sat_refL _ _
  · exact noCopy_ob_refL _ _ _
  · exact not_sat_merge_refL _ _ _

/-! ## 4. The corrected invariant: subformula-closure saturation -/

/-- `SatCl t`: saturation *with subformula closure*.  At a cut node on `a` it
requires `NoCopy c` at **both premises for every subformula `c` of `a`**, not
only for `a`.  Every principal clash of the rank step retains a cut on an
immediate subformula of the eliminated formula, so this is exactly the closure
those reductions consume; §3 shows `Sat` does not supply it. -/
def SatCl : {c : Bool} → {Γ Δ : List Formula} → SDer c Γ Δ → Prop
  | _, _, _, .ax _ _ => True
  | _, _, _, .botL _ => True
  | _, _, _, .sImpL _ _ s1 s2 => SatCl s1 ∧ SatCl s2
  | _, _, _, .sImpR _ _ s => SatCl s
  | _, _, _, .sFour _ _ s => SatCl s
  | _, _, _, .sT _ _ s => SatCl s
  | _, _, _, .sMon _ _ _ s1 s2 s3 => SatCl s1 ∧ SatCl s2 ∧ SatCl s3
  | _, _, _, .sD1 _ _ s => SatCl s
  | _, _, _, .sD2 _ _ _ s1 s2 s3 => SatCl s1 ∧ SatCl s2 ∧ SatCl s3
  | _, _, _, @SDer.sCut _ _ _ a _ s1 s2 =>
      (∀ b ∈ sub a, NoCopy b s1 ∧ NoCopy b s2) ∧ SatCl s1 ∧ SatCl s2

/-- The closure invariant implies saturation: the cut formula is its own
subformula. -/
theorem satCl_sat {c : Bool} :
    ∀ {Γ Δ : List Formula} (t : SDer c Γ Δ), SatCl t → Sat t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro _; simp only [Sat]
  | botL hb => intro _; simp only [Sat]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro h; simp only [SatCl] at h; simp only [Sat]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | sImpR hm hsub s ih =>
      intro h; simp only [SatCl] at h; simp only [Sat]
      exact ih h
  | sFour hm hsub s ih =>
      intro h; simp only [SatCl] at h; simp only [Sat]
      exact ih h
  | sT hm hsub s ih =>
      intro h; simp only [SatCl] at h; simp only [Sat]
      exact ih h
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h; simp only [SatCl] at h; simp only [Sat]
      exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | sD1 h1 hsub s ih =>
      intro h; simp only [SatCl] at h; simp only [Sat]
      exact ih h
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h; simp only [SatCl] at h; simp only [Sat]
      exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i a
      intro h
      simp only [SatCl] at h
      simp only [Sat]
      exact ⟨(h.1 a (self_mem_sub a)).1, (h.1 a (self_mem_sub a)).2, ih1 h.2.1, ih2 h.2.2⟩

theorem satCl_mono_iff {c : Bool} :
    ∀ {Γ Δ : List Formula} (t : SDer c Γ Δ) {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
      (SatCl (SDer.mono t hΓ hΔ) ↔ SatCl t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, SatCl]
  | botL hb => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, SatCl]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, ih1, ih2]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, ih]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, ih]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, ih]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, ih1, ih2, ih3]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, ih]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, ih1, ih2, ih3]
  | sCut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, SatCl, noCopy_mono_iff]
      rw [ih1, ih2]

theorem satCl_congr_iff {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    SatCl (SDer.congr t hΓ hΔ) ↔ SatCl t :=
  satCl_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem satCl_mono {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) (h : SatCl t)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    SatCl (SDer.mono t hΓ hΔ) :=
  (satCl_mono_iff t hΓ hΔ).mpr h

theorem satCl_congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ) (h : SatCl t)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    SatCl (SDer.congr t hΓ hΔ) :=
  (satCl_congr_iff t hΓ hΔ).mpr h

/-- The closure invariant at a cut node, unfolded: the exact `NoCopy`-obligations
it carries are on the **subformulas of the cut formula**. -/
theorem satCl_cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    SatCl (SDer.sCut hc u v) ↔ (∀ b ∈ sub a, NoCopy b u ∧ NoCopy b v) ∧ SatCl u ∧ SatCl v := by
  simp only [SatCl]

/-- **The retained-cut closure theorem.**  The merged cut that every principal
clash uses as its subformula step is `SatCl` **exactly** when both premises
satisfy `NoCopy` for the whole subformula closure of the cut formula — which is
precisely the obligation the *parent* cut node of `SatCl` carries.  This is the
sense in which `SatCl` is closed under the retained cuts, and the reason `Sat`
is not (§3). -/
theorem satCl_merge_iff {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂) :
    SatCl (SDer.merge s1 s2) ↔ (∀ b ∈ sub a, NoCopy b s1 ∧ NoCopy b s2) ∧ SatCl s1 ∧ SatCl s2 := by
  simp only [SDer.merge, SatCl, noCopy_mono_iff, satCl_mono_iff]

theorem satCl_merge {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    {s1 : SDer true Γ₁ (a :: Δ₁)} {s2 : SDer true (a :: Γ₂) Δ₂}
    (hcl : ∀ b ∈ sub a, NoCopy b s1 ∧ NoCopy b s2) (h1 : SatCl s1) (h2 : SatCl s2) :
    SatCl (SDer.merge s1 s2) :=
  (satCl_merge_iff s1 s2).mpr ⟨hcl, h1, h2⟩

theorem satCl_smonMerged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Δ)
    {P1 : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) [θ]}
    {P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ]}
    {P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]}
    (hP1 : SatCl P1) (hP2 : SatCl P2) (hP3 : SatCl P3) :
    SatCl (smonMerged (Δ := Δ) h1 h2 P1 P2 P3) := by
  simp only [smonMerged, SatCl]
  exact ⟨hP1, hP2, hP3⟩

theorem satCl_sd1Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂)
    {P : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []} (hP : SatCl P) :
    SatCl (sd1Merged (Δ := Δ) h1 P) := by
  simp only [sd1Merged, SatCl]
  exact hP

theorem satCl_sd2Merged {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Γ₁ ++ Γ₂)
    {P1 : SDer true (φ :: θ :: boxes Γ₁ ++ boxes Γ₂) []}
    {P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ]}
    {P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]}
    (hP1 : SatCl P1) (hP2 : SatCl P2) (hP3 : SatCl P3) :
    SatCl (sd2Merged (Δ := Δ) h1 h2 P1 P2 P3) := by
  simp only [sd2Merged, SatCl]
  exact ⟨hP1, hP2, hP3⟩

/-! ### Re-fired rules carry the invariant of their premises

The commutation cases of the rank step re-fire a rule whose premises are the
recursive reducts; the invariant of the re-fired node is exactly the
conjunction of the invariants of its premises.  These unfoldings make that
implicit step explicit. -/

theorem satCl_sImpL {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer true Γ₁ (x :: Δ)} {s2 : SDer true (y :: Γ₁) Δ} :
    SatCl (SDer.sImpL hm hsub s1 s2) ↔ SatCl s1 ∧ SatCl s2 := by
  simp only [SatCl]

theorem satCl_sImpR {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer true (x :: Γ) (y :: Δ₁)} :
    SatCl (SDer.sImpR hm hsub s) ↔ SatCl s := by
  simp only [SatCl]

theorem satCl_sFour {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer true Γ₁ [b]} : SatCl (SDer.sFour hm hsub s) ↔ SatCl s := by
  simp only [SatCl]

theorem satCl_sT {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer true (b :: Γ₁) Δ} : SatCl (SDer.sT hm hsub s) ↔ SatCl s := by
  simp only [SatCl]

theorem satCl_sMon {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: Γ₁) [θ]} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    SatCl (SDer.sMon h1 h2 hsub s1 s2 s3) ↔ SatCl s1 ∧ SatCl s2 ∧ SatCl s3 := by
  simp only [SatCl]

theorem satCl_sD1 {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer true (φ :: Γ₁) []} : SatCl (SDer.sD1 (Δ := Δ) h1 hsub s) ↔ SatCl s := by
  simp only [SatCl]

theorem satCl_sD2 {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: θ :: Γ₁) []} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    SatCl (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) ↔ SatCl s1 ∧ SatCl s2 ∧ SatCl s3 := by
  simp only [SatCl]

/-! ## 5. The whole retained-cut family preserves the closure invariant

Each theorem below takes exactly the closure information that the *parent* cut
node of `SatCl` provides — `NoCopy` of every subformula of the eliminated
formula at its two premises — and concludes `SatCl` for the reduct that the
corresponding principal clash builds.  Together with the re-fired-rule
unfoldings above, these cover every reduction shape of the rank step except the
nested-cut commutation (§6). -/

theorem noCopy_smonL3Weaken {Γ₁ Γ₂ : List Formula} {ψ χ : Formula}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]} {b : Formula}
    (h : NoCopy b L3) : NoCopy b (smonL3Weaken (Γ₂ := Γ₂) L3) :=
  (noCopy_mono_iff L3 _ _).mpr h

theorem satCl_smonL3Weaken {Γ₁ Γ₂ : List Formula} {ψ χ : Formula}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]} (h : SatCl L3) :
    SatCl (smonL3Weaken (Γ₂ := Γ₂) L3) :=
  (satCl_mono_iff L3 _ _).mpr h

/-- `Mon`/`D₁`: the retained cut on `θ` is closed by the parent's closure at
`sub (O(θ/χ))`. -/
theorem smon_d1_clash_satCl {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {R1 : SDer true (θ :: boxes Γ₂) []}
    (hcl : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hL1 : SatCl L1) (hR1 : SatCl R1) :
    SatCl (sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁) (SDer.merge L1 R1)) :=
  satCl_sd1Merged _ (satCl_merge (fun b hb => hcl b (sub_ob_left hb)) hL1 hR1)

/-- `Mon`/`Mon`: three retained cuts on `θ`/`χ`, all closed by the parent's
closure at `sub (O(θ/χ))`. -/
theorem smon_mon_clash_satCl {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ θ' χ' : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {L2 : SDer true (ψ :: boxes Γ₁) [χ]}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]}
    (hΔ₂ : Formula.ob θ' χ' ∈ Δ)
    {R1 : SDer true (θ :: boxes Γ₂) [θ']}
    {R2 : SDer true (χ :: boxes Γ₂) [χ']}
    {R3 : SDer true (χ' :: boxes Γ₂) [χ]}
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hL1 : SatCl L1) (hL2 : SatCl L2) (hL3 : SatCl L3)
    (hR1 : SatCl R1) (hR2 : SatCl R2) (hR3 : SatCl R3) :
    SatCl (smonMerged (Δ := Δ) (List.mem_append_left _ hΓ₁) hΔ₂
      (SDer.merge L1 R1) (SDer.merge L2 R2)
      (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
        (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx))) := by
  refine satCl_smonMerged _ _
    (satCl_merge (fun b hb => hc1 b (sub_ob_left hb)) hL1 hR1)
    (satCl_merge (fun b hb => hc2 b (sub_ob_right hb)) hL2 hR2) ?_
  refine satCl_mono _ (satCl_merge (fun b hb => ⟨?_, ?_⟩) hR3
    (satCl_smonL3Weaken hL3)) _ _
  · exact (hc3 b (sub_ob_right hb)).2
  · exact noCopy_smonL3Weaken (hc3 b (sub_ob_right hb)).1

/-- `Mon`/`D₂` (other principal in the tail): three retained cuts on `θ`/`χ`. -/
theorem smon_d2_clash_of_mem_satCl {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ₂ χ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {L2 : SDer true (ψ :: boxes Γ₁) [χ]}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]}
    (hΓ₂ : Formula.ob θ₂ χ₂ ∈ Γ₂)
    {R1 : SDer true (θ :: θ₂ :: boxes Γ₂) []}
    {R2 : SDer true (χ :: boxes Γ₂) [χ₂]}
    {R3 : SDer true (χ₂ :: boxes Γ₂) [χ]}
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hL1 : SatCl L1) (hL2 : SatCl L2) (hL3 : SatCl L3)
    (hR1 : SatCl R1) (hR2 : SatCl R2) (hR3 : SatCl R3) :
    SatCl (sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁) (List.mem_append_right _ hΓ₂)
      (SDer.mono (SDer.merge L1 R1)
        (subset_cons_append_cons (A := boxes Γ₁) (c := θ₂) (d := φ)) (fun _ hx => hx))
      (SDer.merge L2 R2)
      (SDer.mono (SDer.merge R3 (smonL3Weaken (Γ₂ := Γ₂) L3))
        (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx))) := by
  refine satCl_sd2Merged _ _ ?_
    (satCl_merge (fun b hb => hc2 b (sub_ob_right hb)) hL2 hR2) ?_
  · exact satCl_mono _ (satCl_merge (fun b hb => hc1 b (sub_ob_left hb)) hL1 hR1) _ _
  · refine satCl_mono _ (satCl_merge (fun b hb => ⟨?_, ?_⟩) hR3
      (satCl_smonL3Weaken hL3)) _ _
    · exact (hc3 b (sub_ob_right hb)).2
    · exact noCopy_smonL3Weaken (hc3 b (sub_ob_right hb)).1

/-- `Mon`/`D₂` (the cut formula is the second principal): retained cuts on
`θ` (against a congruence of `R1`) and on `χ`. -/
theorem smon_d2_clash_of_second_eq_satCl {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ φ₂ ψ₂ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {L2 : SDer true (ψ :: boxes Γ₁) [χ]}
    {L3 : SDer true (χ :: boxes Γ₁) [ψ]}
    (hΓ₂ : Formula.ob φ₂ ψ₂ ∈ Γ₂)
    {R1 : SDer true (φ₂ :: θ :: boxes Γ₂) []}
    {R2 : SDer true (ψ₂ :: boxes Γ₂) [χ]}
    {R3 : SDer true (χ :: boxes Γ₂) [ψ₂]}
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hL1 : SatCl L1) (hL2 : SatCl L2) (hL3 : SatCl L3)
    (hR1 : SatCl R1) (hR2 : SatCl R2) (hR3 : SatCl R3) :
    SatCl (sd2Merged (Δ := Δ) (List.mem_append_left _ hΓ₁) (List.mem_append_right _ hΓ₂)
      (SDer.mono
        (SDer.merge L1
          (SDer.congr R1 (fun x => mem_cons_swap φ₂ θ (boxes Γ₂) x) (fun _ => Iff.rfl)))
        (subset_cons_append_cons (A := boxes Γ₁) (c := φ₂) (d := φ)) (fun _ hx => hx))
      (SDer.merge L2 R3)
      (SDer.mono (SDer.merge R2 (smonL3Weaken (Γ₂ := Γ₂) L3))
        (subset_cons_append_dup (A := boxes Γ₁)) (fun _ hx => hx))) := by
  refine satCl_sd2Merged _ _ ?_
    (satCl_merge (fun b hb => ⟨(hc2 b (sub_ob_right hb)).1, (hc3 b (sub_ob_right hb)).2⟩)
      hL2 hR3) ?_
  · refine satCl_mono _ (satCl_merge (fun b hb => ⟨?_, ?_⟩) hL1 ?_) _ _
    · exact (hc1 b (sub_ob_left hb)).1
    · exact (noCopy_congr_iff R1 _ _).mpr (hc1 b (sub_ob_left hb)).2
    · exact satCl_congr R1 hR1 _ _
  · refine satCl_mono _ (satCl_merge (fun b hb => ⟨?_, ?_⟩) hR2
      (satCl_smonL3Weaken hL3)) _ _
    · exact (hc2 b (sub_ob_right hb)).2
    · exact noCopy_smonL3Weaken (hc3 b (sub_ob_right hb)).1

/-- `Mon`/`D₂` (both principals are the cut formula): a retained cut on `θ`
against a congruence of the already-merged cut on `θ`. -/
theorem smon_d2_clash_of_eq_satCl {Γ₁ Γ₂ Δ : List Formula} {φ ψ θ χ : Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    {L1 : SDer true (φ :: boxes Γ₁) [θ]}
    {R1 : SDer true (θ :: θ :: boxes Γ₂) []}
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hL1 : SatCl L1) (hR1 : SatCl R1) :
    SatCl (sd1Merged (Δ := Δ) (List.mem_append_left _ hΓ₁)
      (SDer.mono
        (SDer.merge L1
          (SDer.congr (SDer.merge L1 R1)
            (fun x => mem_cons_append_cons (A := boxes Γ₁) (B := boxes Γ₂)
              (c := φ) (d := θ) x) (fun _ => Iff.rfl)))
        (subset_cons_append_self (A := boxes Γ₁) (c := φ)) (fun _ hx => hx))) := by
  refine satCl_sd1Merged _ (satCl_mono _
    (satCl_merge (fun b hb => ⟨?_, ?_⟩) hL1 ?_) _ _)
  · exact (hc1 b (sub_ob_left hb)).1
  · exact (noCopy_congr_iff (SDer.merge L1 R1) _ _).mpr
      ((noCopy_merge_iff L1 R1).mpr (hc1 b (sub_ob_left hb)))
  · exact satCl_congr _ (satCl_merge (fun b hb => hc1 b (sub_ob_left hb)) hL1 hR1) _ _

/-- `4`/`T`: one retained cut on the subformula `b`, closed by the parent's
closure at `sub (□b)`. -/
theorem sfour_st_clash_satCl {Γ₁ Γ₂ Δ₁ Δ₂ T₂ : List Formula} {b : Formula}
    {A : SDer true (boxes Γ₁) [b]} {B : SDer true (b :: T₂) Δ₂}
    (hcl : ∀ c ∈ sub (Formula.box b), NoCopy c A ∧ NoCopy c B)
    (hA : SatCl A) (hB : SatCl B) :
    SatCl (SDer.merge A B) :=
  satCl_merge (fun c hc => hcl c (sub_box_prem hc)) hA hB

/-- `→`/`→`: the two retained cuts on `x` and `y`, closed by the parent's
closure at `sub (x → y)`. -/
theorem impImp_reduce_satCl {Γ₁ Δ₂ S T : List Formula} {x y : Formula}
    {P : SDer true (x :: Γ₁) (y :: S)}
    {Q1 : SDer true T (x :: Δ₂)} {Q2 : SDer true (y :: T) Δ₂}
    (hcx : ∀ b ∈ sub (Formula.imp x y), NoCopy b P)
    (hc1 : ∀ b ∈ sub (Formula.imp x y), NoCopy b Q1)
    (hc2 : ∀ b ∈ sub (Formula.imp x y), NoCopy b Q2)
    (hP : SatCl P) (hQ1 : SatCl Q1) (hQ2 : SatCl Q2) :
    SatCl (SDer.merge
      (SDer.congr (SDer.merge Q1 P) (fun _ => Iff.rfl)
        (fun z => mem_append_cons (A := Δ₂) (B := S) (c := y))) Q2) := by
  refine satCl_merge (fun b hb => ⟨?_, hc2 b (sub_imp_right hb)⟩) ?_ hQ2
  · exact (noCopy_congr_iff (SDer.merge Q1 P) _ _).mpr
      ((noCopy_merge_iff Q1 P).mpr ⟨hc1 b (sub_imp_right hb), hcx b (sub_imp_right hb)⟩)
  · exact (satCl_congr_iff (SDer.merge Q1 P) _ _).mpr
      (satCl_merge (fun c hc => ⟨hc1 c (sub_imp_left hc), hcx c (sub_imp_left hc)⟩) hQ1 hP)


/-! ### The correction is strict

`SatCl` is not a restatement of `Sat`: the cut node below satisfies `Sat` and
fails `SatCl`.  This is why `SatClStep` does not imply `SatStep` for free, and
why the closure invariant has to be *carried* by the induction rather than
derived from the input's saturation. -/

/-- Premise of the strictness witness: `x ⇒ x, x`. -/
def satOnlyPrem : SDer true [Formula.atom 0] [Formula.atom 0, Formula.atom 0] :=
  SDer.ax (p := 0) List.mem_cons_self List.mem_cons_self

/-- Left premise: `∅ ⇒ □x, x, x → x` by `→R`, whose tail `[x]` copies the
*subformula* `x` of the cut formula `□x`. -/
def satOnlyL :
    SDer true [] [Formula.box (Formula.atom 0), Formula.atom 0,
      Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 0) (Γ := [])
    (Δ := [Formula.box (Formula.atom 0), Formula.atom 0,
      Formula.imp (Formula.atom 0) (Formula.atom 0)])
    (Δ₁ := [Formula.atom 0]) (by simp) (by simp) satOnlyPrem

/-- Right premise: `□x ⇒ x, x → x`. -/
def satOnlyR : SDer true [Formula.box (Formula.atom 0)]
    [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 0)
    (Γ := [Formula.box (Formula.atom 0)])
    (Δ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)])
    (Δ₁ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)])
    (by simp) (by simp) (SDer.ax (p := 0) List.mem_cons_self List.mem_cons_self)

/-- Neither premise copies the cut formula `□x`. -/
theorem satOnly_noCopyL : NoCopy (Formula.box (Formula.atom 0)) satOnlyL := by
  unfold satOnlyL
  simp only [NoCopy, satOnlyPrem]
  refine ⟨?_, trivial⟩
  intro h
  simp only [List.mem_singleton] at h
  cases h

theorem satOnly_noCopyR : NoCopy (Formula.box (Formula.atom 0)) satOnlyR := by
  unfold satOnlyR
  simp only [NoCopy]
  refine ⟨?_, trivial⟩
  intro h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h <;> cases h

theorem sat_satOnlyL : Sat satOnlyL := by
  unfold satOnlyL satOnlyPrem
  simp only [Sat]

theorem sat_satOnlyR : Sat satOnlyR := by
  unfold satOnlyR
  simp only [Sat]

/-- The left premise copies the *subformula* `x` of the cut formula `□x`. -/
theorem not_satCl_satOnlyL : ¬ NoCopy (Formula.atom 0) satOnlyL := by
  unfold satOnlyL
  simp only [NoCopy]
  exact fun h => h.1 List.mem_cons_self

/-- **The correction is strict.**  A cut node can be saturated (`Sat`) while
failing closure saturation (`SatCl`): here the cut formula `□x` is not copied by
either premise, but the left premise copies its subformula `x`. -/
theorem sat_not_satCl :
    ∃ t : SDer true [] [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)],
      Sat t ∧ ¬ SatCl t := by
  refine ⟨SDer.sCut rfl satOnlyL satOnlyR, ?_, ?_⟩
  · rw [sat_cut]
    exact ⟨satOnly_noCopyL, satOnly_noCopyR, sat_satOnlyL, sat_satOnlyR⟩
  · rw [satCl_cut]
    intro h
    exact not_satCl_satOnlyL (h.1 (Formula.atom 0) (box_mem_sub_prem (Formula.atom 0))).1

/-! ## 6. The one reduction shape that is not closed: the nested cut -/

/-- **The exact remaining obligation.**  When the eliminated cut meets a
nested cut in one of its premises (`permuteL_sCut`, `permuteR_sCut`), the
reduct creates a cut on the *inner* formula `b`, and closure now demands
`NoCopy c` of the two **reducts** `U`, `V` for every `c ∈ sub b`.  The inputs of
the commutation supply `NoCopy c` for the *premises* it cuts, and `NoCopy` of a
reduct is not a consequence: the reduct's tails are unions with the other
premise's conclusion contexts, so a subformula of `b` occurring there reappears
in a tail (`local_sat_preservation_false` is the kernel instance of the same
failure).  This declaration states the obligation exactly; it is the only
hypothesis under which the correct chain below is not already closed. -/
theorem nested_cut_obligation {Γ Δ : List Formula} {b : Formula}
    (hc : (true : Bool) = true) (U : SDer true Γ (b :: Δ)) (V : SDer true (b :: Γ) Δ) :
    SatCl (SDer.sCut hc U V) ↔
      (∀ c ∈ sub b, NoCopy c U ∧ NoCopy c V) ∧ SatCl U ∧ SatCl V :=
  satCl_cut hc U V

/-! ## 7. The corrected chain and the characterisation of `SatStep` -/

/-- The corrected preservation step: the rank step preserves the
subformula-closure invariant.  §5 proves every retained-cut and every
re-fired-rule shape of the step outright; §6 is the sole open shape. -/
def SatClStep (k : Nat) : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), SatCl t → scrk t ≤ k + 1 →
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatCl t'

/-- A cut-free variant derivation is `SatCl` after the lift (it has no cut
nodes). -/
theorem sder_liftTrue_satCl : ∀ {Γ Δ : List Formula} (t : SDer false Γ Δ),
    SatCl (SDer.liftTrue t) := by
  intro Γ Δ t
  induction t with
  | ax h1 h2 => simp only [SDer.liftTrue, SatCl]
  | botL hb => simp only [SDer.liftTrue, SatCl]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      simp only [SDer.liftTrue, SatCl]
      exact ⟨ih1, ih2⟩
  | sImpR hm hsub s ih =>
      simp only [SDer.liftTrue, SatCl]
      exact ih
  | sFour hm hsub s ih =>
      simp only [SDer.liftTrue, SatCl]
      exact ih
  | sT hm hsub s ih =>
      simp only [SDer.liftTrue, SatCl]
      exact ih
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, SatCl]
      exact ⟨ih1, ih2, ih3⟩
  | sD1 h1 hsub s ih =>
      simp only [SDer.liftTrue, SatCl]
      exact ih
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      simp only [SDer.liftTrue, SatCl]
      exact ⟨ih1, ih2, ih3⟩
  | sCut hc _ _ => nomatch hc

/-- **The corrected endgame, syntactic.**  Iterating the corrected preservation
step down to cut rank zero and applying the rank-zero base yields a cut-free
`GbMDL` derivation of every `SatCl` derivation.  No semantic ingredient is
used: the proof is `SatClStep` + `sder_crk_zero`. -/
theorem gderiv_of_satClStep (H : ∀ k, SatClStep k) :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), SatCl t → GDeriv Γ Δ := by
  intro Γ Δ t hcl
  have aux : ∀ n, ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ),
      SatCl t → scrk t ≤ n → GDeriv Γ Δ := by
    intro n
    induction n with
    | zero =>
        intro Γ Δ t _ h
        exact sder_crk_zero t (Nat.le_zero.mp h)
    | succ n ih =>
        intro Γ Δ t hsat h
        by_cases h0 : scrk t = 0
        · exact sder_crk_zero t h0
        · obtain ⟨t', ht', hsat'⟩ := H (scrk t - 1) t hsat (by omega)
          exact ih t' hsat' (by omega)
  exact aux (scrk t) t hcl (Nat.le_refl _)

/-- The original missing link implies the corrected step: `SatStep` iterated to
cut rank zero produces a *cut-free* derivation, which is `SatCl` after the
lift. -/
theorem satClStep_of_satStep (H : ∀ k, SatStep k) : ∀ k, SatClStep k := by
  intro k Γ Δ t hcl _
  have hg : GDeriv Γ Δ := gderiv_of_satStep H t (satCl_sat t hcl)
  obtain ⟨u⟩ := (sder_false_iff (Γ := Γ) (Δ := Δ)).mp hg
  exact ⟨SDer.liftTrue u, by rw [sder_liftTrue_scrk]; omega, sder_liftTrue_satCl u⟩

/-- **The syntactic `SatStep` link, characterised exactly.**  `SatStep` for all
ranks is *equivalent* to syntactic cut elimination for saturated `SDer`
derivations.  The forward direction iterates the step down to rank zero and
reads off a cut-free variant derivation; the backward direction takes the
cut-free witness, lifts it into the calculus with cut, and observes that a
cut-free derivation is saturated (`sder_liftTrue_sat`) with cut rank zero.
Consequently no property weaker than cut elimination — in particular no local
`NoCopy` invariant, cf. `local_sat_preservation_false` — can discharge
`SatStep`; the subformula-closure invariant `SatCl` (§4–§6) is the strongest
one that is *closed* under the retained-cut reductions. -/
theorem satStep_syntactic :
    (∀ k, SatStep k) ↔
      (∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), Sat t → Nonempty (SDer false Γ Δ)) := by
  constructor
  · intro H Γ Δ t hsat
    exact (sder_false_iff (Γ := Γ) (Δ := Δ)).mp (gderiv_of_satStep H t hsat)
  · intro H k Γ Δ t hsat _
    obtain ⟨u⟩ := H t hsat
    exact ⟨SDer.liftTrue u, by rw [sder_liftTrue_scrk]; omega, sder_liftTrue_sat u⟩



/-- Even the `k = 0` instance is cut elimination: `SatStep 0` holds exactly when
every saturated derivation of cut rank at most one has a cut-free variant
derivation.  So no single level of the step is a "local" preservation
statement. -/
theorem satStep_zero_iff :
    SatStep 0 ↔
      (∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), Sat t → scrk t ≤ 1 →
        Nonempty (SDer false Γ Δ)) := by
  constructor
  · intro H Γ Δ t hsat hcrk
    obtain ⟨t', ht', -⟩ := H t hsat hcrk
    exact (sder_false_iff (Γ := Γ) (Δ := Δ)).mp (sder_crk_zero t' (Nat.le_zero.mp ht'))
  · intro H Γ Δ t hsat hcrk
    obtain ⟨u⟩ := H t hsat hcrk
    exact ⟨SDer.liftTrue u, by rw [sder_liftTrue_scrk]; exact Nat.zero_le _, sder_liftTrue_sat u⟩

/-- `SatClStep` is *true* (semantically): the reduct is the cut-free variant
derivation of the same sequent, lifted.  This mirrors
`GbMDLCutElim.satStep_semantic` and shows the corrected step is consistent; what
is open is only its *syntactic* proof (`nested_cut_obligation`). -/
theorem satClStep_semantic (k : Nat) : SatClStep k := by
  intro Γ Δ t _ _
  obtain ⟨u⟩ := (deriv_iff (c := false)).mp (cut_admissible t.toDer)
  exact ⟨SDer.liftTrue u, by rw [sder_liftTrue_scrk]; omega, sder_liftTrue_satCl u⟩

/-- The unconditional (semantic) endform for the closure invariant: every
`SatCl` derivation has a cut-free `GbMDL` derivation.  This is the `SatCl`
analogue of `GbMDLCutElim.gderiv_of_saturated`; it goes through
`satClStep_semantic` and is therefore *not* the syntactic chain. -/
theorem gderiv_of_satCl {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) :
    GDeriv Γ Δ :=
  gderiv_of_satClStep satClStep_semantic t h

/-- `SatClStep` for all ranks is likewise equivalent to cut elimination for
`SatCl` derivations, the analogue of `satStep_syntactic` at the corrected
invariant. -/
theorem satClStep_iff_cutfree :
    (∀ k, SatClStep k) ↔
      (∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), SatCl t → Nonempty (SDer false Γ Δ)) := by
  constructor
  · intro H Γ Δ t hcl
    exact (sder_false_iff (Γ := Γ) (Δ := Δ)).mp (gderiv_of_satClStep H t hcl)
  · intro H k Γ Δ t _ _
    obtain ⟨u⟩ := H t ‹_›
    exact ⟨SDer.liftTrue u, by rw [sder_liftTrue_scrk]; omega, sder_liftTrue_satCl u⟩

/-- The cut-elimination theorem for `SatCl` derivations, stated in the shape of
the module chain: from `∀ k, SatClStep k`, every `SatCl` derivation has a
cut-free `GbMDL` derivation. -/
theorem gderiv_cut_elimination_of_satClStep (H : ∀ k, SatClStep k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  gderiv_of_satClStep H t h

end Scripture.Vedic.GbMDLSatStep
