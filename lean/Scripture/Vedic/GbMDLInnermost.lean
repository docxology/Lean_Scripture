import Scripture.Vedic.GbMDLDeepUse
import Scripture.Vedic.GbMDLInputSat
import Scripture.Vedic.GbMDLPromote

/-!
# Layer 3 — GbMDL: the innermost-first deletion, its strict measure, and the
exact residual of `SatClSStep`

`GbMDLNestedCut.SatClSStep` is the component-carrying rank step: for every
component list `S`, every `SatClS S` derivation of cut rank at most `k + 1` should
have a **same-conclusion** reduct of cut rank at most `k` still carrying
`SatClS S`.  `GbMDLNestedCut` leaves it open, and `GbMDLDeepUse` names its
residual: the live-use copying rows (`→L` / `T` / `Cut` on the left, `→R` / `Cut`
on the right).  The standard reduction of those rows **commutes** the cut past the
rule, which merges conclusions and re-fires the rule at a tail built from the
other premise's context; `GbMDLDeepUse` §4 proves that every such commutant loses
the component, and `GbMDLCbB` isolates the `→R` instance as the context trim
`ImpRSplice`.

This module takes the other discipline, the one `GbMDLDeepUse`'s own case matrix
supports: a deletable cut is **deleted at its own conclusion**, never commuted.
Every conclusion stays fixed and no explicit tail is conjured, so the component is
carried with no merge and no trim.  What the deletion lacked was accounting:
`GbMDLDeepUse`'s row lemmas only bound the reduct's cut rank by the *whole cut
node's* rank, which keeps the eliminated cut's rank `k + 1` in the bound and
supplies no decreasing measure.  §3 reproves all twenty rows with the
strict/component-carrying accounting, and §4 runs the innermost-first induction
that the accounting makes terminate.

## What is proved

### §1. The deletion class

* `DelCut L R` — the row condition at a root cut on `a`: one premise is erasable
  without commuting (`RectLeft` / `RectRight`), and it does not introduce the cut
  formula at its root (`UsesRoot`), so any copied position sits in a
  `NoCopy`-controlled tail and is erased by `GbMDLCbB.erase_left` / `erase_right`.
* `AllDel t` — every cut node of `t` is deletable; the leaves and the non-cut
  rules pass the condition to their premises.
* `allDel_ax` … `allDel_sCut_iff` — its rule-by-rule unfoldings.
* `usesRoot_mono_iff`, `rectLeft_mono_iff`, `rectRight_mono_iff`,
  `delCut_mono_iff`, `allDel_mono_iff` (and the `congr` forms,
  `cutCount_congr`): the class is invariant under weakening and context
  congruence.  This is what lets every row transfer the class to its reduct.

### §2. The erasure invariants

`GbMDLCbB.erase_left` / `erase_right` are reproved with the whole invariant bundle
`EraseData`: the narrowed derivation has the *same rule count, cut count and cut
rank* (`scrk`, `cutCount`, `ssize`), carries `SatCl` and every `NoCopy` obligation,
and preserves `Uses`, `UsesRoot`, `RectLeft`, `RectRight` and the class `AllDel`.
The three extra measures are what the strict accounting needs; the `Uses`/matrix
invariance is what carries the class through an erasure.

* `erase_left_rich`, `erase_left_rich_at`, `erase_right_rich`,
  `erase_right_rich_at` — the bundled erasures.

### §3. The sharp rows

All ten left rows and all ten right rows of `GbMDLDeepUse`'s case matrix are
reproved (`del_left_ax_sharp` … `del_left_sCut_sharp`, `del_right_ax_sharp` …
`del_right_sCut_sharp`) with the reduct's accounting made explicit:

* cut rank at most the *maximum of the two premises'* ranks — the eliminated cut's
  rank `k + 1` no longer appears;
* cut count at most the *sum* of the two premises' cut counts — the eliminated cut
  node is gone, so `cutCount` strictly decreases;
* size at most the maximum of the two premises' sizes — strictly below the cut
  node's size, so `ssize` strictly decreases;
* `SatClS S` is carried, and `AllDel` is carried into the reduct.

The dispatchers `delCut_left_sharp` / `delCut_right_sharp` assemble them, so the
whole matrix is available at the uniform interface.

### §4. The innermost-first elimination on the class

* `allDel_reduce_aux`, `allDel_reduce` — strong induction on `ssize`: a `SatClS S`
  derivation in the deletion class has, at **every** target rank `k`, a
  same-conclusion reduct of cut rank at most `k` carrying `SatClS S`.  Along a
  rule the premises are strictly smaller; along a cut of rank at most `k` the
  premises are reduced at `S ++ sub a` and the cut is re-fired; along a cut of rank
  greater than `k` the cut is deleted and the induction continues at the strictly
  smaller reduct, whose class membership is the row's own output.  No commutation
  and no context trim occurs.
* `allDel_step` — the `SatClSStep k` obligation itself, at every member of the
  class and every `k`.
* `gderiv_of_allDel` — **syntactic cut elimination on the class**: every `SatCl`
  derivation in `AllDel` has a cut-free `GbMDL` derivation, by `allDel_reduce` at
  rank zero and `GbMDLCutElim.sder_crk_zero`.  No semantic ingredient.
* `allDel_cutfree_of_scrk` — the carried cut-free form (rank zero with `SatClS S`).

### §5. The strict measure, the boundary, and the witnesses

* `delCut_cutCount_lt`, `delCut_cutCount_lt_right` — `cutCount` strictly decreases
  along a deletion: `cutCount t' ≤ cutCount L + cutCount R < cutCount (sCut L R)`.
  This is the uniform measure `GbMDLDeepUse`'s "What remains" item 2 asked for.
* `delCut_scrk_lt` — when the cut formula's rank is `k + 1` and both premises have
  rank at most `k`, the reduct's cut rank is *strictly* below the cut node's.
* `delCut_of_notUses`, `delCut_of_notUses_right` — every passive cut is deletable,
  so the class contains `GbMDLNonRoot`'s passive fragment.
* `not_delCut_iff` — **the exact boundary at one cut node**: a cut is not
  deletable exactly when both premises are root-essential or fail the matrix,
  i.e. the live-use copying rows and the principal rows.
* `hasDeepCut_of_allDel` — on the class, `GbMDLDeepUse.HasDeepCut` holds at
  positive cut rank: the deep-use search finds the deletable cut, so the
  elimination of §4 runs by deletion only.
* `AllPassive`, `allPassive_allDel`, `gderiv_of_allPassive`, `allPassive_reduce` —
  the passive class in universal form and its own unconditional endgame (the
  passive descent of `GbMDLNonRoot` with a genuinely decreasing measure).
* `satClSStep_of_allDel_total` — if every derivation lay in the class,
  `SatClSStep` would hold for all ranks: the residual is the class, not the
  statement.
* **The `c = b` witness is in the class.**  `GbMDLNestedCut`'s nested witness
  `sCut rfl (sCut rfl nestedU nestedV) nestedR` — whose canonical merge reduct the
  module uses to refute the merge-based route — is deletable at both cuts
  (`allDel_nested_parent`): the sibling `nestedR` is a `T` on `□atom 0`, passive
  in the outer formula, so the outer cut is deleted at its own conclusion, and the
  inner `→R` premise is passive in `atom 0`.  `gderiv_nested_parent` therefore
  *eliminates* the witness syntactically, and `nested_parent_reduce` gives the
  carried reducts at every rank.  The residual isolated in `GbMDLNestedCut` is a
  residual of the commuting proof of `SatClSStep`, not of the cut.

## What remains, exactly

1. **`SatClSStep` for all `k` is not closed unconditionally.**  What is closed is
   its conclusion on the deletion class for every `k` (`allDel_step`,
   `allDel_reduce`), together with the syntactic endgame on the class
   (`gderiv_of_allDel`) and on the passive subclass (`gderiv_of_allPassive`).  The
   complementary class is exact: a cut at which both premises are root-essential
   or fail their case matrix (`not_delCut_iff`), i.e. the live-use copying rows
   `→L` / `T` / `Cut` (left) and `→R` / `Cut` (right) and the principal rows.
2. **Why the deletion stops there.**  At a cut whose rank is at most `k` the
   elimination re-fires the cut over the reduced premises, and no lemma of this
   module transfers `DelCut` to the rebuilt node (the row condition reads the
   *premises'* `Uses` and matrix data, which the reduction changes).  Hence no
   closure of `AllDel` under the step is established, the theorem's conclusion
   deliberately omits it, and the class hypothesis is
   consumed only where a cut is deleted.  The conclusion of §4 therefore omits
   `AllDel` on purpose: the module proves no transfer of `DelCut` through the
   premise reduction of the rebuild case, so no closure of the class under the step
   is claimed.  This is also why the endgame is stated on the class rather than
   iterated on an arbitrary `SatCl` derivation: without that closure a derivation
   that leaves the class cannot be fed back into `allDel_reduce`.
3. **What an extension needs.**  To reach the residual one must supply a
   same-conclusion reduct at an essential cut.  The two published routes remain
   open, and this module does not assume either: (i) `GbMDLCbB.ImpRSplice`, the
   `→R` context trim, together with a component-preserving trim for the left-tail
   and boxed commutations refuted in general by
   `GbMDLCbB.permuteL_sImpL_tail_leak`, `permuteL_sT_tail_leak` and
   `permuteR_sFour_tail_leak`; or (ii) an invariant that survives the re-fired cut
   of item 2, e.g. a position-sensitive ranked component
   (`GbMDLCbB.SatClStepTrace` is the trace-certified fragment already available).
4. **Not attempted here.**  `GbMDLInputSat.InputSatCl` (the input-side closure,
   with its own residual); the composition endforms
   (`GbMDLNestedCut.gderiv_of_satClSStep_and_inputSatCl`,
   `GbMDLCbB.gderiv_cut_elimination_of_satClSStep`) are not restated beyond
   `satClSStep_of_allDel_total`.

## Axiom profile

Every declaration's axiom set is a subset of
`[propext, Quot.sound, Classical.choice]`.  Only `not_delCut_iff` and
`hasDeepCut_of_allDel` use `Classical.choice` (they decide the undecidable
`Uses`/`RectLeft` predicates by `by_cases`); everything else uses at most
`[propext, Quot.sound]`.  No `sorry`, `admit`, `axiom` or `native_decide` occurs.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLInnermost

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLNonRoot
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLPromote

/-! ## 1. The deletable-cut class -/

/-- The row condition of a root cut on `a`: one of the two premises is erasable
without commuting the cut — its last rule never copies the cut formula's position
into a premise conclusion (`RectLeft` / `RectRight` at the non-copying rows), and
it never uses the cut formula at the root (`UsesRoot`), so the copied position, if
any, sits in a `NoCopy`-controlled tail and is erased by `GbMDLCbB.erase_left` /
`erase_right`.  This is the exact hypothesis under which `GbMDLDeepUse` deletes
the cut at its own conclusion instead of commuting it. -/
def DelCut {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  (¬ UsesRoot a L ∧ RectLeft a L) ∨ (¬ UsesRoot a R ∧ RectRight a R)

/-- **The deletion class.**  Every cut node of the derivation is deletable in the
sense of `DelCut`; the leaves and the non-cut rules pass the condition to their
premises.  This is the class on which the innermost-first elimination runs without
ever commuting a cut, so no conclusion is merged and no tail is conjured. -/
def AllDel : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax _ _ => True
  | _, _, .botL _ => True
  | _, _, .sImpL _ _ s1 s2 => AllDel s1 ∧ AllDel s2
  | _, _, .sImpR _ _ s => AllDel s
  | _, _, .sFour _ _ s => AllDel s
  | _, _, .sT _ _ s => AllDel s
  | _, _, .sMon _ _ _ s1 s2 s3 => AllDel s1 ∧ AllDel s2 ∧ AllDel s3
  | _, _, .sD1 _ _ s => AllDel s
  | _, _, .sD2 _ _ _ s1 s2 s3 => AllDel s1 ∧ AllDel s2 ∧ AllDel s3
  | _, _, @SDer.sCut _ _ _ a _ u v => DelCut u v ∧ AllDel u ∧ AllDel v

/-! ### Unfoldings of the class -/

@[simp] theorem allDel_ax {Γ Δ : List Formula} {p : Nat} {h1 : Formula.atom p ∈ Γ}
    {h2 : Formula.atom p ∈ Δ} : AllDel (SDer.ax h1 h2 : SDer true Γ Δ) := trivial

@[simp] theorem allDel_botL {Γ Δ : List Formula} {hb : Formula.bot ∈ Γ} :
    AllDel (SDer.botL hb : SDer true Γ Δ) := trivial

theorem allDel_sImpL_iff {Γ Δ Γ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s1 : SDer true Γ₁ (x :: Δ)} {s2 : SDer true (y :: Γ₁) Δ} :
    (AllDel (SDer.sImpL hm hsub s1 s2) ↔ AllDel s1 ∧ AllDel s2) := Iff.rfl

theorem allDel_sImpR {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer true (x :: Γ) (y :: Δ₁)} :
    (AllDel (SDer.sImpR hm hsub s) ↔ AllDel s) := Iff.rfl

theorem allDel_sFour {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer true Γ₁ [b]} : (AllDel (SDer.sFour hm hsub s) ↔ AllDel s) := Iff.rfl

theorem allDel_sT {Γ Δ Γ₁ : List Formula} {b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ Γ}
    {s : SDer true (b :: Γ₁) Δ} : (AllDel (SDer.sT hm hsub s) ↔ AllDel s) := Iff.rfl

theorem allDel_sMon {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: Γ₁) [θ]} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    (AllDel (SDer.sMon h1 h2 hsub s1 s2 s3) ↔
      AllDel s1 ∧ AllDel s2 ∧ AllDel s3) := Iff.rfl

theorem allDel_sD1 {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s : SDer true (φ :: Γ₁) []} :
    (AllDel (SDer.sD1 (Δ := Δ) h1 hsub s) ↔ AllDel s) := Iff.rfl

theorem allDel_sD2 {Γ Δ Γ₁ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ}
    {s1 : SDer true (φ :: θ :: Γ₁) []} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    (AllDel (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) ↔
      AllDel s1 ∧ AllDel s2 ∧ AllDel s3) := Iff.rfl

theorem allDel_sCut_iff {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ) :
    (AllDel (SDer.sCut hc u v) ↔ DelCut u v ∧ AllDel u ∧ AllDel v) := Iff.rfl



/-! ### Weakening and congruence preserve the class

The class is read off `UsesRoot` and the two case matrices, all of which mention
only the principals of the rules and the `Uses` relation of the premises.  A
weakening or a context congruence preserves every principal and every premise up
to the same operation, so all four components transport. -/

theorem usesRoot_mono_iff :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ) {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') {a : Formula},
      (UsesRoot a (SDer.mono t hΓ hΔ) ↔ UsesRoot a t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | botL hb => intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]
  | sCut hc u v ihu ihv =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, UsesRoot]

theorem rectLeft_mono_iff :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ) {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') {a : Formula},
      (RectLeft a (SDer.mono t hΓ hΔ) ↔ RectLeft a t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectLeft]
  | botL hb => intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectLeft]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ a
      simp only [SDer.mono, RectLeft]
      rw [uses_mono_iff (a := a) s1 (fun z hz => hz) (sub_cons hΔ),
        uses_mono_iff (a := a) s2 (sub_cons (fun z hz => hz)) hΔ]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectLeft]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectLeft]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a
      simp only [SDer.mono, RectLeft]
      rw [uses_mono_iff (a := a) s (sub_cons (fun z hz => hz)) hΔ]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectLeft]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectLeft]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectLeft]
  | sCut hc u v ihu ihv =>
      intro Γ' Δ' hΓ hΔ a
      simp only [SDer.mono, RectLeft]
      rw [uses_mono_iff (a := a) u hΓ (sub_cons hΔ),
        uses_mono_iff (a := a) v (sub_cons hΓ) hΔ]

theorem rectRight_mono_iff :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ) {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') {a : Formula},
      (RectRight a (SDer.mono t hΓ hΔ) ↔ RectRight a t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | botL hb => intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a
      simp only [SDer.mono, RectRight]
      rw [uses_mono_iff (a := a) s (sub_cons hΓ) (fun z hz => hz)]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ a; simp only [SDer.mono, RectRight]
  | sCut hc u v ihu ihv =>
      intro Γ' Δ' hΓ hΔ a
      simp only [SDer.mono, RectRight]
      rw [uses_mono_iff (a := a) u hΓ (sub_cons hΔ),
        uses_mono_iff (a := a) v (sub_cons hΓ) hΔ]

theorem delCut_mono_iff {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    (DelCut (SDer.mono L hΓ (sub_cons hΔ)) (SDer.mono R (sub_cons hΓ) hΔ) ↔
      DelCut L R) := by
  simp only [DelCut]
  rw [usesRoot_mono_iff L hΓ (sub_cons hΔ), rectLeft_mono_iff L hΓ (sub_cons hΔ),
    usesRoot_mono_iff R (sub_cons hΓ) hΔ, rectRight_mono_iff R (sub_cons hΓ) hΔ]

theorem allDel_mono_iff :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ) {Γ' Δ' : List Formula}
      (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
      (AllDel (SDer.mono t hΓ hΔ) ↔ AllDel t) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, AllDel]
  | botL hb => intro Γ' Δ' hΓ hΔ; simp only [SDer.mono, AllDel]
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      rw [ih1 (fun z hz => hz) (sub_cons hΔ), ih2 (sub_cons (fun z hz => hz)) hΔ]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      rw [ih (sub_cons hΓ) (fun z hz => hz)]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      exact ih (fun z hz => hz) (fun z hz => hz)
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      rw [ih (sub_cons (fun z hz => hz)) hΔ]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      rw [ih1 (fun z hz => hz) (fun z hz => hz), ih2 (fun z hz => hz) (fun z hz => hz),
        ih3 (fun z hz => hz) (fun z hz => hz)]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      rw [ih (fun z hz => hz) (fun z hz => hz)]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      rw [ih1 (fun z hz => hz) (fun z hz => hz), ih2 (fun z hz => hz) (fun z hz => hz),
        ih3 (fun z hz => hz) (fun z hz => hz)]
  | sCut hc u v ihu ihv =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, AllDel]
      rw [delCut_mono_iff u v hΓ hΔ, ihu hΓ (sub_cons hΔ), ihv (sub_cons hΓ) hΔ]

theorem usesRoot_congr_iff {Γ Δ Γ' Δ' : List Formula} (t : SDer true Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') {a : Formula} :
    (UsesRoot a (SDer.congr t hΓ hΔ) ↔ UsesRoot a t) :=
  usesRoot_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem rectLeft_congr_iff {Γ Δ Γ' Δ' : List Formula} (t : SDer true Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') {a : Formula} :
    (RectLeft a (SDer.congr t hΓ hΔ) ↔ RectLeft a t) :=
  rectLeft_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem rectRight_congr_iff {Γ Δ Γ' Δ' : List Formula} (t : SDer true Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') {a : Formula} :
    (RectRight a (SDer.congr t hΓ hΔ) ↔ RectRight a t) :=
  rectRight_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

theorem allDel_congr_iff {Γ Δ Γ' Δ' : List Formula} (t : SDer true Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    (AllDel (SDer.congr t hΓ hΔ) ↔ AllDel t) :=
  allDel_mono_iff t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

/-- The cut count is invariant under context congruence. -/
theorem cutCount_congr {c : Bool} {Γ Δ Γ' Δ' : List Formula} (t : SDer c Γ Δ)
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    cutCount (SDer.congr t hΓ hΔ) = cutCount t :=
  cutCount_mono t (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)

/-! ## 2. The erasure invariants

`GbMDLCbB.erase_left` / `erase_right` rebuild a derivation over a narrowed
conclusion context with the same rule skeleton, the same principals, the same cut
rank, `SatCl`, and every `NoCopy` obligation.  For the innermost-first step three
further invariants are needed, each of which follows from the skeleton being
preserved:

* `cutCount` and `ssize` are unchanged — the number of cut nodes and of rule nodes
  is untouched by the erasure — so the deleted cut is the only node lost, which is
  what turns `scrk`'s weak bound into a strict one;
* `Uses`, `RectLeft` and `RectRight` are unchanged — the erasure removes passive
  context occurrences only, never a principal — so the deletability condition of
  every *remaining* cut is inherited;
* hence the deletion class `AllDel` is closed under the erasure.

The three are proved together with the existing erasure outputs, since all of them
are read off the same rule skeleton. -/

/-- The full invariant bundle of an erasure: the narrowed derivation has the same
rule count, cut count and cut rank, and transports every `NoCopy` obligation, the
`Uses` relation, both case matrices, and the deletion class. -/
structure EraseData {Γ Δ Γ' Δ' : List Formula}
    (t : SDer true Γ Δ) (t' : SDer true Γ' Δ') : Prop where
  scrk_eq : scrk t' = scrk t
  cutCount_eq : cutCount t' = cutCount t
  ssize_eq : ssize t' = ssize t
  noCopy : ∀ d, NoCopy d t → NoCopy d t'
  uses : ∀ a, Uses a t' ↔ Uses a t
  usesRoot : ∀ a, UsesRoot a t' ↔ UsesRoot a t
  rectLeft : ∀ a, RectLeft a t' ↔ RectLeft a t
  rectRight : ∀ a, RectRight a t' ↔ RectRight a t
  allDel : AllDel t → AllDel t'

theorem erase_left_rich {c : Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ) :
    ∀ (Γ' : List Formula), ¬ Uses c t → NoCopy c t → SameExcept c Γ Γ' → SatCl t →
      ∃ t' : SDer true Γ' Δ, EraseData t t' ∧ SatCl t' := by
  induction t with
  | ax hp hq =>
      intro Γ' hnot _ hse _
      simp only [Uses] at hnot
      refine ⟨SDer.ax (mem_of_sameExcept hse hp (fun he => hnot he.symm)) hq,
        ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro d _
        simp only [NoCopy]
      · intro a
        simp only [Uses]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro _
        simp only [AllDel]
      · simp only [SatCl]
  | botL hb =>
      intro Γ' hnot _ hse _
      simp only [Uses] at hnot
      refine ⟨SDer.botL (mem_of_sameExcept hse hb (fun he => hnot he.symm)),
        ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro d _
        simp only [NoCopy]
      · intro a
        simp only [Uses]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro _
        simp only [AllDel]
      · simp only [SatCl]
  | sImpL hm hsub P1 P2 ih1 ih2 =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inl h))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr h))
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hnc1, hnc2⟩ := hnc
      obtain ⟨hcl1, hcl2⟩ := (satCl_sImpL).mp hcl
      obtain ⟨P1', hd1, hc1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hd2, hc2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      refine ⟨SDer.sImpL (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm)))
        (fun z hz => mem_of_sameExcept hse (hsub z hz) (fun he => hc1 (he ▸ hz))) P1' P2',
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sImpL, scrk_sImpL, hd1.scrk_eq, hd2.scrk_eq]
      · rw [cutCount_sImpL, cutCount_sImpL, hd1.cutCount_eq, hd2.cutCount_eq]
      · rw [ssize_sImpL, ssize_sImpL, hd1.ssize_eq, hd2.ssize_eq]
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hd1.noCopy d hd.2.1, hd2.noCopy d hd.2.2⟩
      · intro a
        simp only [Uses]
        rw [hd1.uses a, hd2.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
        rw [hd1.uses a, hd2.uses a]
      · intro a
        simp only [RectRight]
      · intro hd
        simp only [AllDel] at hd ⊢
        exact ⟨hd1.allDel hd.1, hd2.allDel hd.2⟩
      · exact (satCl_sImpL).mpr ⟨hc1', hc2'⟩
  | sImpR hm hsub P ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c P := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncP⟩ := hnc
      obtain ⟨P', hd, hcl'⟩ := ih _ hn hncP (sameExcept_cons hse _) ((satCl_sImpR).mp hcl)
      refine ⟨SDer.sImpR hm hsub P', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sImpR, scrk_sImpR, hd.scrk_eq]
      · rw [cutCount_sImpR, cutCount_sImpR, hd.cutCount_eq]
      · rw [ssize_sImpR, ssize_sImpR, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
        rw [hd.uses a]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sImpR).mpr hcl'
  | sFour hm hsub A ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncA⟩ := hnc
      obtain ⟨A', hd, hcl'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sFour).mp hcl)
      refine ⟨SDer.sFour hm (fun z hz => ?_) A', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sFour, scrk_sFour, hd.scrk_eq]
      · rw [cutCount_sFour, cutCount_sFour, hd.cutCount_eq]
      · rw [ssize_sFour, ssize_sFour, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sFour).mpr hcl'
  | sT hm hsub B ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c B := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncB⟩ := hnc
      obtain ⟨B', hd, hcl'⟩ := ih _ hn hncB (sameExcept_refl c _) ((satCl_sT).mp hcl)
      refine ⟨SDer.sT (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm)))
        (fun z hz => mem_of_sameExcept hse (hsub z hz) (fun he => hc1 (he ▸ hz))) B',
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sT, scrk_sT, hd.scrk_eq]
      · rw [cutCount_sT, cutCount_sT, hd.cutCount_eq]
      · rw [ssize_sT, ssize_sT, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
        rw [hd.uses a]
      · intro a
        simp only [RectRight]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sT).mpr hcl'
  | sMon h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sMon).mp hcl
      obtain ⟨P1', hd1, hc1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hd2, hc2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hd3, hc3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sMon (mem_of_sameExcept hse h1 (fun he => hnot (Or.inl he.symm))) h2
        (fun z hz => ?_) P1' P2' P3', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sMon, scrk_sMon, hd1.scrk_eq, hd2.scrk_eq, hd3.scrk_eq]
      · rw [cutCount_sMon, cutCount_sMon, hd1.cutCount_eq, hd2.cutCount_eq, hd3.cutCount_eq]
      · rw [ssize_sMon, ssize_sMon, hd1.ssize_eq, hd2.ssize_eq, hd3.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd1.noCopy d hd'.2.1, hd2.noCopy d hd'.2.2.1, hd3.noCopy d hd'.2.2.2⟩
      · intro a
        simp only [Uses]
        rw [hd1.uses a, hd2.uses a, hd3.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        simp only [AllDel] at hd' ⊢
        exact ⟨hd1.allDel hd'.1, hd2.allDel hd'.2.1, hd3.allDel hd'.2.2⟩
      · exact (satCl_sMon).mpr ⟨hc1', hc2', hc3'⟩
  | sD1 h1 hsub A ih =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncA⟩ := hnc
      obtain ⟨A', hd, hcl'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sD1).mp hcl)
      refine ⟨SDer.sD1 (mem_of_sameExcept hse h1 (fun he => hnot (Or.inl he.symm)))
        (fun z hz => ?_) A', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sD1, scrk_sD1, hd.scrk_eq]
      · rw [cutCount_sD1, cutCount_sD1, hd.cutCount_eq]
      · rw [ssize_sD1, ssize_sD1, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sD1).mpr hcl'
  | sD2 h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sD2).mp hcl
      obtain ⟨P1', hd1, hc1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hd2, hc2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hd3, hc3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sD2 (mem_of_sameExcept hse h1 (fun he => hnot (Or.inl he.symm)))
        (mem_of_sameExcept hse h2 (fun he => hnot (Or.inr (Or.inl he.symm))))
        (fun z hz => ?_) P1' P2' P3', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · obtain ⟨hzΓ, hzB⟩ := mem_boxes.mp (hsub z hz)
        exact mem_boxes.mpr ⟨mem_of_sameExcept hse hzΓ (fun he => hc1 (he ▸ hz)), hzB⟩
      · rw [scrk_sD2, scrk_sD2, hd1.scrk_eq, hd2.scrk_eq, hd3.scrk_eq]
      · rw [cutCount_sD2, cutCount_sD2, hd1.cutCount_eq, hd2.cutCount_eq, hd3.cutCount_eq]
      · rw [ssize_sD2, ssize_sD2, hd1.ssize_eq, hd2.ssize_eq, hd3.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd1.noCopy d hd'.2.1, hd2.noCopy d hd'.2.2.1, hd3.noCopy d hd'.2.2.2⟩
      · intro a
        simp only [Uses]
        rw [hd1.uses a, hd2.uses a, hd3.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        simp only [AllDel] at hd' ⊢
        exact ⟨hd1.allDel hd'.1, hd2.allDel hd'.2.1, hd3.allDel hd'.2.2⟩
      · exact (satCl_sD2).mpr ⟨hc1', hc2', hc3'⟩
  | sCut hc u v ihu ihv =>
      rename_i a
      intro Γ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hnu : ¬ Uses c u := fun h => hnot (Or.inl h)
      have hnv : ¬ Uses c v := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hncu, hncv⟩ := hnc
      obtain ⟨hcob, hclu, hclv⟩ := (satCl_cut hc u v).mp hcl
      obtain ⟨u', hdu, hcu'⟩ := ihu Γ' hnu hncu hse hclu
      obtain ⟨v', hdv, hcv'⟩ := ihv (a :: Γ') hnv hncv (sameExcept_cons hse a) hclv
      refine ⟨SDer.sCut hc u' v', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sCut, scrk_sCut, hdu.scrk_eq, hdv.scrk_eq]
      · rw [cutCount_sCut, cutCount_sCut, hdu.cutCount_eq, hdv.cutCount_eq]
      · rw [ssize_sCut, ssize_sCut, hdu.ssize_eq, hdv.ssize_eq]
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hdu.noCopy d hd.1, hdv.noCopy d hd.2⟩
      · intro a'
        simp only [Uses]
        rw [hdu.uses a', hdv.uses a']
      · intro a'
        simp only [UsesRoot]
      · intro a'
        simp only [RectLeft]
        rw [hdu.uses a', hdv.uses a']
      · intro a'
        simp only [RectRight]
        rw [hdu.uses a', hdv.uses a']
      · intro hd
        simp only [AllDel] at hd ⊢
        obtain ⟨hdel, hduA, hdvA⟩ := hd
        refine ⟨?_, hdu.allDel hduA, hdv.allDel hdvA⟩
        rcases hdel with ⟨hr, hL⟩ | ⟨hr, hR⟩
        · exact Or.inl ⟨fun h => hr ((hdu.usesRoot a).mp h), (hdu.rectLeft a).mpr hL⟩
        · exact Or.inr ⟨fun h => hr ((hdv.usesRoot a).mp h), (hdv.rectRight a).mpr hR⟩
      · exact (satCl_cut hc u' v').mpr
          ⟨fun d hd => ⟨hdu.noCopy d (hcob d hd).1, hdv.noCopy d (hcob d hd).2⟩, hcu', hcv'⟩

/-- **The left erasure, with the full invariant bundle.** -/
theorem erase_left_rich_at {c : Formula} {Γ Δ : List Formula} (t : SDer true (c :: Γ) Δ)
    (hnot : ¬ Uses c t) (hnc : NoCopy c t) (hcl : SatCl t) :
    ∃ t' : SDer true Γ Δ, EraseData t t' ∧ SatCl t' :=
  erase_left_rich t Γ hnot hnc
    ⟨fun z hz => List.mem_cons_of_mem c hz, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr rfl
      · exact Or.inl hz⟩ hcl


theorem erase_right_rich {c : Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ) :
    ∀ (Δ' : List Formula), ¬ Uses c t → NoCopy c t → SameExcept c Δ Δ' → SatCl t →
      ∃ t' : SDer true Γ Δ', EraseData t t' ∧ SatCl t' := by
  induction t with
  | ax hp hq =>
      intro Δ' hnot _ hse _
      simp only [Uses] at hnot
      refine ⟨SDer.ax hp (mem_of_sameExcept hse hq (fun he => hnot he.symm)),
        ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro d _
        simp only [NoCopy]
      · intro a
        simp only [Uses]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro _
        simp only [AllDel]
      · simp only [SatCl]
  | botL hb =>
      intro Δ' _ _ _ _
      refine ⟨SDer.botL hb, ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro d _
        simp only [NoCopy]
      · intro a
        simp only [Uses]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro _
        simp only [AllDel]
      · simp only [SatCl]
  | sImpL hm hsub P1 P2 ih1 ih2 =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inl h))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr h))
      simp only [NoCopy] at hnc
      obtain ⟨-, hnc1, hnc2⟩ := hnc
      obtain ⟨hcl1, hcl2⟩ := (satCl_sImpL).mp hcl
      obtain ⟨P1', hd1, hc1'⟩ := ih1 _ hn1 hnc1 (sameExcept_cons_implicit hse) hcl1
      obtain ⟨P2', hd2, hc2'⟩ := ih2 Δ' hn2 hnc2 hse hcl2
      refine ⟨SDer.sImpL hm hsub P1' P2', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sImpL, scrk_sImpL, hd1.scrk_eq, hd2.scrk_eq]
      · rw [cutCount_sImpL, cutCount_sImpL, hd1.cutCount_eq, hd2.cutCount_eq]
      · rw [ssize_sImpL, ssize_sImpL, hd1.ssize_eq, hd2.ssize_eq]
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hd.1, hd1.noCopy d hd.2.1, hd2.noCopy d hd.2.2⟩
      · intro a
        simp only [Uses]
        rw [hd1.uses a, hd2.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
        rw [hd1.uses a, hd2.uses a]
      · intro a
        simp only [RectRight]
      · intro hd
        simp only [AllDel] at hd ⊢
        exact ⟨hd1.allDel hd.1, hd2.allDel hd.2⟩
      · exact (satCl_sImpL).mpr ⟨hc1', hc2'⟩
  | sImpR hm hsub P ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c P := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hc1, hncP⟩ := hnc
      have hsub' : ∀ z ∈ ([] : List Formula), z ∈ Δ' := by
        intro z hz
        exact absurd hz (by simp)
      obtain ⟨P', hd, hcl'⟩ := ih _ hn hncP (sameExcept_refl c _) ((satCl_sImpR).mp hcl)
      refine ⟨SDer.sImpR (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm)))
        (fun z hz => mem_of_sameExcept hse (hsub z hz) (fun he => hc1 (he ▸ hz))) P',
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sImpR, scrk_sImpR, hd.scrk_eq]
      · rw [cutCount_sImpR, cutCount_sImpR, hd.cutCount_eq]
      · rw [ssize_sImpR, ssize_sImpR, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
        rw [hd.uses a]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sImpR).mpr hcl'
  | sFour hm hsub A ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncA⟩ := hnc
      obtain ⟨A', hd, hcl'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sFour).mp hcl)
      refine ⟨SDer.sFour (mem_of_sameExcept hse hm (fun he => hnot (Or.inl he.symm))) hsub A',
        ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sFour, scrk_sFour, hd.scrk_eq]
      · rw [cutCount_sFour, cutCount_sFour, hd.cutCount_eq]
      · rw [ssize_sFour, ssize_sFour, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sFour).mpr hcl'
  | sT hm hsub B ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c B := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncB⟩ := hnc
      obtain ⟨B', hd, hcl'⟩ := ih Δ' hn hncB hse ((satCl_sT).mp hcl)
      refine ⟨SDer.sT hm hsub B', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sT, scrk_sT, hd.scrk_eq]
      · rw [cutCount_sT, cutCount_sT, hd.cutCount_eq]
      · rw [ssize_sT, ssize_sT, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
        rw [hd.uses a]
      · intro a
        simp only [RectRight]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sT).mpr hcl'
  | sMon h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨-, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sMon).mp hcl
      obtain ⟨P1', hd1, hc1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hd2, hc2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hd3, hc3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sMon h1 (mem_of_sameExcept hse h2 (fun he => hnot (Or.inr (Or.inl he.symm))))
        hsub P1' P2' P3', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sMon, scrk_sMon, hd1.scrk_eq, hd2.scrk_eq, hd3.scrk_eq]
      · rw [cutCount_sMon, cutCount_sMon, hd1.cutCount_eq, hd2.cutCount_eq, hd3.cutCount_eq]
      · rw [ssize_sMon, ssize_sMon, hd1.ssize_eq, hd2.ssize_eq, hd3.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd1.noCopy d hd'.2.1, hd2.noCopy d hd'.2.2.1, hd3.noCopy d hd'.2.2.2⟩
      · intro a
        simp only [Uses]
        rw [hd1.uses a, hd2.uses a, hd3.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        simp only [AllDel] at hd' ⊢
        exact ⟨hd1.allDel hd'.1, hd2.allDel hd'.2.1, hd3.allDel hd'.2.2⟩
      · exact (satCl_sMon).mpr ⟨hc1', hc2', hc3'⟩
  | sD1 h1 hsub A ih =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn : ¬ Uses c A := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨-, hncA⟩ := hnc
      obtain ⟨A', hd, hcl'⟩ := ih _ hn hncA (sameExcept_refl c _) ((satCl_sD1).mp hcl)
      refine ⟨SDer.sD1 h1 hsub A', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sD1, scrk_sD1, hd.scrk_eq]
      · rw [cutCount_sD1, cutCount_sD1, hd.cutCount_eq]
      · rw [ssize_sD1, ssize_sD1, hd.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd.noCopy d hd'.2⟩
      · intro a
        simp only [Uses]
        rw [hd.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        exact hd.allDel hd'
      · exact (satCl_sD1).mpr hcl'
  | sD2 h1 h2 hsub P1 P2 P3 ih1 ih2 ih3 =>
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hn1 : ¬ Uses c P1 := fun h => hnot (Or.inr (Or.inr (Or.inl h)))
      have hn2 : ¬ Uses c P2 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have hn3 : ¬ Uses c P3 := fun h => hnot (Or.inr (Or.inr (Or.inr (Or.inr h))))
      simp only [NoCopy] at hnc
      obtain ⟨-, hnc1, hnc2, hnc3⟩ := hnc
      obtain ⟨hcl1, hcl2, hcl3⟩ := (satCl_sD2).mp hcl
      obtain ⟨P1', hd1, hc1'⟩ := ih1 _ hn1 hnc1 (sameExcept_refl c _) hcl1
      obtain ⟨P2', hd2, hc2'⟩ := ih2 _ hn2 hnc2 (sameExcept_refl c _) hcl2
      obtain ⟨P3', hd3, hc3'⟩ := ih3 _ hn3 hnc3 (sameExcept_refl c _) hcl3
      refine ⟨SDer.sD2 h1 h2 hsub P1' P2' P3', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sD2, scrk_sD2, hd1.scrk_eq, hd2.scrk_eq, hd3.scrk_eq]
      · rw [cutCount_sD2, cutCount_sD2, hd1.cutCount_eq, hd2.cutCount_eq, hd3.cutCount_eq]
      · rw [ssize_sD2, ssize_sD2, hd1.ssize_eq, hd2.ssize_eq, hd3.ssize_eq]
      · intro d hd'
        simp only [NoCopy] at hd' ⊢
        exact ⟨hd'.1, hd1.noCopy d hd'.2.1, hd2.noCopy d hd'.2.2.1, hd3.noCopy d hd'.2.2.2⟩
      · intro a
        simp only [Uses]
        rw [hd1.uses a, hd2.uses a, hd3.uses a]
      · intro a
        simp only [UsesRoot]
      · intro a
        simp only [RectLeft]
      · intro a
        simp only [RectRight]
      · intro hd'
        simp only [AllDel] at hd' ⊢
        exact ⟨hd1.allDel hd'.1, hd2.allDel hd'.2.1, hd3.allDel hd'.2.2⟩
      · exact (satCl_sD2).mpr ⟨hc1', hc2', hc3'⟩
  | sCut hc u v ihu ihv =>
      rename_i a
      intro Δ' hnot hnc hse hcl
      simp only [Uses] at hnot
      have hnu : ¬ Uses c u := fun h => hnot (Or.inl h)
      have hnv : ¬ Uses c v := fun h => hnot (Or.inr h)
      simp only [NoCopy] at hnc
      obtain ⟨hncu, hncv⟩ := hnc
      obtain ⟨hcob, hclu, hclv⟩ := (satCl_cut hc u v).mp hcl
      obtain ⟨u', hdu, hcu'⟩ := ihu (a :: Δ') hnu hncu (sameExcept_cons hse a) hclu
      obtain ⟨v', hdv, hcv'⟩ := ihv Δ' hnv hncv hse hclv
      refine ⟨SDer.sCut hc u' v', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [scrk_sCut, scrk_sCut, hdu.scrk_eq, hdv.scrk_eq]
      · rw [cutCount_sCut, cutCount_sCut, hdu.cutCount_eq, hdv.cutCount_eq]
      · rw [ssize_sCut, ssize_sCut, hdu.ssize_eq, hdv.ssize_eq]
      · intro d hd
        simp only [NoCopy] at hd ⊢
        exact ⟨hdu.noCopy d hd.1, hdv.noCopy d hd.2⟩
      · intro a'
        simp only [Uses]
        rw [hdu.uses a', hdv.uses a']
      · intro a'
        simp only [UsesRoot]
      · intro a'
        simp only [RectLeft]
        rw [hdu.uses a', hdv.uses a']
      · intro a'
        simp only [RectRight]
        rw [hdu.uses a', hdv.uses a']
      · intro hd
        simp only [AllDel] at hd ⊢
        obtain ⟨hdel, hduA, hdvA⟩ := hd
        refine ⟨?_, hdu.allDel hduA, hdv.allDel hdvA⟩
        rcases hdel with ⟨hr, hL⟩ | ⟨hr, hR⟩
        · exact Or.inl ⟨fun h => hr ((hdu.usesRoot a).mp h), (hdu.rectLeft a).mpr hL⟩
        · exact Or.inr ⟨fun h => hr ((hdv.usesRoot a).mp h), (hdv.rectRight a).mpr hR⟩
      · exact (satCl_cut hc u' v').mpr
          ⟨fun d hd => ⟨hdu.noCopy d (hcob d hd).1, hdv.noCopy d (hcob d hd).2⟩, hcu', hcv'⟩

/-- **The right erasure, with the full invariant bundle.** -/
theorem erase_right_rich_at {c : Formula} {Γ Δ : List Formula} (t : SDer true Γ (c :: Δ))
    (hnot : ¬ Uses c t) (hnc : NoCopy c t) (hcl : SatCl t) :
    ∃ t' : SDer true Γ Δ, EraseData t t' ∧ SatCl t' :=
  erase_right_rich t Δ hnot hnc
    ⟨fun z hz => List.mem_cons_of_mem c hz, fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact Or.inr rfl
      · exact Or.inl hz⟩ hcl

/-! ## 3. The sharp deletion rows -/

/-! ### Left-premise rows -/

theorem del_left_ax_sharp {Γ Δ : List Formula} {a : Formula} {p : Nat} {S : List Formula}
    (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ a :: Δ)
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.ax hp hq : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤ cutCount (SDer.ax hp hq : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.ax hp hq : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨-, -, hclR⟩ := (satCl_cut rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R).mp hS.1
  obtain ⟨-, hnR⟩ :=
    (noCopyAll_cut_iff rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R).mp hS.2
  obtain ⟨-, -, hALR⟩ :=
    (allDel_sCut_iff rfl (SDer.ax hp hq : SDer true Γ (a :: Δ)) R).mp hAL
  by_cases hpa : a = Formula.atom p
  · refine ⟨SDer.mono R (fun z hz => ?_) (fun z hz => hz), ?_, ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · rw [hpa]; exact hp
      · exact hz
    · rw [scrk_mono]; exact Nat.le_max_right _ _
    · rw [cutCount_mono]; omega
    · rw [ssize_mono]; exact Nat.le_max_right _ _
    · exact ⟨(satCl_mono_iff R _ _).mpr hclR, (noCopyAll_mono_iff R _ _).mpr hnR⟩
    · exact (allDel_mono_iff R _ _).mpr hALR
  · refine ⟨SDer.ax hp (mem_of_cons_of_ne hq (fun h => hpa h.symm)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [scrk_ax]; omega
    · rw [cutCount_ax]; omega
    · rw [ssize_ax]; exact Nat.le_max_left _ _
    · exact ⟨by simp only [SatCl], fun z _ => by simp only [NoCopy]⟩
    · exact trivial

theorem del_left_botL_sharp {Γ Δ : List Formula} {a : Formula} {S : List Formula}
    (hb : Formula.bot ∈ Γ) (R : SDer true (a :: Γ) Δ)
    (_hS : SatClS S (SDer.sCut rfl (SDer.botL hb : SDer true Γ (a :: Δ)) R))
    (_hAL : AllDel (SDer.sCut rfl (SDer.botL hb : SDer true Γ (a :: Δ)) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.botL hb : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤ cutCount (SDer.botL hb : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.botL hb : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  exact ⟨SDer.botL hb, by rw [scrk_botL]; exact Nat.le_max_left _ _,
    by rw [cutCount_botL]; omega,
    by rw [ssize_botL]; exact Nat.le_max_left _ _,
    ⟨by simp only [SatCl], fun z _ => by simp only [NoCopy]⟩,
    trivial⟩

theorem del_left_sImpR_sharp {Γ Δ Δ₁ : List Formula} {a x y : Formula} {S : List Formula}
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (P : SDer true (x :: Γ) (y :: Δ₁))
    (R : SDer true (a :: Γ) Δ)
    (hroot : ¬ UsesRoot a (SDer.sImpR hm hsub P))
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub P) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sImpR hm hsub P) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.sImpR hm hsub P : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤ cutCount (SDer.sImpR hm hsub P : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.sImpR hm hsub P : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sImpR hm hsub P) R).mp hS.1
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sImpR hm hsub P) R).mp hS.2
  obtain ⟨-, hALL, -⟩ := (allDel_sCut_iff rfl (SDer.sImpR hm hsub P) R).mp hAL
  have hnc : NoCopy a (SDer.sImpR hm hsub P) := (hclob a (self_mem_sub a)).1
  have hne : a ∉ Δ₁ := ((noCopy_sImpR_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ Δ₁, z ∈ Δ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.imp x y ∈ Δ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sImpR hm' hsub' P,
    by rw [scrk_sImpR, scrk_sImpR]; exact Nat.le_max_left _ _,
    by rw [cutCount_sImpR, cutCount_sImpR]; omega,
    by rw [ssize_sImpR, ssize_sImpR]; exact Nat.le_max_left _ _,
    ⟨(satCl_sImpR).mpr ((satCl_sImpR).mp hclL),
      fun z hz => (noCopy_sImpR_iff).mpr ((noCopy_sImpR_iff).mp (hnL z hz))⟩,
    (allDel_sImpR).mpr ((allDel_sImpR).mp hALL)⟩

theorem del_left_sFour_sharp {Γ Δ T : List Formula} {a b : Formula} {S : List Formula}
    (hm : Formula.box b ∈ a :: Δ) (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (A : SDer true T [b]) (R : SDer true (a :: Γ) Δ)
    (hroot : ¬ UsesRoot a (SDer.sFour hm hsub A))
    (hS : SatClS S (SDer.sCut rfl (SDer.sFour hm hsub A) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sFour hm hsub A) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.sFour hm hsub A : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤ cutCount (SDer.sFour hm hsub A : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.sFour hm hsub A : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sFour hm hsub A) R).mp hS.1
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sFour hm hsub A) R).mp hS.2
  obtain ⟨-, hALL, -⟩ := (allDel_sCut_iff rfl (SDer.sFour hm hsub A) R).mp hAL
  have hm' : Formula.box b ∈ Δ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sFour hm' hsub A,
    by rw [scrk_sFour, scrk_sFour]; exact Nat.le_max_left _ _,
    by rw [cutCount_sFour, cutCount_sFour]; omega,
    by rw [ssize_sFour, ssize_sFour]; exact Nat.le_max_left _ _,
    ⟨(satCl_sFour).mpr ((satCl_sFour).mp hclL),
      fun z hz => (noCopy_sFour_iff).mpr ((noCopy_sFour_iff).mp (hnL z hz))⟩,
    (allDel_sFour).mpr ((allDel_sFour).mp hALL)⟩

theorem del_left_sMon_sharp {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ a :: Δ)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ) Δ)
    (hroot : ¬ UsesRoot a (SDer.sMon h1 h2 hsub P1 P2 P3))
    (hS : SatClS S (SDer.sCut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.sMon h1 h2 hsub P1 P2 P3 : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤
        cutCount (SDer.sMon h1 h2 hsub P1 P2 P3 : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.sMon h1 h2 hsub P1 P2 P3 : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hS.1
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hS.2
  obtain ⟨-, hALL, -⟩ := (allDel_sCut_iff rfl (SDer.sMon h1 h2 hsub P1 P2 P3) R).mp hAL
  have h2' : Formula.ob θ χ ∈ Δ := mem_of_cons_of_ne h2 (fun h => hroot (Or.inr h.symm))
  exact ⟨SDer.sMon h1 h2' hsub P1 P2 P3,
    by rw [scrk_sMon, scrk_sMon]; exact Nat.le_max_left _ _,
    by rw [cutCount_sMon, cutCount_sMon]; omega,
    by rw [ssize_sMon, ssize_sMon]; exact Nat.le_max_left _ _,
    ⟨(satCl_sMon).mpr ((satCl_sMon).mp hclL),
      fun z hz => (noCopy_sMon_iff).mpr ((noCopy_sMon_iff).mp (hnL z hz))⟩,
    (allDel_sMon).mpr ((allDel_sMon).mp hALL)⟩

theorem del_left_sD1_sharp {Γ Δ T : List Formula} {a φ ψ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P : SDer true (φ :: T) [])
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.sD1 (Δ := a :: Δ) h1 hsub P : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤
        cutCount (SDer.sD1 (Δ := a :: Δ) h1 hsub P : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤
        max (ssize (SDer.sD1 (Δ := a :: Δ) h1 hsub P : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨-, hclL, -⟩ :=
    (satCl_cut rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hS.1
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hS.2
  obtain ⟨-, hALL, -⟩ :=
    (allDel_sCut_iff rfl (SDer.sD1 (Δ := a :: Δ) h1 hsub P) R).mp hAL
  exact ⟨SDer.sD1 (Δ := Δ) h1 hsub P,
    by rw [scrk_sD1, scrk_sD1]; exact Nat.le_max_left _ _,
    by rw [cutCount_sD1, cutCount_sD1]; omega,
    by rw [ssize_sD1, ssize_sD1]; exact Nat.le_max_left _ _,
    ⟨(satCl_sD1).mpr ((satCl_sD1).mp hclL),
      fun z hz => (noCopy_sD1_iff).mpr ((noCopy_sD1_iff).mp (hnL z hz))⟩,
    (allDel_sD1).mpr ((allDel_sD1).mp hALL)⟩

theorem del_left_sD2_sharp {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
    (hsub : ∀ z ∈ T, z ∈ boxes Γ)
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max
        (scrk (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3 : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤
        cutCount (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3 : SDer true Γ (a :: Δ)) +
          cutCount R ∧
      ssize t' ≤ max
        (ssize (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3 : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨-, hclL, -⟩ :=
    (satCl_cut rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hS.1
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hS.2
  obtain ⟨-, hALL, -⟩ :=
    (allDel_sCut_iff rfl (SDer.sD2 (Δ := a :: Δ) h1 h2 hsub P1 P2 P3) R).mp hAL
  exact ⟨SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3,
    by rw [scrk_sD2, scrk_sD2]; exact Nat.le_max_left _ _,
    by rw [cutCount_sD2, cutCount_sD2]; omega,
    by rw [ssize_sD2, ssize_sD2]; exact Nat.le_max_left _ _,
    ⟨(satCl_sD2).mpr ((satCl_sD2).mp hclL),
      fun z hz => (noCopy_sD2_iff).mpr ((noCopy_sD2_iff).mp (hnL z hz))⟩,
    (allDel_sD2).mpr ((allDel_sD2).mp hALL)⟩


theorem del_left_sImpL_sharp {Γ Δ T : List Formula} {a x y : Formula} {S : List Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hnot1 : ¬ Uses a P1) (hnot2 : ¬ Uses a P2)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.sImpL hm hsub P1 P2 : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤
        cutCount (SDer.sImpL hm hsub P1 P2 : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.sImpL hm hsub P1 P2 : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sImpL hm hsub P1 P2) R).mp hS.1
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sImpL hm hsub P1 P2) R).mp hS.2
  obtain ⟨-, hALL, -⟩ := (allDel_sCut_iff rfl (SDer.sImpL hm hsub P1 P2) R).mp hAL
  obtain ⟨hAL1, hAL2⟩ := (allDel_sImpL_iff).mp hALL
  obtain ⟨hcl1, hcl2⟩ := (satCl_sImpL).mp hclL
  have hncL : NoCopy a (SDer.sImpL hm hsub P1 P2) := (hclob a (self_mem_sub a)).1
  obtain ⟨-, hnc1, hnc2⟩ := (noCopy_sImpL_iff (a := a)).mp hncL
  have htail : ∀ z ∈ S, z ∉ T := tail_avoids_sImpL hnL
  have hn1 : NoCopyAll S P1 := fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnL z hz)).2.1
  have hn2 : NoCopyAll S P2 := fun z hz => ((noCopy_sImpL_iff (a := z)).mp (hnL z hz)).2.2
  have hsw : ∀ z, z ∈ x :: a :: Δ ↔ z ∈ a :: (x :: Δ) := fun z => mem_cons_swap x a Δ z
  obtain ⟨P1', hed1, hP1c⟩ :=
    erase_right_rich_at (SDer.congr P1 (fun _ => Iff.rfl) hsw)
      (fun h => hnot1 ((uses_congr_iff P1 (fun _ => Iff.rfl) hsw).mp h))
      (NoCopy_congr P1 hnc1 (fun _ => Iff.rfl) hsw)
      ((satCl_congr_iff P1 (fun _ => Iff.rfl) hsw).mpr hcl1)
  obtain ⟨P2', hed2, hP2c⟩ := erase_right_rich_at P2 hnot2 hnc2 hcl2
  have h1s : scrk P1' = scrk P1 := by
    rw [hed1.scrk_eq, scrk_congr P1 (fun _ => Iff.rfl) hsw]
  have h2s : scrk P2' = scrk P2 := hed2.scrk_eq
  have h1c : cutCount P1' = cutCount P1 := by
    rw [hed1.cutCount_eq, cutCount_congr P1 (fun _ => Iff.rfl) hsw]
  have h2c : cutCount P2' = cutCount P2 := hed2.cutCount_eq
  have h1z : ssize P1' = ssize P1 := by
    rw [hed1.ssize_eq, ssize_congr P1 (fun _ => Iff.rfl) hsw]
  have h2z : ssize P2' = ssize P2 := hed2.ssize_eq
  have hn1' : NoCopyAll S P1' := fun z hz =>
    hed1.noCopy z (NoCopy_congr P1 (hn1 z hz) (fun _ => Iff.rfl) hsw)
  have hn2' : NoCopyAll S P2' := fun z hz => hed2.noCopy z (hn2 z hz)
  refine ⟨SDer.sImpL hm hsub P1' P2', ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_sImpL, scrk_sImpL, h1s, h2s]
    exact Nat.le_max_left _ _
  · rw [cutCount_sImpL, cutCount_sImpL, h1c, h2c]
    omega
  · rw [ssize_sImpL, ssize_sImpL, h1z, h2z]
    exact Nat.le_max_left _ _
  · exact ⟨(satCl_sImpL).mpr ⟨hP1c, hP2c⟩,
      fun z hz => (noCopy_sImpL_iff).mpr ⟨htail z hz, hn1' z hz, hn2' z hz⟩⟩
  · exact (allDel_sImpL_iff).mpr
      ⟨hed1.allDel ((allDel_congr_iff P1 (fun _ => Iff.rfl) hsw).mpr hAL1),
       hed2.allDel hAL2⟩

theorem del_left_sT_sharp {Γ Δ T : List Formula} {a b : Formula} {S : List Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hnot : ¬ Uses a B)
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sT hm hsub B) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.sT hm hsub B : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤ cutCount (SDer.sT hm hsub B : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.sT hm hsub B : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sT hm hsub B) R).mp hS.1
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sT hm hsub B) R).mp hS.2
  obtain ⟨-, hALL, -⟩ := (allDel_sCut_iff rfl (SDer.sT hm hsub B) R).mp hAL
  have hALB : AllDel B := (allDel_sT).mp hALL
  have hnc : NoCopy a (SDer.sT hm hsub B) := (hclob a (self_mem_sub a)).1
  obtain ⟨-, hncB⟩ := (noCopy_sT_iff (a := a)).mp hnc
  have htail : ∀ z ∈ S, z ∉ T := tail_avoids_sT hnL
  have hnB : NoCopyAll S B := fun z hz => ((noCopy_sT_iff (a := z)).mp (hnL z hz)).2
  obtain ⟨B', hed, hBc⟩ := erase_right_rich_at B hnot hncB ((satCl_sT).mp hclL)
  have hnB' : NoCopyAll S B' := fun z hz => hed.noCopy z (hnB z hz)
  refine ⟨SDer.sT hm hsub B', ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_sT, scrk_sT, hed.scrk_eq]
    exact Nat.le_max_left _ _
  · rw [cutCount_sT, cutCount_sT, hed.cutCount_eq]
    omega
  · rw [ssize_sT, ssize_sT, hed.ssize_eq]
    exact Nat.le_max_left _ _
  · exact ⟨(satCl_sT).mpr hBc,
      fun z hz => (noCopy_sT_iff).mpr ⟨htail z hz, hnB' z hz⟩⟩
  · exact (allDel_sT).mpr (hed.allDel hALB)

theorem del_left_sCut_sharp {Γ Δ : List Formula} {a b : Formula} {S : List Formula}
    (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hnotU : ¬ Uses a u) (hnotV : ¬ Uses a v)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hAL : AllDel (SDer.sCut rfl (SDer.sCut hc u v) R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk (SDer.sCut hc u v : SDer true Γ (a :: Δ))) (scrk R) ∧
      cutCount t' ≤ cutCount (SDer.sCut hc u v : SDer true Γ (a :: Δ)) + cutCount R ∧
      ssize t' ≤ max (ssize (SDer.sCut hc u v : SDer true Γ (a :: Δ))) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, hclL, -⟩ := (satCl_cut rfl (SDer.sCut hc u v) R).mp hS.1
  obtain ⟨hnL, -⟩ := (noCopyAll_cut_iff rfl (SDer.sCut hc u v) R).mp hS.2
  obtain ⟨-, hALL, -⟩ := (allDel_sCut_iff rfl (SDer.sCut hc u v) R).mp hAL
  obtain ⟨hALdel, hALU, hALV⟩ := (allDel_sCut_iff hc u v).mp hALL
  have hncL : NoCopy a (SDer.sCut hc u v) := (hclob a (self_mem_sub a)).1
  obtain ⟨hncU, hncV⟩ := (noCopy_sCut_iff hc u v).mp hncL
  obtain ⟨hcob, hclU, hclV⟩ := (satCl_cut hc u v).mp hclL
  obtain ⟨hnU, hnV⟩ := (noCopyAll_cut_iff hc u v).mp hnL
  have hsw : ∀ z, z ∈ b :: a :: Δ ↔ z ∈ a :: (b :: Δ) := fun z => mem_cons_swap b a Δ z
  obtain ⟨u', hedU, hu'c⟩ :=
    erase_right_rich_at (SDer.congr u (fun _ => Iff.rfl) hsw)
      (fun h => hnotU ((uses_congr_iff u (fun _ => Iff.rfl) hsw).mp h))
      (NoCopy_congr u hncU (fun _ => Iff.rfl) hsw)
      ((satCl_congr_iff u (fun _ => Iff.rfl) hsw).mpr hclU)
  obtain ⟨v', hedV, hv'c⟩ := erase_right_rich_at v hnotV hncV hclV
  have hnU' : NoCopyAll S u' := fun z hz =>
    hedU.noCopy z (NoCopy_congr u (hnU z hz) (fun _ => Iff.rfl) hsw)
  have hnV' : NoCopyAll S v' := fun z hz => hedV.noCopy z (hnV z hz)
  refine ⟨SDer.sCut hc u' v', ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_sCut, scrk_sCut, hedU.scrk_eq, scrk_congr u (fun _ => Iff.rfl) hsw,
      hedV.scrk_eq]
    exact Nat.le_max_left _ _
  · rw [cutCount_sCut, cutCount_sCut, hedU.cutCount_eq,
      cutCount_congr u (fun _ => Iff.rfl) hsw, hedV.cutCount_eq]
    omega
  · rw [ssize_sCut, ssize_sCut, hedU.ssize_eq, ssize_congr u (fun _ => Iff.rfl) hsw,
      hedV.ssize_eq]
    exact Nat.le_max_left _ _
  · refine ⟨(satCl_cut hc u' v').mpr ⟨fun c hc' => ⟨?_, ?_⟩, hu'c, hv'c⟩,
      (noCopyAll_cut_iff hc u' v').mpr ⟨hnU', hnV'⟩⟩
    · exact hedU.noCopy c (NoCopy_congr u (hcob c hc').1 (fun _ => Iff.rfl) hsw)
    · exact hedV.noCopy c (hcob c hc').2
  · refine (allDel_sCut_iff hc u' v').mpr
      ⟨?_, hedU.allDel ((allDel_congr_iff u (fun _ => Iff.rfl) hsw).mpr hALU),
       hedV.allDel hALV⟩
    rcases hALdel with ⟨hr, hL⟩ | ⟨hr, hR⟩
    · exact Or.inl
        ⟨fun h => hr ((usesRoot_congr_iff u (fun _ => Iff.rfl) hsw).mp
            ((hedU.usesRoot b).mp h)),
          (hedU.rectLeft b).mpr ((rectLeft_congr_iff u (fun _ => Iff.rfl) hsw).mpr hL)⟩
    · exact Or.inr ⟨fun h => hr ((hedV.usesRoot b).mp h), (hedV.rectRight b).mpr hR⟩

/-- **The left dispatcher.**  An erasable root cut on `a` — `RectLeft a L` at a
left premise that does not introduce `a` at its root — is deleted into a
same-conclusion derivation with the strict accounting: cut rank at most the two
premises', cut count at most their sum (the eliminated cut is gone), size at most
their maximum, and the whole `SatClS S` component plus the deletion class. -/
theorem delCut_left_sharp {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectLeft a L) (hroot : ¬ UsesRoot a L)
    (hS : SatClS S (SDer.sCut rfl L R)) (hAL : AllDel (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk R) ∧
      cutCount t' ≤ cutCount L + cutCount R ∧
      ssize t' ≤ max (ssize L) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  cases L with
  | ax hp hq => exact del_left_ax_sharp hp hq R hS hAL
  | botL hb => exact del_left_botL_sharp hb R hS hAL
  | sImpL hm hsub P1 P2 =>
      have hd : ¬ Uses a P1 ∧ ¬ Uses a P2 := by simpa only [RectLeft] using hdel
      exact del_left_sImpL_sharp hm hsub P1 P2 R hd.1 hd.2 hS hAL
  | sImpR hm hsub P => exact del_left_sImpR_sharp hm hsub P R hroot hS hAL
  | sFour hm hsub A => exact del_left_sFour_sharp hm hsub A R hroot hS hAL
  | sT hm hsub B =>
      have hd : ¬ Uses a B := by simpa only [RectLeft] using hdel
      exact del_left_sT_sharp hm hsub B R hd hS hAL
  | sMon h1 h2 hsub P1 P2 P3 => exact del_left_sMon_sharp h1 h2 hsub P1 P2 P3 R hroot hS hAL
  | sD1 h1 hsub P => exact del_left_sD1_sharp h1 hsub P R hS hAL
  | sD2 h1 h2 hsub P1 P2 P3 => exact del_left_sD2_sharp h1 h2 hsub P1 P2 P3 R hS hAL
  | sCut hc u v =>
      have hd : ¬ Uses a u ∧ ¬ Uses a v := by simpa only [RectLeft] using hdel
      exact del_left_sCut_sharp hc u v R hd.1 hd.2 hS hAL


/-! ### Right-premise rows -/

theorem del_right_ax_sharp {Γ Δ : List Formula} {a : Formula} {p : Nat} {S : List Formula}
    (hp : Formula.atom p ∈ a :: Γ) (hq : Formula.atom p ∈ Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.ax hp hq : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤ cutCount L + cutCount (SDer.ax hp hq : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤ max (ssize L) (ssize (SDer.ax hp hq : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨-, hclL, -⟩ := (satCl_cut rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)).mp hS.1
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)).mp hS.2
  obtain ⟨-, hALL, -⟩ :=
    (allDel_sCut_iff rfl L (SDer.ax hp hq : SDer true (a :: Γ) Δ)).mp hAL
  by_cases hpa : a = Formula.atom p
  · have haΔ : a ∈ Δ := by rw [hpa]; exact hq
    refine ⟨SDer.mono L (fun z hz => hz) (fun z hz => ?_), ?_, ?_, ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact haΔ
      · exact hz
    · rw [scrk_mono]; exact Nat.le_max_left _ _
    · rw [cutCount_mono]; omega
    · rw [ssize_mono]; exact Nat.le_max_left _ _
    · exact ⟨(satCl_mono_iff L _ _).mpr hclL, (noCopyAll_mono_iff L _ _).mpr hnL⟩
    · exact (allDel_mono_iff L _ _).mpr hALL
  · refine ⟨SDer.ax (mem_of_cons_of_ne hp (fun h => hpa h.symm)) hq, ?_, ?_, ?_, ?_, ?_⟩
    · rw [scrk_ax]; omega
    · rw [cutCount_ax]; omega
    · rw [ssize_ax]; exact Nat.le_max_right _ _
    · exact ⟨by simp only [SatCl], fun z _ => by simp only [NoCopy]⟩
    · exact trivial

theorem del_right_botL_sharp {Γ Δ : List Formula} {a : Formula} {S : List Formula}
    (hb : Formula.bot ∈ a :: Γ) (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.botL hb : SDer true (a :: Γ) Δ))
    (_hS : SatClS S (SDer.sCut rfl L (SDer.botL hb : SDer true (a :: Γ) Δ)))
    (_hAL : AllDel (SDer.sCut rfl L (SDer.botL hb : SDer true (a :: Γ) Δ))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.botL hb : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤ cutCount L + cutCount (SDer.botL hb : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤ max (ssize L) (ssize (SDer.botL hb : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  simp only [UsesRoot] at hroot
  have hb' : Formula.bot ∈ Γ := mem_of_cons_of_ne hb (fun h => hroot h.symm)
  exact ⟨SDer.botL hb', by rw [scrk_botL]; exact Nat.le_max_right _ _,
    by rw [cutCount_botL]; omega,
    by rw [ssize_botL]; exact Nat.le_max_right _ _,
    ⟨by simp only [SatCl], fun z _ => by simp only [NoCopy]⟩,
    trivial⟩

theorem del_right_sImpL_sharp {Γ Δ T : List Formula} {a x y : Formula} {S : List Formula}
    (hm : Formula.imp x y ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ a :: Γ)
    (Q1 : SDer true T (x :: Δ)) (Q2 : SDer true (y :: T) Δ)
    (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sImpL hm hsub Q1 Q2))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpL hm hsub Q1 Q2)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sImpL hm hsub Q1 Q2))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.sImpL hm hsub Q1 Q2 : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤
        cutCount L + cutCount (SDer.sImpL hm hsub Q1 Q2 : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤
        max (ssize L) (ssize (SDer.sImpL hm hsub Q1 Q2 : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sImpL hm hsub Q1 Q2)).mp hS.1
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sImpL hm hsub Q1 Q2)).mp hS.2
  obtain ⟨-, -, hALR⟩ := (allDel_sCut_iff rfl L (SDer.sImpL hm hsub Q1 Q2)).mp hAL
  obtain ⟨hAL1, hAL2⟩ := (allDel_sImpL_iff).mp hALR
  have hnc : NoCopy a (SDer.sImpL hm hsub Q1 Q2) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sImpL_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.imp x y ∈ Γ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sImpL hm' hsub' Q1 Q2,
    by rw [scrk_sImpL, scrk_sImpL]; exact Nat.le_max_right _ _,
    by rw [cutCount_sImpL, cutCount_sImpL]; omega,
    by rw [ssize_sImpL, ssize_sImpL]; exact Nat.le_max_right _ _,
    ⟨(satCl_sImpL).mpr ((satCl_sImpL).mp hclR),
      fun z hz => (noCopy_sImpL_iff).mpr ((noCopy_sImpL_iff).mp (hnR z hz))⟩,
    (allDel_sImpL_iff).mpr ⟨hAL1, hAL2⟩⟩

theorem del_right_sImpR_sharp {Γ Δ Δ₁ : List Formula} {a x y : Formula} {S : List Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁))
    (L : SDer true Γ (a :: Δ))
    (hnot : ¬ Uses a Q)
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sImpR hm hsub Q))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.sImpR hm hsub Q : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤ cutCount L + cutCount (SDer.sImpR hm hsub Q : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤ max (ssize L) (ssize (SDer.sImpR hm hsub Q : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sImpR hm hsub Q)).mp hS.1
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sImpR hm hsub Q)).mp hS.2
  obtain ⟨-, -, hALR⟩ := (allDel_sCut_iff rfl L (SDer.sImpR hm hsub Q)).mp hAL
  have hALQ : AllDel Q := (allDel_sImpR).mp hALR
  have hnc : NoCopy a (SDer.sImpR hm hsub Q) := (hclob a (self_mem_sub a)).2
  obtain ⟨-, hncQ⟩ := (noCopy_sImpR_iff (a := a)).mp hnc
  have htail : ∀ z ∈ S, z ∉ Δ₁ := tail_avoids_sImpR hnR
  have hnQ : NoCopyAll S Q := ((noCopyAll_sImpR_iff).mp hnR).2
  have hsw : ∀ z, z ∈ x :: a :: Γ ↔ z ∈ a :: (x :: Γ) := fun z => mem_cons_swap x a Γ z
  obtain ⟨Q', hed, hQc⟩ :=
    erase_left_rich_at (SDer.congr Q hsw (fun _ => Iff.rfl))
      (fun h => hnot ((uses_congr_iff Q hsw (fun _ => Iff.rfl)).mp h))
      (NoCopy_congr Q hncQ hsw (fun _ => Iff.rfl))
      ((satCl_congr_iff Q hsw (fun _ => Iff.rfl)).mpr ((satCl_sImpR).mp hclR))
  have hnQ' : NoCopyAll S Q' := fun z hz =>
    hed.noCopy z ((noCopyAll_congr_iff Q hsw (fun _ => Iff.rfl)).mpr hnQ z hz)
  refine ⟨SDer.sImpR hm hsub Q', ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_sImpR, scrk_sImpR, hed.scrk_eq, scrk_congr Q hsw (fun _ => Iff.rfl)]
    exact Nat.le_max_right _ _
  · rw [cutCount_sImpR, cutCount_sImpR, hed.cutCount_eq,
      cutCount_congr Q hsw (fun _ => Iff.rfl)]
    omega
  · rw [ssize_sImpR, ssize_sImpR, hed.ssize_eq, ssize_congr Q hsw (fun _ => Iff.rfl)]
    exact Nat.le_max_right _ _
  · exact ⟨(satCl_sImpR).mpr hQc, (noCopyAll_sImpR_iff).mpr ⟨htail, hnQ'⟩⟩
  · exact (allDel_sImpR).mpr (hed.allDel ((allDel_congr_iff Q hsw (fun _ => Iff.rfl)).mpr hALQ))

theorem del_right_sFour_sharp {Γ Δ T : List Formula} {a b : Formula} {S : List Formula}
    (hm : Formula.box b ∈ Δ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (A : SDer true T [b]) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sFour hm hsub A)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sFour hm hsub A))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.sFour hm hsub A : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤ cutCount L + cutCount (SDer.sFour hm hsub A : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤ max (ssize L) (ssize (SDer.sFour hm hsub A : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sFour hm hsub A)).mp hS.1
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sFour hm hsub A)).mp hS.2
  obtain ⟨-, -, hALR⟩ := (allDel_sCut_iff rfl L (SDer.sFour hm hsub A)).mp hAL
  have hnc : NoCopy a (SDer.sFour hm hsub A) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sFour_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  exact ⟨SDer.sFour hm hsub' A,
    by rw [scrk_sFour, scrk_sFour]; exact Nat.le_max_right _ _,
    by rw [cutCount_sFour, cutCount_sFour]; omega,
    by rw [ssize_sFour, ssize_sFour]; exact Nat.le_max_right _ _,
    ⟨(satCl_sFour).mpr ((satCl_sFour).mp hclR),
      fun z hz => (noCopy_sFour_iff).mpr ((noCopy_sFour_iff).mp (hnR z hz))⟩,
    (allDel_sFour).mpr ((allDel_sFour).mp hALR)⟩

theorem del_right_sT_sharp {Γ Δ T : List Formula} {a b : Formula} {S : List Formula}
    (hm : Formula.box b ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ a :: Γ)
    (B : SDer true (b :: T) Δ) (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sT (Δ := Δ) hm hsub B))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sT (Δ := Δ) hm hsub B)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sT (Δ := Δ) hm hsub B))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.sT (Δ := Δ) hm hsub B : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤
        cutCount L + cutCount (SDer.sT (Δ := Δ) hm hsub B : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤
        max (ssize L) (ssize (SDer.sT (Δ := Δ) hm hsub B : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sT (Δ := Δ) hm hsub B)).mp hS.1
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sT (Δ := Δ) hm hsub B)).mp hS.2
  obtain ⟨-, -, hALR⟩ := (allDel_sCut_iff rfl L (SDer.sT (Δ := Δ) hm hsub B)).mp hAL
  have hnc : NoCopy a (SDer.sT (Δ := Δ) hm hsub B) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sT_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ Γ := mem_of_sub_cons_of_not_mem hsub hne
  have hm' : Formula.box b ∈ Γ := mem_of_cons_of_ne hm (fun h => hroot h.symm)
  exact ⟨SDer.sT hm' hsub' B,
    by rw [scrk_sT, scrk_sT]; exact Nat.le_max_right _ _,
    by rw [cutCount_sT, cutCount_sT]; omega,
    by rw [ssize_sT, ssize_sT]; exact Nat.le_max_right _ _,
    ⟨(satCl_sT).mpr ((satCl_sT).mp hclR),
      fun z hz => (noCopy_sT_iff).mpr ((noCopy_sT_iff).mp (hnR z hz))⟩,
    (allDel_sT).mpr ((allDel_sT).mp hALR)⟩

theorem del_right_sMon_sharp {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (h2 : Formula.ob θ χ ∈ Δ)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P1 : SDer true (φ :: T) [θ]) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sMon h1 h2 hsub P1 P2 P3))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤
        max (scrk L) (scrk (SDer.sMon h1 h2 hsub P1 P2 P3 : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤
        cutCount L + cutCount (SDer.sMon h1 h2 hsub P1 P2 P3 : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤
        max (ssize L) (ssize (SDer.sMon h1 h2 hsub P1 P2 P3 : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)).mp hS.1
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)).mp hS.2
  obtain ⟨-, -, hALR⟩ := (allDel_sCut_iff rfl L (SDer.sMon h1 h2 hsub P1 P2 P3)).mp hAL
  have hnc : NoCopy a (SDer.sMon h1 h2 hsub P1 P2 P3) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sMon_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hroot (Or.inl h.symm))
  exact ⟨SDer.sMon h1' h2 hsub' P1 P2 P3,
    by rw [scrk_sMon, scrk_sMon]; exact Nat.le_max_right _ _,
    by rw [cutCount_sMon, cutCount_sMon]; omega,
    by rw [ssize_sMon, ssize_sMon]; exact Nat.le_max_right _ _,
    ⟨(satCl_sMon).mpr ((satCl_sMon).mp hclR),
      fun z hz => (noCopy_sMon_iff).mpr ((noCopy_sMon_iff).mp (hnR z hz))⟩,
    (allDel_sMon).mpr ((allDel_sMon).mp hALR)⟩

theorem del_right_sD1_sharp {Γ Δ T : List Formula} {a φ ψ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P : SDer true (φ :: T) []) (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sD1 (Δ := Δ) h1 hsub P))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.sD1 (Δ := Δ) h1 hsub P : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤
        cutCount L + cutCount (SDer.sD1 (Δ := Δ) h1 hsub P : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤
        max (ssize L) (ssize (SDer.sD1 (Δ := Δ) h1 hsub P : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hS.1
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hS.2
  obtain ⟨-, -, hALR⟩ := (allDel_sCut_iff rfl L (SDer.sD1 (Δ := Δ) h1 hsub P)).mp hAL
  have hnc : NoCopy a (SDer.sD1 (Δ := Δ) h1 hsub P) := (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sD1_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hroot h.symm)
  exact ⟨SDer.sD1 (Δ := Δ) h1' hsub' P,
    by rw [scrk_sD1, scrk_sD1]; exact Nat.le_max_right _ _,
    by rw [cutCount_sD1, cutCount_sD1]; omega,
    by rw [ssize_sD1, ssize_sD1]; exact Nat.le_max_right _ _,
    ⟨(satCl_sD1).mpr ((satCl_sD1).mp hclR),
      fun z hz => (noCopy_sD1_iff).mpr ((noCopy_sD1_iff).mp (hnR z hz))⟩,
    (allDel_sD1).mpr ((allDel_sD1).mp hALR)⟩

theorem del_right_sD2_sharp {Γ Δ T : List Formula} {a φ ψ θ χ : Formula}
    {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ a :: Γ) (h2 : Formula.ob θ χ ∈ a :: Γ)
    (hsub : ∀ z ∈ T, z ∈ boxes (a :: Γ))
    (P1 : SDer true (φ :: θ :: T) []) (P2 : SDer true (ψ :: T) [χ])
    (P3 : SDer true (χ :: T) [ψ])
    (L : SDer true Γ (a :: Δ))
    (hroot : ¬ UsesRoot a (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max
        (scrk L) (scrk (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3 : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤
        cutCount L +
          cutCount (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3 : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤ max
        (ssize L) (ssize (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3 : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  simp only [UsesRoot] at hroot
  obtain ⟨hclob, -, hclR⟩ :=
    (satCl_cut rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)).mp hS.1
  obtain ⟨-, hnR⟩ :=
    (noCopyAll_cut_iff rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)).mp hS.2
  obtain ⟨-, -, hALR⟩ :=
    (allDel_sCut_iff rfl L (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3)).mp hAL
  have hnc : NoCopy a (SDer.sD2 (Δ := Δ) h1 h2 hsub P1 P2 P3) :=
    (hclob a (self_mem_sub a)).2
  have hne : a ∉ T := ((noCopy_sD2_iff (a := a)).mp hnc).1
  have hsub' : ∀ z ∈ T, z ∈ boxes Γ := boxes_subset_drop hsub hne
  have h1' : Formula.ob φ ψ ∈ Γ := mem_of_cons_of_ne h1 (fun h => hroot (Or.inl h.symm))
  have h2' : Formula.ob θ χ ∈ Γ := mem_of_cons_of_ne h2 (fun h => hroot (Or.inr h.symm))
  exact ⟨SDer.sD2 (Δ := Δ) h1' h2' hsub' P1 P2 P3,
    by rw [scrk_sD2, scrk_sD2]; exact Nat.le_max_right _ _,
    by rw [cutCount_sD2, cutCount_sD2]; omega,
    by rw [ssize_sD2, ssize_sD2]; exact Nat.le_max_right _ _,
    ⟨(satCl_sD2).mpr ((satCl_sD2).mp hclR),
      fun z hz => (noCopy_sD2_iff).mpr ((noCopy_sD2_iff).mp (hnR z hz))⟩,
    (allDel_sD2).mpr ((allDel_sD2).mp hALR)⟩

theorem del_right_sCut_sharp {Γ Δ : List Formula} {a b : Formula} {S : List Formula}
    (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hnotU : ¬ Uses a u) (hnotV : ¬ Uses a v)
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hAL : AllDel (SDer.sCut rfl L (SDer.sCut hc u v))) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk (SDer.sCut hc u v : SDer true (a :: Γ) Δ)) ∧
      cutCount t' ≤ cutCount L + cutCount (SDer.sCut hc u v : SDer true (a :: Γ) Δ) ∧
      ssize t' ≤ max (ssize L) (ssize (SDer.sCut hc u v : SDer true (a :: Γ) Δ)) ∧
      SatClS S t' ∧ AllDel t' := by
  obtain ⟨hclob, -, hclR⟩ := (satCl_cut rfl L (SDer.sCut hc u v)).mp hS.1
  obtain ⟨-, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sCut hc u v)).mp hS.2
  obtain ⟨-, -, hALR⟩ := (allDel_sCut_iff rfl L (SDer.sCut hc u v)).mp hAL
  obtain ⟨hALdel, hALU, hALV⟩ := (allDel_sCut_iff hc u v).mp hALR
  have hncR : NoCopy a (SDer.sCut hc u v) := (hclob a (self_mem_sub a)).2
  obtain ⟨hncU, hncV⟩ := (noCopy_sCut_iff hc u v).mp hncR
  obtain ⟨hcob, hclU, hclV⟩ := (satCl_cut hc u v).mp hclR
  obtain ⟨hnU, hnV⟩ := (noCopyAll_cut_iff hc u v).mp hnR
  have hsw : ∀ z, z ∈ b :: a :: Γ ↔ z ∈ a :: (b :: Γ) := fun z => mem_cons_swap b a Γ z
  obtain ⟨u', hedU, hu'c⟩ := erase_left_rich_at u hnotU hncU hclU
  obtain ⟨v', hedV, hv'c⟩ :=
    erase_left_rich_at (SDer.congr v hsw (fun _ => Iff.rfl))
      (fun h => hnotV ((uses_congr_iff v hsw (fun _ => Iff.rfl)).mp h))
      (NoCopy_congr v hncV hsw (fun _ => Iff.rfl))
      ((satCl_congr_iff v hsw (fun _ => Iff.rfl)).mpr hclV)
  have hnU' : NoCopyAll S u' := fun z hz => hedU.noCopy z (hnU z hz)
  have hnV' : NoCopyAll S v' := fun z hz =>
    hedV.noCopy z ((noCopyAll_congr_iff v hsw (fun _ => Iff.rfl)).mpr hnV z hz)
  refine ⟨SDer.sCut hc u' v', ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_sCut, scrk_sCut, hedU.scrk_eq, hedV.scrk_eq,
      scrk_congr v hsw (fun _ => Iff.rfl)]
    exact Nat.le_max_right _ _
  · rw [cutCount_sCut, cutCount_sCut, hedU.cutCount_eq, hedV.cutCount_eq,
      cutCount_congr v hsw (fun _ => Iff.rfl)]
    omega
  · rw [ssize_sCut, ssize_sCut, hedU.ssize_eq, hedV.ssize_eq,
      ssize_congr v hsw (fun _ => Iff.rfl)]
    exact Nat.le_max_right _ _
  · refine ⟨(satCl_cut hc u' v').mpr ⟨fun c hc' => ⟨?_, ?_⟩, hu'c, hv'c⟩,
      (noCopyAll_cut_iff hc u' v').mpr ⟨hnU', hnV'⟩⟩
    · exact hedU.noCopy c (hcob c hc').1
    · exact hedV.noCopy c (NoCopy_congr v (hcob c hc').2 hsw (fun _ => Iff.rfl))
  · refine (allDel_sCut_iff hc u' v').mpr
      ⟨?_, hedU.allDel hALU,
       hedV.allDel ((allDel_congr_iff v hsw (fun _ => Iff.rfl)).mpr hALV)⟩
    rcases hALdel with ⟨hr, hL⟩ | ⟨hr, hR⟩
    · exact Or.inl ⟨fun h => hr ((hedU.usesRoot b).mp h), (hedU.rectLeft b).mpr hL⟩
    · exact Or.inr
        ⟨fun h => hr ((usesRoot_congr_iff v hsw (fun _ => Iff.rfl)).mp
            ((hedV.usesRoot b).mp h)),
          (hedV.rectRight b).mpr ((rectRight_congr_iff v hsw (fun _ => Iff.rfl)).mpr hR)⟩

/-- **The right dispatcher**, dual to `delCut_left_sharp`. -/
theorem delCut_right_sharp {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectRight a R) (hroot : ¬ UsesRoot a R)
    (hS : SatClS S (SDer.sCut rfl L R)) (hAL : AllDel (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ,
      scrk t' ≤ max (scrk L) (scrk R) ∧
      cutCount t' ≤ cutCount L + cutCount R ∧
      ssize t' ≤ max (ssize L) (ssize R) ∧
      SatClS S t' ∧ AllDel t' := by
  cases R with
  | ax hp hq => exact del_right_ax_sharp hp hq L hS hAL
  | botL hb => exact del_right_botL_sharp hb L hroot hS hAL
  | sImpL hm hsub Q1 Q2 => exact del_right_sImpL_sharp hm hsub Q1 Q2 L hroot hS hAL
  | sImpR hm hsub Q =>
      have hd : ¬ Uses a Q := by simpa only [RectRight] using hdel
      exact del_right_sImpR_sharp hm hsub Q L hd hS hAL
  | sFour hm hsub A => exact del_right_sFour_sharp hm hsub A L hS hAL
  | sT hm hsub B => exact del_right_sT_sharp hm hsub B L hroot hS hAL
  | sMon h1 h2 hsub P1 P2 P3 => exact del_right_sMon_sharp h1 h2 hsub P1 P2 P3 L hroot hS hAL
  | sD1 h1 hsub P => exact del_right_sD1_sharp h1 hsub P L hroot hS hAL
  | sD2 h1 h2 hsub P1 P2 P3 => exact del_right_sD2_sharp h1 h2 hsub P1 P2 P3 L hroot hS hAL
  | sCut hc u v =>
      have hd : ¬ Uses a u ∧ ¬ Uses a v := by simpa only [RectRight] using hdel
      exact del_right_sCut_sharp hc u v L hd.1 hd.2 hS hAL


/-! ## 4. The innermost-first elimination on the deletion class

The step below eliminates the cut of a cut node *either* by reducing its two
premises (when the cut formula's rank is already at most `k`) *or* by deleting the
cut outright through the sharp row lemma (when its rank exceeds `k`, so the row's
strict accounting is what makes the recursion terminate: the reduct's size is at
most the two premises', strictly below the cut node's).

The induction is strong induction on `ssize`, the only measure that decreases on
every recursive call: along a unary or binary rule the premises are strictly
smaller, and along a deletion the reduct is built from one premise only.  The
`AllDel` hypothesis is consumed exactly where a cut must be deleted, and the row
lemma returns it for the reduct, which is what lets the recursion continue after
an erasure.  The target `k` is arbitrary, so the same induction yields *every*
rank bound at once — the statement `allDel_reduce`.  `SatClSStep`'s conclusion is
its instance at the given `k`, and the rank hypothesis `scrk t ≤ k + 1` of
`SatClSStep` is not even needed once the class hypothesis is granted. -/

theorem allDel_reduce_aux (n : Nat) :
    ∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
      ssize t ≤ n → AllDel t → SatClS S t →
        ∀ k : Nat, ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S Γ Δ t hn hAL hS k
    cases t with
    | ax hp hq => exact ⟨SDer.ax hp hq, by rw [scrk_ax]; omega, hS⟩
    | botL hb => exact ⟨SDer.botL hb, by rw [scrk_botL]; omega, hS⟩
    | sImpL hm hsub s1 s2 =>
      simp only [ssize_sImpL] at hn
      obtain ⟨htail, hS1, hS2⟩ := (satClS_sImpL_iff).mp hS
      obtain ⟨hAL1, hAL2⟩ := (allDel_sImpL_iff).mp hAL
      obtain ⟨s1', h1k, hS1'⟩ := ih (ssize s1) (by omega) S s1 (Nat.le_refl _) hAL1 hS1 k
      obtain ⟨s2', h2k, hS2'⟩ := ih (ssize s2) (by omega) S s2 (Nat.le_refl _) hAL2 hS2 k
      exact ⟨SDer.sImpL hm hsub s1' s2', by rw [scrk_sImpL]; omega,
        (satClS_sImpL_iff).mpr ⟨htail, hS1', hS2'⟩⟩
    | sImpR hm hsub s =>
      simp only [ssize_sImpR] at hn
      obtain ⟨htail, hS1⟩ := (satClS_sImpR_iff).mp hS
      have hAL1 : AllDel s := (allDel_sImpR).mp hAL
      obtain ⟨s', hk', hS1'⟩ := ih (ssize s) (by omega) S s (Nat.le_refl _) hAL1 hS1 k
      exact ⟨SDer.sImpR hm hsub s', by rw [scrk_sImpR]; omega,
        (satClS_sImpR_iff).mpr ⟨htail, hS1'⟩⟩
    | sFour hm hsub s =>
      simp only [ssize_sFour] at hn
      obtain ⟨htail, hS1⟩ := (satClS_sFour_iff).mp hS
      have hAL1 : AllDel s := (allDel_sFour).mp hAL
      obtain ⟨s', hk', hS1'⟩ := ih (ssize s) (by omega) S s (Nat.le_refl _) hAL1 hS1 k
      exact ⟨SDer.sFour hm hsub s', by rw [scrk_sFour]; omega,
        (satClS_sFour_iff).mpr ⟨htail, hS1'⟩⟩
    | sT hm hsub s =>
      simp only [ssize_sT] at hn
      obtain ⟨htail, hS1⟩ := (satClS_sT_iff).mp hS
      have hAL1 : AllDel s := (allDel_sT).mp hAL
      obtain ⟨s', hk', hS1'⟩ := ih (ssize s) (by omega) S s (Nat.le_refl _) hAL1 hS1 k
      exact ⟨SDer.sT hm hsub s', by rw [scrk_sT]; omega,
        (satClS_sT_iff).mpr ⟨htail, hS1'⟩⟩
    | sMon h1 h2 hsub s1 s2 s3 =>
      simp only [ssize_sMon] at hn
      obtain ⟨htail, hS1, hS2, hS3⟩ := (satClS_sMon_iff).mp hS
      obtain ⟨hAL1, hAL2, hAL3⟩ := (allDel_sMon).mp hAL
      obtain ⟨s1', h1k, hS1'⟩ := ih (ssize s1) (by omega) S s1 (Nat.le_refl _) hAL1 hS1 k
      obtain ⟨s2', h2k, hS2'⟩ := ih (ssize s2) (by omega) S s2 (Nat.le_refl _) hAL2 hS2 k
      obtain ⟨s3', h3k, hS3'⟩ := ih (ssize s3) (by omega) S s3 (Nat.le_refl _) hAL3 hS3 k
      exact ⟨SDer.sMon h1 h2 hsub s1' s2' s3', by rw [scrk_sMon]; omega,
        (satClS_sMon_iff).mpr ⟨htail, hS1', hS2', hS3'⟩⟩
    | sD1 h1 hsub s =>
      simp only [ssize_sD1] at hn
      obtain ⟨htail, hS1⟩ := (satClS_sD1_iff).mp hS
      have hAL1 : AllDel s := (allDel_sD1).mp hAL
      obtain ⟨s', hk', hS1'⟩ := ih (ssize s) (by omega) S s (Nat.le_refl _) hAL1 hS1 k
      exact ⟨SDer.sD1 h1 hsub s', by rw [scrk_sD1]; omega,
        (satClS_sD1_iff).mpr ⟨htail, hS1'⟩⟩
    | sD2 h1 h2 hsub s1 s2 s3 =>
      simp only [ssize_sD2] at hn
      obtain ⟨htail, hS1, hS2, hS3⟩ := (satClS_sD2_iff).mp hS
      obtain ⟨hAL1, hAL2, hAL3⟩ := (allDel_sD2).mp hAL
      obtain ⟨s1', h1k, hS1'⟩ := ih (ssize s1) (by omega) S s1 (Nat.le_refl _) hAL1 hS1 k
      obtain ⟨s2', h2k, hS2'⟩ := ih (ssize s2) (by omega) S s2 (Nat.le_refl _) hAL2 hS2 k
      obtain ⟨s3', h3k, hS3'⟩ := ih (ssize s3) (by omega) S s3 (Nat.le_refl _) hAL3 hS3 k
      exact ⟨SDer.sD2 h1 h2 hsub s1' s2' s3', by rw [scrk_sD2]; omega,
        (satClS_sD2_iff).mpr ⟨htail, hS1', hS2', hS3'⟩⟩
    | sCut hc u v =>
      rename_i a
      simp only [ssize_sCut] at hn
      obtain ⟨hdel, hALU, hALV⟩ := (allDel_sCut_iff hc u v).mp hAL
      by_cases hr : rank a ≤ k
      · obtain ⟨hSu, hSv⟩ := (satClS_sCut_iff hc u v).mp hS
        obtain ⟨u', huk, hSu'⟩ := ih (ssize u) (by omega) (S ++ sub a) u (Nat.le_refl _) hALU hSu k
        obtain ⟨v', hvk, hSv'⟩ := ih (ssize v) (by omega) (S ++ sub a) v (Nat.le_refl _) hALV hSv k
        exact ⟨SDer.sCut hc u' v', by rw [scrk_sCut]; omega,
          (satClS_sCut_iff hc u' v').mpr ⟨hSu', hSv'⟩⟩
      · have hlt : rank a > k := by omega
        rcases hdel with ⟨hroot, hrect⟩ | ⟨hroot, hrect⟩
        · obtain ⟨t₁, hrank₁, hcc₁, hsz₁, hS₁, hAL₁⟩ :=
            delCut_left_sharp u v hrect hroot hS hAL
          have hlt₁ : ssize t₁ < n := by
            have hs : ssize t₁ < ssize (SDer.sCut hc u v) := by
              have hmax : max (ssize u) (ssize v) ≤ ssize u + ssize v := by omega
              rw [ssize_sCut]
              omega
            omega
          obtain ⟨t', hk', hS'⟩ := ih (ssize t₁) hlt₁ S t₁ (Nat.le_refl _) hAL₁ hS₁ k
          exact ⟨t', hk', hS'⟩
        · obtain ⟨t₁, hrank₁, hcc₁, hsz₁, hS₁, hAL₁⟩ :=
            delCut_right_sharp u v hrect hroot hS hAL
          have hlt₁ : ssize t₁ < n := by
            have hs : ssize t₁ < ssize (SDer.sCut hc u v) := by
              have hmax : max (ssize u) (ssize v) ≤ ssize u + ssize v := by omega
              rw [ssize_sCut]
              omega
            omega
          obtain ⟨t', hk', hS'⟩ := ih (ssize t₁) hlt₁ S t₁ (Nat.le_refl _) hAL₁ hS₁ k
          exact ⟨t', hk', hS'⟩

/-- **The elimination on the deletion class.**  Every derivation in whose cut
nodes the case matrix applies has, at *every* target rank `k`, a same-conclusion
reduct of cut rank at most `k` carrying the whole component `SatClS S`.  No
commutation of a cut past a rule is used: each cut is deleted at its own
conclusion, so no conclusion is merged and no explicit tail is conjured. -/
theorem allDel_reduce {S : List Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (hAL : AllDel t) (hS : SatClS S t) :
    ∀ k : Nat, ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' :=
  allDel_reduce_aux (ssize t) S t (Nat.le_refl _) hAL hS

/-- **`SatClSStep`'s conclusion on the class.**  For a derivation in the deletion
class carrying `SatClS S` and of cut rank at most `k + 1`, there is a
same-conclusion reduct of cut rank at most `k` still carrying `SatClS S`.  This is
exactly the `SatClSStep k` obligation at every member of the class. -/
theorem allDel_step {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    (t : SDer true Γ Δ) (hAL : AllDel t) (hS : SatClS S t) (hcrk : scrk t ≤ k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' :=
  allDel_reduce t hAL hS k

/-- **Syntactic cut elimination on the deletion class.**  Every `SatCl`
derivation in the class has a cut-free `GbMDL` derivation, with no semantic
ingredient: `allDel_reduce` at rank zero and the rank-zero base. -/
theorem gderiv_of_allDel {Γ Δ : List Formula} (t : SDer true Γ Δ) (hAL : AllDel t)
    (hcl : SatCl t) : GDeriv Γ Δ := by
  have hS : SatClS ([] : List Formula) t := satClS_of_satCl hcl
  obtain ⟨t', h0, hS'⟩ := allDel_reduce t hAL hS 0
  exact sder_crk_zero t' (Nat.le_zero.mp h0)

/-- The component-carrying form on the class: the rank-zero reduct still carries
`SatClS S`, not merely `SatCl`. -/
theorem allDel_cutfree_of_scrk {S : List Formula} {Γ Δ : List Formula}
    (t : SDer true Γ Δ) (hAL : AllDel t) (hS : SatClS S t) :
    ∃ t' : SDer true Γ Δ, scrk t' = 0 ∧ SatClS S t' := by
  obtain ⟨t', h0, hS'⟩ := allDel_reduce t hAL hS 0
  exact ⟨t', Nat.le_zero.mp h0, hS'⟩


/-! ## 5. The strict measure, the boundary of the class, and the passive fragment -/

/-- **The eliminated cut is the only node lost.**  The sharp row bound says the
reduct's cut count is at most the two premises' sum; the deleted cut contributed
one more node.  Hence `cutCount` strictly decreases along a deletion — the
uniform, strictly decreasing measure the weak `scrk` bound of `GbMDLDeepUse`
could not supply. -/
theorem delCut_cutCount_lt {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectLeft a L) (hroot : ¬ UsesRoot a L)
    (hS : SatClS S (SDer.sCut rfl L R)) (hAL : AllDel (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ,
      cutCount t' < cutCount (SDer.sCut rfl L R) ∧ SatClS S t' ∧ AllDel t' := by
  obtain ⟨t', -, hcc, -, hS', hAL'⟩ := delCut_left_sharp L R hdel hroot hS hAL
  refine ⟨t', ?_, hS', hAL'⟩
  rw [cutCount_sCut]
  omega

/-- The dual strict cut-count decrease at a deletable right premise. -/
theorem delCut_cutCount_lt_right {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectRight a R) (hroot : ¬ UsesRoot a R)
    (hS : SatClS S (SDer.sCut rfl L R)) (hAL : AllDel (SDer.sCut rfl L R)) :
    ∃ t' : SDer true Γ Δ,
      cutCount t' < cutCount (SDer.sCut rfl L R) ∧ SatClS S t' ∧ AllDel t' := by
  obtain ⟨t', -, hcc, -, hS', hAL'⟩ := delCut_right_sharp L R hdel hroot hS hAL
  refine ⟨t', ?_, hS', hAL'⟩
  rw [cutCount_sCut]
  omega

/-- **Deleting a strictly maximal cut strictly lowers the cut rank.**  If the cut
formula's rank is `k + 1` while both premises have rank at most `k`, the deleted
cut is the unique witness of the node's rank and the reduct's rank is at most
`k`: the innermost-first step decreases *both* measures strictly. -/
theorem delCut_scrk_lt {k : Nat} {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) {S : List Formula}
    (hdel : RectLeft a L) (hroot : ¬ UsesRoot a L)
    (hS : SatClS S (SDer.sCut rfl L R)) (hAL : AllDel (SDer.sCut rfl L R))
    (hrk : rank a = k + 1) (hL : scrk L ≤ k) (hR : scrk R ≤ k) :
    ∃ t' : SDer true Γ Δ,
      scrk t' < scrk (SDer.sCut rfl L R) ∧ SatClS S t' ∧ AllDel t' := by
  obtain ⟨t', hrank, -, -, hS', hAL'⟩ := delCut_left_sharp L R hdel hroot hS hAL
  refine ⟨t', ?_, hS', hAL'⟩
  rw [scrk_sCut]
  have hmax : max (max (scrk L) (scrk R)) (rank a) = k + 1 := by
    rw [hrk]
    omega
  rw [hmax]
  omega

/-- **Every passive cut is deletable.**  Passivity of a premise is exactly the
condition the copying rows of the case matrix demand, and it rules out a root use
(`GbMDLDeepUse.not_usesRoot_of_notUses`): a cut with a passive left premise is in
the deletion class. -/
theorem delCut_of_notUses {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) (h : ¬ Uses a L) :
    DelCut L R :=
  Or.inl ⟨not_usesRoot_of_notUses h, rectLeft_of_notUses L h⟩

/-- The dual: passivity of the right premise puts the cut in the deletion class. -/
theorem delCut_of_notUses_right {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) (h : ¬ Uses a R) :
    DelCut L R :=
  Or.inr ⟨not_usesRoot_of_notUses h, rectRight_of_notUses R h⟩

/-- **The exact boundary of the class at one cut node.**  A cut is *not*
deletable exactly when, at both premises, the cut formula is root-essential or the
premise fails its case matrix.  In the reading of `GbMDLDeepUse`: the residual is
the cut that is essential in both premises (`→L` / `T` / `Cut` with a live use in
the copied position, and the principal rows), which is exactly where the standard
commutation merges conclusions and loses the component
(`GbMDLDeepUse.deep_left_sImpL_commutation_obstructed`,
`GbMDLDeepUse.deep_left_sT_commutation_obstructed`,
`GbMDLDeepUse.deep_right_sImpR_commutation_obstructed`). -/
theorem not_delCut_iff {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    (¬ DelCut L R) ↔
      (UsesRoot a L ∨ ¬ RectLeft a L) ∧ (UsesRoot a R ∨ ¬ RectRight a R) := by
  unfold DelCut
  constructor
  · intro h
    constructor
    · by_cases h1 : UsesRoot a L
      · exact Or.inl h1
      · exact Or.inr (fun hr => h (Or.inl ⟨h1, hr⟩))
    · by_cases h1 : UsesRoot a R
      · exact Or.inl h1
      · exact Or.inr (fun hr => h (Or.inr ⟨h1, hr⟩))
  · intro h hd
    rcases hd with ⟨hr1, hL⟩ | ⟨hr2, hR⟩
    · rcases h.1 with h1 | h1
      · exact hr1 h1
      · exact h1 hL
    · rcases h.2 with h2 | h2
      · exact hr2 h2
      · exact h2 hR

/-- **`AllDel` meets the deep-cut search.**  In a derivation of positive cut rank
whose cut nodes are all deletable, the deep-use descent's search predicate
`GbMDLDeepUse.HasDeepCut` holds: the first rule whose cut is deletable is found.
Consequently `GbMDLDeepUse.eraseDeep_aux` applies to every derivation in the
class, and the elimination of §4 runs by deletion only. -/
theorem hasDeepCut_of_allDel :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), AllDel t → 0 < scrk t → HasDeepCut t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro _ h; rw [scrk_ax] at h; omega
  | botL hb => intro _ h; rw [scrk_botL] at h; omega
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro hAL hpos
      rw [scrk_sImpL] at hpos
      obtain ⟨hAL1, hAL2⟩ := (allDel_sImpL_iff).mp hAL
      by_cases h1 : 0 < scrk s1
      · exact Or.inl (ih1 hAL1 h1)
      · have h2 : 0 < scrk s2 := by omega
        exact Or.inr (ih2 hAL2 h2)
  | sImpR hm hsub s ih =>
      intro hAL hpos
      rw [scrk_sImpR] at hpos
      exact ih ((allDel_sImpR).mp hAL) hpos
  | sFour hm hsub s ih =>
      intro hAL hpos
      rw [scrk_sFour] at hpos
      exact ih ((allDel_sFour).mp hAL) hpos
  | sT hm hsub s ih =>
      intro hAL hpos
      rw [scrk_sT] at hpos
      exact ih ((allDel_sT).mp hAL) hpos
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hAL hpos
      rw [scrk_sMon] at hpos
      obtain ⟨hAL1, hAL2, hAL3⟩ := (allDel_sMon).mp hAL
      by_cases h1' : 0 < scrk s1
      · exact Or.inl (ih1 hAL1 h1')
      · by_cases h2' : 0 < scrk s2
        · exact Or.inr (Or.inl (ih2 hAL2 h2'))
        · have h3 : 0 < scrk s3 := by omega
          exact Or.inr (Or.inr (ih3 hAL3 h3))
  | sD1 h1 hsub s ih =>
      intro hAL hpos
      rw [scrk_sD1] at hpos
      exact ih ((allDel_sD1).mp hAL) hpos
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hAL hpos
      rw [scrk_sD2] at hpos
      obtain ⟨hAL1, hAL2, hAL3⟩ := (allDel_sD2).mp hAL
      by_cases h1' : 0 < scrk s1
      · exact Or.inl (ih1 hAL1 h1')
      · by_cases h2' : 0 < scrk s2
        · exact Or.inr (Or.inl (ih2 hAL2 h2'))
        · have h3 : 0 < scrk s3 := by omega
          exact Or.inr (Or.inr (ih3 hAL3 h3))
  | sCut hc u v ihu ihv =>
      intro hAL hpos
      obtain ⟨hdel, -, -⟩ := (allDel_sCut_iff hc u v).mp hAL
      unfold DelCut at hdel
      rcases hdel with hd | hd
      · exact Or.inl hd
      · exact Or.inr (Or.inl hd)

/-! ### The passive fragment: its own class and its own endgame -/

/-- The passive-cut class: every cut node has a premise that is passive in the cut
formula.  This is `GbMDLDeepUse`/`GbMDLNonRoot`'s erasure class in universal form
(the search predicate `GbMDLNonRoot.HasPassiveCut` records the same condition
existentially). -/
def AllPassive : {Γ Δ : List Formula} → SDer true Γ Δ → Prop
  | _, _, .ax _ _ => True
  | _, _, .botL _ => True
  | _, _, .sImpL _ _ s1 s2 => AllPassive s1 ∧ AllPassive s2
  | _, _, .sImpR _ _ s => AllPassive s
  | _, _, .sFour _ _ s => AllPassive s
  | _, _, .sT _ _ s => AllPassive s
  | _, _, .sMon _ _ _ s1 s2 s3 => AllPassive s1 ∧ AllPassive s2 ∧ AllPassive s3
  | _, _, .sD1 _ _ s => AllPassive s
  | _, _, .sD2 _ _ _ s1 s2 s3 => AllPassive s1 ∧ AllPassive s2 ∧ AllPassive s3
  | _, _, @SDer.sCut _ _ _ a _ u v => (¬ Uses a u ∨ ¬ Uses a v) ∧ AllPassive u ∧ AllPassive v

/-- **Passivity implies deletability**: the passive class is contained in the
deletion class.  Hence the endgame of §4 covers the passive descent of
`GbMDLNonRoot`, now with the strictly decreasing measure rather than the weak
`scrk` bound. -/
theorem allPassive_allDel :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), AllPassive t → AllDel t := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro _; exact trivial
  | botL hb => intro _; exact trivial
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2⟩
  | sImpR hm hsub s ih => intro h; exact ih h
  | sFour hm hsub s ih => intro h; exact ih h
  | sT hm hsub s ih => intro h; exact ih h
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | sD1 h1 hsub s ih => intro h; exact ih h
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro h; exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | sCut hc u v ihu ihv =>
      intro h
      refine ⟨?_, ihu h.2.1, ihv h.2.2⟩
      rcases h.1 with h | h
      · exact delCut_of_notUses u v h
      · exact delCut_of_notUses_right u v h

/-- **Syntactic cut elimination on the passive class.**  Every `SatCl` derivation
in which each cut has a passive premise is cut-free derivable, syntactically. -/
theorem gderiv_of_allPassive {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (hP : AllPassive t) (hcl : SatCl t) : GDeriv Γ Δ :=
  gderiv_of_allDel t (allPassive_allDel t hP) hcl

/-- The carried component on the passive class, at every target rank. -/
theorem allPassive_reduce {S : List Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (hP : AllPassive t) (hS : SatClS S t) :
    ∀ k : Nat, ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' :=
  allDel_reduce t (allPassive_allDel t hP) hS

/-! ### Composition with the audit: the class is total only if the step is -/

/-- **The discharge of the whole step from totality of the class.**  If every
derivation lay in the deletion class, §4 would be `SatClSStep` for all ranks.  This
is the precise sense in which the residual is the *class* and not the statement:
`SatClSStep` holds on the class unconditionally, and the open case is exactly the
cut that is essential at both premises (`not_delCut_iff`). -/
theorem satClSStep_of_allDel_total (H : ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), AllDel t) :
    ∀ k, SatClSStep k := by
  intro k S Γ Δ t hS hcrk
  obtain ⟨t', ht', hS'⟩ := allDel_step t (H t) hS hcrk
  exact ⟨t', ht', hS'⟩


/-! ### The `c = b` witness lies in the class

`GbMDLNestedCut`'s nested witness is the configuration with which the module
refutes the merge-based route: the outer cut on `a = atom 1 → atom 2` meets a
nested cut on `b = atom 0` in its left premise, and the sibling `nestedR` — a `T`
node on `□atom 0` — copies `b` into its tail so that the canonical merge reduct
loses the component.  The deletion route does not commute that cut: `nestedR`'s
root is a `T` on `□atom 0`, so it is passive in `a`, and the `T`-row of §3
deletes the outer cut at its own conclusion; the inner cut is deleted through its
own `→R`-passive premise.  Consequently the whole witness lies in `AllDel` and the
syntactic endgame *eliminates* it — the residual isolated in `GbMDLNestedCut` is a
residual of the commuting proof of `SatClSStep`, not of the cut itself. -/

theorem allDel_nestedU : AllDel nestedU := trivial

theorem allDel_nestedV : AllDel nestedV := trivial

/-- The inner cut of the nested witness is deletable: `nestedV` ends in `→R` on
`a`, so it is passive in the inner formula `atom 0` at its root, and its `→R`
premise (`ax` on `atom 2`) does not use `atom 0`. -/
theorem delCut_nestedInner : DelCut nestedU nestedV := by
  refine Or.inr ⟨?_, ?_⟩
  · simp only [UsesRoot]
    intro h
    cases h
  · simp only [RectRight]
    intro h
    simp only [Uses] at h
    cases h

/-- The outer cut of the nested witness is deletable: the sibling `nestedR` is a
`T` node on `□atom 0`, passive in `a = atom 1 → atom 2` at its root, so the `T`-row
applies and no conclusion is merged. -/
theorem delCut_nestedOuter :
    DelCut (SDer.sCut rfl nestedU nestedV) nestedR := by
  refine Or.inr ⟨?_, ?_⟩
  · simp only [UsesRoot]
    intro h
    cases h
  · exact trivial

theorem allDel_inner_nested : AllDel (SDer.sCut rfl nestedU nestedV) :=
  (allDel_sCut_iff rfl nestedU nestedV).mpr
    ⟨delCut_nestedInner, allDel_nestedU, allDel_nestedV⟩

/-- **The `c = b` witness is in the deletion class.** -/
theorem allDel_nested_parent :
    AllDel (SDer.sCut rfl (SDer.sCut rfl nestedU nestedV) nestedR) :=
  (allDel_sCut_iff rfl (SDer.sCut rfl nestedU nestedV) nestedR).mpr
    ⟨delCut_nestedOuter, allDel_inner_nested, trivial⟩

/-- **The endgame eliminates the `c = b` witness syntactically.**  The conclusion
of `GbMDLNestedCut`'s nested witness has a cut-free `GbMDL` derivation obtained by
deletion only. -/
theorem gderiv_nested_parent :
    GDeriv [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)]
      [Formula.atom 0] :=
  gderiv_of_allDel _ allDel_nested_parent nested_parent_satCl

/-- The carried form at the same witness, at every target rank. -/
theorem nested_parent_reduce (k : Nat) :
    ∃ t' : SDer true
      [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)]
      [Formula.atom 0],
      scrk t' ≤ k ∧ SatClS [] t' :=
  allDel_reduce _ allDel_nested_parent (satClS_of_satCl nested_parent_satCl) k

end Scripture.Vedic.GbMDLInnermost
