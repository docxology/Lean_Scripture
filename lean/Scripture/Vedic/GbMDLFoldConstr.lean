import Scripture.Vedic.GbMDLBranchObl
import Scripture.Vedic.GbMDLBranchGeneral
import Scripture.Vedic.GbMDLEndgame

/-!
# Layer 3 — GbMDL: the fold premises — the reduct deficit, the fresh
construction, and the unconstructibility of the canonical routes

`GbMDLBranchObl` reduced the essential `→L`-root branch obligations to the pair
of outer-subformula-closed **fold premises** (`branchPair_iff_foldPremises`),
proved them `Q`-free wherever a component is passive or the consequent lies in
the shared context, and left as the residual the position where the fold
premises are themselves unconstructed: no `Q`-closure, no passive component, no
`y ∈ Γ`, no context-fresh leaf.  This module attacks the fold premises directly.
They are *weaker* than the branches — `CutFold` demands `NoCopy` over `sub c`
and the component `S` only, while the branch adds the row's `sub a` group — so
the branch obstruction is not automatically a fold obstruction.

## What is proved

### §1. The fold alphabet and its deficit

* `foldForbidden S c = sub c ++ S` — the alphabet of a fold premise.
* `foldDeficit S Γ Δ c` — its intersection with the reduct's subformula universe
  `univ Γ Δ`, the only part §2 leaves to be paid.

### §2. The off-universe part of the tail discipline is free

* `noCopy_of_cutfree_off_univ` — if `t` derives `Γ ⊢ Δ` without cut nodes and
  `b ∉ univ Γ Δ`, no explicit tail of `t` contains `b`
  (`GbMDLEndgame.noCopyAll_of_cutfree_over_univ_true` at the closed universe).
* `noCopyAll_of_cutfree_off_univ` — the bundled form.

### §3. The fresh route: the fold at every rank

* `cutFold_of_alphabet_off_univ` — **if the fold alphabet avoids the reduct
  universe `univ Γ Δ` and `Γ ⊢ Δ` is valid, the fold holds at every rank**: a
  cut-free reduct of `Γ ⊢ Δ` weakens to `Γ ⊢ c :: Δ` and to `c :: Γ ⊢ Δ`, its
  cut rank is `0`, and §2 supplies every `NoCopy` obligation.  No rank step, no
  `Q`-closure, no passivity hypothesis, no `y ∈ Γ` and no `→L` data is
  consumed.  This is the complement of the deficit.
* `cutFold_of_row_alphabet_off_univ` — the row form: the row's own cut node
  supplies the validity of `Γ ⊢ Δ`.
* `cutFold_of_cutFree` (§5) — the decidable-per-budget cut-free criterion at
  the *fold* sequents (not the branch sequents).

### §4. The exact deficit

* `foldTail_deficit_iff` — for a cut-free reduct `w` of `Γ ⊢ Δ` and its two
  weakenings, the fold alphabet's `NoCopy` conditions are **equivalent** to
  their restriction to `foldDeficit S Γ Δ c`.  So the residual content of a
  fold premise built from the reduct is exactly the deficit's tail discipline.
* `cutFold_of_deficit_tail` — the deficit-form suffices for the fold at every
  rank.

### §5. The exact closed form

* `closedWitness_iff_branchClosed` — a bundled disciplined witness is exactly a
  `GbMDLBranchGeneral.BranchClosed` recursion.
* `cutFold_iff_branchClosed_pair` — **the fold premises are exactly the two
  closed forms over `sub c ++ S`** at `Γ ⊢ c :: Δ` and `c :: Γ ⊢ Δ`, at every
  rank: no quantifier over derivations remains (the fold-level counterpart of
  `leftBranch_iff_branchClosed`).

### §6. The unconstructibility of the canonical shapes

* `no_construct_of_mono_left_from_B`, `..._congr_left_from_B`,
  `..._mono_left_from_R1`, `..._congr_left_from_R1`,
  `..._mono_left_from_L`, `..._mono_right_from_L`,
  `..._mono_left_from_A`, `..._mono_right_from_A2`,
  `..._mono_right_from_B2`, `..._mono_right_from_R2`, and the merge forms
  `no_construct_of_merge`, `no_construct_of_congr_merge` — every `mono` or
  `congr` transport of the row's premises, and every merge of `A`/`A2` with
  `Q`, to either fold premise **forces a named membership** (`y ∈ Γ`, `a ∈ Γ`,
  `a ∈ Δ`, `x ∈ c :: Δ`, `x ∈ Δ`, `y ∈ c :: Γ`) or a succedent-shrinking
  inclusion (`Δ₁ ⊆ c :: Δ`) that the residual denies.  The fold premise is smaller than
  `B : y :: Γ₁ ⊢ c :: Δ` and `mono` only enlarges contexts; the succedent
  inclusions of `A`,`A2`,`L` force `x`/`a` into `c :: Δ`, `Δ`.
* `no_construct_of_erasure` — the erasure route's passivity hypothesis is not
  removable: `ax atom 0 : atom 0 :: [] ⊢ atom 1 :: [atom 0]` essentially uses
  `y = atom 0`, and its `y`-erasure target `[] ⊢ atom 1 :: [atom 0]` is
  **invalid**, so no derivation of it exists at any rank.
* `no_construct_of_reduct_deficit`, `validity_not_sufficient_foldPremise` — the
  fold-premise form of `validity_not_sufficient`: the distinguished fold premise
  `[atom 0 → atom 1, atom 0] ⊢ [atom 1]` is valid and has a rank-zero core, yet
  no rank-zero witness avoids `sub (atom 1) ++ [atom 0]`
  (`noCopy_atom0_of_atom1_mem`).  Validity and derivability do not determine the
  fold premise; the deficit does.

### §7. The row interface and the `k + 1` near-miss

* `rowCut`, `rowCut_satClS` — the row's own cut node, saturated and
  `S`-avoiding.
* `foldPremises_at_succ` — weakening the row's cut node gives **both** fold
  premises at cut rank exactly `k + 1` (`rank a = k + 1`), saturated, with the
  component; the only datum missing for the fold at `k + 1` through this route
  is the tail discipline of the outer premise `L` over `sub c`
  (`GbMDLCutRoot.cutFold_succ_of_left_closure`).
* `rl_outer_noCopy_fails`, `rl_foldPremises_succ_blocked` — that datum fails at
  the inhabited residual instance `rl` (its `→R` tail is the whole right context
  and contains `atom 5 ∈ sub rlC`), so the `k + 1` rank step is genuinely
  blocked at an inhabited row while the fold there holds (`rl_cutFold`).

### §8. The fresh row is inhabited

`fr` — `Γ = []`, `Δ = [atom 2 → atom 2]`, `a = (atom 0 → atom 0) → (atom 0 →
atom 0)`, `c = atom 1 → atom 1`, `x = y = atom 0 → atom 0`, `k = 1`.  All inner
tails are empty, the row's data hold (`fr_row`), the alphabet avoids the reduct
universe (`fr_fresh`), the deficit is empty (`fr_deficit_empty`), and the fold is
a theorem at the row's rank (`fr_cutFold`), with both fold premises exhibited
(`frU1`, `fr_foldPremise_left`).  The witness also satisfies the earlier
`y`-passivity route (`fr_passive_B1`, `fr_passive_B2`,
`fr_cutFold_via_passive_y`) and `Uses x A ∪ A2` (`fr_uses_A1`, `fr_uses_A2`), so
it is a non-vacuity check of the fresh hypothesis, not a separation of the
routes.

### §9. The contrast: the deficit is real at `rl`

* `rl_deficit_nonempty` — `atom 5` lies in both the fold alphabet and the reduct
  universe at `rl`, so `rl`'s deficit is nonempty.
* `rl_freshness_fails` — the fresh hypothesis fails at `rl` (whose fold holds).
  Together with §8 this shows the fresh hypothesis is a genuine restriction on
  rows, neither automatic nor vacuous.

### §10. The status

`foldConstr_status` packages the five decisive statements.

## What remains, exactly

1. **The residual position itself is reduced, not decided.**  In the residual
   position the fold premises are exactly the closed forms
   (`cutFold_iff_branchClosed_pair`), and their content is exactly the deficit's
   tail discipline (`foldTail_deficit_iff`).  No construction from the row's
   premises reaches them (§6: every `mono`/`congr` transport forces a denied
   membership; every route through `Q` is the `Q`-closure of `GbMDLBranchBuild`;
   the merges produce a weaker sequent with an extra succedent).  So a residual
   fold premise, if it exists, is a *new derivation*, and what is missing is a
   proof that the deficit's tail discipline is satisfiable there.
2. **The separating question is open.**  The fresh route closes the fold at
   every row whose alphabet avoids the reduct universe, and §8 exhibits such a
   row; whether an inhabited row can satisfy *both* the residual's `Uses`
   hypotheses (`Uses x A`, `Uses x A2`, `Uses y B`, `Uses y B2`, `y ∉ Γ`) and
   the empty-deficit condition is not decided here.  If such a row exists, the
   fold is a theorem there by §3; if not, the residual is passivity-adjacent.
   The exhibited fresh row settles neither direction (it is `y`-passive).
3. **No counterexample at an inhabited row.**  No row is constructed on which a
   fold premise fails; `no_construct_of_reduct_deficit` refutes the disciplined
   witness at rank `0` only for the *distinguished* (non-row, atomic-`c`) shape
   with a nonempty component.  The fold at `rl` holds and its fresh hypothesis
   fails; the two ends are inhabited and the residual is not.
4. **The rank axis is closed.**  The fold premises exist at rank `0` from the
   reduct's validity, at the row's rank `k` whenever the deficit is paid, and at
   `k + 1` from the row's cut node; the only blocked rank step is `k + 1` at
   `rl`, and the only residual datum is the deficit's tail discipline.

**Frontier sentence.**  The fold premises are the two closed forms over
`sub c ++ S` (`cutFold_iff_branchClosed_pair`) whose derivational content is
free — a cut-free reduct of the row's shared conclusion at rank `0` — leaving,
for those canonical cut-free witnesses, exactly the **deficit**
`foldDeficit S Γ Δ c = (sub c ++ S) ∩ univ Γ Δ` (`foldTail_deficit_iff`): when the deficit is empty the fold holds at every rank
with no `Q`-closure, no passivity and no `y ∈ Γ` (`cutFold_of_alphabet_off_univ`,
`cutFold_of_row_alphabet_off_univ`, non-vacuous at `fr_row` with
`fr_deficit_empty` and `fr_cutFold`), the deficit is not implied by validity or
derivability (`validity_not_sufficient_foldPremise`), it is nonempty at the
inhabited residual instance `rl` (`rl_deficit_nonempty`, `rl_freshness_fails`),
no canonical transport of the row's premises supplies either premise (§6,
`no_construct_of_erasure`), and the `k + 1` rank step through the row's cut node
is blocked exactly by the outer premise's `sub c` closure, which fails at `rl`
(`rl_foldPremises_succ_blocked`); so the residual is the position where the
deficit's tail discipline must be established by a new derivation, with no
counterexample and no uniform construction known.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]` (`Classical.choice`
enters only through the cut-free completeness `sder_cutfree_of_sValid` /
`completeness` used by §§2–3; `decide` is used only for concrete list and
constructor computations, never `native_decide`).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLFoldConstr

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLDeepUseFold
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLEndgame
open Scripture.Vedic.GbMDLEssentialRoot
open Scripture.Vedic.GbMDLEssLeftRoot
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLBranchObl
open Scripture.Vedic.GbMDLBranchGeneral
open Scripture.Vedic.GbMDLLeafSeq4
open Scripture.Vedic.GbMDLGenShape

/-! ## 1. The fold alphabet and the deficit -/

/-- The alphabet of a fold premise: the subformula closure of the re-fired cut
formula together with the component.  `CutFold` demands `NoCopy` over exactly
this list at both premises; it does **not** demand the row's `sub a` group (that
group is what the two *branches* add on top, `branchPair_iff_foldPremises`). -/
def foldForbidden (S : List Formula) (c : Formula) : List Formula :=
  sub c ++ S

/-- The **deficit** of the fold at the shared conclusion `Γ ⊢ Δ`: the members of
the fold alphabet that occur in the conclusion's subformula universe.  §2 proves
that every alphabet member outside this list is avoided automatically by every
cut-free reduct of `Γ ⊢ Δ`; only the deficit has to be paid by the premise. -/
def foldDeficit (S : List Formula) (Γ Δ : List Formula) (c : Formula) : List Formula :=
  (foldForbidden S c).filter (fun z => decide (z ∈ univ Γ Δ))

theorem mem_foldDeficit {S : List Formula} {Γ Δ : List Formula} {c z : Formula} :
    z ∈ foldDeficit S Γ Δ c ↔ z ∈ foldForbidden S c ∧ z ∈ univ Γ Δ := by
  rw [foldDeficit, List.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, of_decide_eq_true h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, decide_eq_true h2⟩

theorem foldDeficit_sub {S : List Formula} {Γ Δ : List Formula} {c : Formula}
    {z : Formula} (hz : z ∈ foldDeficit S Γ Δ c) : z ∈ foldForbidden S c :=
  (mem_foldDeficit.mp hz).1

/-! ## 2. The reduct-universe tail lemma -/

/-- **The off-universe part of the fold tail discipline is free at a cut-free
reduct.**  If `t` derives the shared conclusion `Γ ⊢ Δ` without cut nodes and
`b` lies outside the subformula universe of that conclusion, then no explicit
tail of `t` contains `b` (`GbMDLEndgame.noCopyAll_of_cutfree_over_univ_true` at
the closed universe `univ Γ Δ`). -/
theorem noCopy_of_cutfree_off_univ {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (ht : cutCount t = 0) {b : Formula} (hb : b ∉ univ Γ Δ) : NoCopy b t := by
  have h := noCopyAll_of_cutfree_over_univ_true t (univ Γ Δ) (S := [b]) closed_univ
    over_univ_l over_univ_r (fun a ha => by
      rw [List.mem_singleton] at ha
      subst ha
      exact hb) ht
  exact h b (List.mem_singleton_self b)

/-- The bundled form: every member of `U` outside the conclusion universe is
avoided by the cut-free reduct. -/
theorem noCopyAll_of_cutfree_off_univ {Γ Δ U : List Formula} (t : SDer true Γ Δ)
    (ht : cutCount t = 0) (hU : ∀ b ∈ U, b ∉ univ Γ Δ) : NoCopyAll U t :=
  fun b hb => noCopy_of_cutfree_off_univ t ht (hU b hb)

/-! ## 3. The fresh route: the fold at every rank when the alphabet avoids the
reduct universe -/

/-- **The fold at every rank from a fresh alphabet.**  If the shared conclusion
`Γ ⊢ Δ` is valid (it always is at an inhabited row: the row's own cut node
derives it) and *no* member of the fold alphabet occurs in the conclusion's
subformula universe, then both fold premises exist with the full tail discipline
and at cut rank `0`: weaken a cut-free reduct of `Γ ⊢ Δ` to `Γ ⊢ c :: Δ`
(resp. `c :: Γ ⊢ Δ`).  No rank step, no `Q`-closure, no passivity hypothesis and
no `→L` data is consumed — this is the complement of the deficit. -/
theorem cutFold_of_alphabet_off_univ {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {c : Formula} (hval : SValid Γ Δ)
    (hoff : ∀ b ∈ foldForbidden S c, b ∉ univ Γ Δ) :
    CutFold S k Γ Δ c := by
  obtain ⟨w, hw⟩ := cutfree_sder_of_der_false (completeness hval)
  have hwscrk : scrk w = 0 := scrk_eq_zero_of_cutfree w hw
  have hwsat : SatCl w := satCl_of_cutfree w hw
  have hnc : NoCopyAll (foldForbidden S c) w := noCopyAll_of_cutfree_off_univ w hw hoff
  refine ⟨SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz),
    SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono, hwscrk]
    omega
  · rw [scrk_mono, hwscrk]
    omega
  · exact (satCl_mono_iff w _ _).mpr hwsat
  · exact (satCl_mono_iff w _ _).mpr hwsat
  · intro b hb
    have hb' : b ∈ foldForbidden S c := List.mem_append_left _ hb
    exact ⟨(noCopy_mono_iff (a := b) w _ _).mpr (hnc b hb'),
      (noCopy_mono_iff (a := b) w _ _).mpr (hnc b hb')⟩
  · intro b hb
    exact (noCopy_mono_iff (a := b) w _ _).mpr (hnc b (List.mem_append_right _ hb))
  · intro b hb
    exact (noCopy_mono_iff (a := b) w _ _).mpr (hnc b (List.mem_append_right _ hb))

/-! ## 4. The exact deficit: only the alphabet's part in the reduct universe
needs to be paid -/

/-- **The tail discipline reduces to the deficit.**  For a cut-free reduct `w` of
`Γ ⊢ Δ` and its two weakenings, the fold alphabet's `NoCopy` conditions are
*equivalent* to their restriction to the deficit `foldDeficit S Γ Δ c`: every
alphabet member outside `univ Γ Δ` is avoided by `w` for free (§2).  So the
residual content of a fold premise built from the reduct is exactly the tail
discipline on the deficit list. -/
theorem foldTail_deficit_iff {S : List Formula} {Γ Δ : List Formula} {c : Formula}
    (w : SDer true Γ Δ) (hw : cutCount w = 0) :
    (NoCopyAll (foldForbidden S c)
        (SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz)) ∧
      NoCopyAll (foldForbidden S c)
        (SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz))) ↔
      (NoCopyAll (foldDeficit S Γ Δ c)
        (SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz)) ∧
      NoCopyAll (foldDeficit S Γ Δ c)
        (SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz))) := by
  have hmono1 : ∀ b ∈ foldForbidden S c, b ∉ univ Γ Δ → NoCopy b
      (SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz)) := by
    intro b hb hb'
    exact (noCopy_mono_iff (a := b) w _ _).mpr (noCopy_of_cutfree_off_univ w hw hb')
  have hmono2 : ∀ b ∈ foldForbidden S c, b ∉ univ Γ Δ → NoCopy b
      (SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz)) := by
    intro b hb hb'
    exact (noCopy_mono_iff (a := b) w _ _).mpr (noCopy_of_cutfree_off_univ w hw hb')
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun b hb => h1 b (foldDeficit_sub hb), fun b hb => h2 b (foldDeficit_sub hb)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro b hb
      by_cases hmem : b ∈ univ Γ Δ
      · exact h1 b (mem_foldDeficit.mpr ⟨hb, hmem⟩)
      · exact hmono1 b hb hmem
    · intro b hb
      by_cases hmem : b ∈ univ Γ Δ
      · exact h2 b (mem_foldDeficit.mpr ⟨hb, hmem⟩)
      · exact hmono2 b hb hmem

/-- **The fold at every rank from the deficit tail discipline.**  A cut-free
reduct of `Γ ⊢ Δ` whose weakenings avoid the deficit list at both fold premises
gives `CutFold` at every rank: §4's equivalence upgrades the deficit conditions
to the full alphabet. -/
theorem cutFold_of_deficit_tail {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {c : Formula} (w : SDer true Γ Δ) (hw : cutCount w = 0)
    (hd1 : NoCopyAll (foldDeficit S Γ Δ c)
      (SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz)))
    (hd2 : NoCopyAll (foldDeficit S Γ Δ c)
      (SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz))) :
    CutFold S k Γ Δ c := by
  obtain ⟨h1, h2⟩ := (foldTail_deficit_iff w hw).mpr ⟨hd1, hd2⟩
  refine ⟨SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz),
    SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_mono, scrk_eq_zero_of_cutfree w hw]
    omega
  · rw [scrk_mono, scrk_eq_zero_of_cutfree w hw]
    omega
  · exact (satCl_mono_iff w _ _).mpr (satCl_of_cutfree w hw)
  · exact (satCl_mono_iff w _ _).mpr (satCl_of_cutfree w hw)
  · intro b hb
    exact ⟨h1 b (List.mem_append_left _ hb), h2 b (List.mem_append_left _ hb)⟩
  · intro b hb
    exact h1 b (List.mem_append_right _ hb)
  · intro b hb
    exact h2 b (List.mem_append_right _ hb)

/-! ## 5. The exact closed form of the fold premises -/

/-- A `ClosedWitness` is exactly a `BranchClosed` recursion: the closed form of
`GbMDLBranchGeneral` has one constructor per rule and no derivation quantifier,
so bundling the three groups is `branchClosed_sound` /
`branchClosed_complete`. -/
theorem closedWitness_iff_branchClosed {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} :
    ClosedWitness U k Γ Δ ↔ BranchClosed U k Γ Δ := by
  constructor
  · rintro ⟨W, hk, hsat, hnc⟩
    exact branchClosed_complete W U k hk hsat hnc
  · intro h
    exact branchClosed_sound h

/-- **The fold premises are exactly their closed forms at every rank.**  The
pair of `CutFold` premises is the pair of `BranchClosed` recursions over the fold
alphabet `sub c ++ S` at the two fold sequents: no quantifier over derivations
remains.  This is the fold-level counterpart of
`leftBranch_iff_branchClosed`. -/
theorem cutFold_iff_branchClosed_pair {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {c : Formula} :
    CutFold S k Γ Δ c ↔
      BranchClosed (foldForbidden S c) k Γ (c :: Δ) ∧
        BranchClosed (foldForbidden S c) k (c :: Γ) Δ := by
  constructor
  · rintro ⟨U1, U2, hk1, hk2, hsat1, hsat2, hcl, hn1, hn2⟩
    refine ⟨(closedWitness_iff_branchClosed).mp ⟨U1, hk1, hsat1, ?_⟩,
      (closedWitness_iff_branchClosed).mp ⟨U2, hk2, hsat2, ?_⟩⟩
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hcl b hb).1
      · exact hn1 b hb
    · intro b hb
      rcases List.mem_append.mp hb with hb | hb
      · exact (hcl b hb).2
      · exact hn2 b hb
  · intro ⟨h1, h2⟩
    obtain ⟨U1, hk1, hsat1, hn1⟩ := branchClosed_sound h1
    obtain ⟨U2, hk2, hsat2, hn2⟩ := branchClosed_sound h2
    refine ⟨U1, U2, hk1, hk2, hsat1, hsat2, fun b hb => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact hn1 b (List.mem_append_left _ hb)
    · exact hn2 b (List.mem_append_left _ hb)
    · exact fun b hb => hn1 b (List.mem_append_right _ hb)
    · exact fun b hb => hn2 b (List.mem_append_right _ hb)

/-- **The decidable cut-free criterion at the fold premises.**  If a cut-free
disciplined closed form `CutFree` exists at each fold sequent over an alphabet
disjoint from the fold alphabet, then the fold holds at every rank.  Unlike
`GbMDLBranchGeneral.cutFold_of_allowedCutFree` this consumes the criteria at the
*fold* sequents (`Γ ⊢ c :: Δ`, `c :: Γ ⊢ Δ`), not at the branch sequents, so no
`x`/`y` and no `sub a` group is involved. -/
theorem cutFold_of_cutFree {S : List Formula} {k K₁ K₂ : Nat} {Γ Δ : List Formula}
    {c : Formula} {T₁ T₂ : List Formula}
    (hd₁ : ∀ b ∈ foldForbidden S c, b ∉ T₁) (hcf₁ : CutFree T₁ Γ (c :: Δ) K₁)
    (hd₂ : ∀ b ∈ foldForbidden S c, b ∉ T₂) (hcf₂ : CutFree T₂ (c :: Γ) Δ K₂) :
    CutFold S k Γ Δ c :=
  (cutFold_iff_branchClosed_pair).mpr
    ⟨branchClosed_of_cutFree hd₁ hcf₁, branchClosed_of_cutFree hd₂ hcf₂⟩

/-! ## 6. The unconstructibility of the canonical shapes -/

section Audit

variable {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c a : Formula}

/-- **`no_construct_of_mono_left_from_B`.**  A `mono` transport of the row's
second inner premise `B : y :: Γ₁ ⊢ c :: Δ` to the left fold premise
`Γ ⊢ c :: Δ` would need `y :: Γ₁ ⊆ Γ`, hence `y ∈ Γ`.  In the residual position
(`y ∉ Γ`) no such transport exists: the fold premise is *smaller* than `B` and
`mono` only enlarges contexts. -/
theorem no_construct_of_mono_left_from_B (hy : y ∉ Γ) :
    ¬ (∀ z ∈ y :: Γ₁, z ∈ Γ) :=
  fun h => hy (h y List.mem_cons_self)

/-- **`no_construct_of_congr_left_from_B`.**  The `congr` transport (set equality
of contexts) forces the same membership. -/
theorem no_construct_of_congr_left_from_B (hy : y ∉ Γ) :
    ¬ (∀ z, z ∈ y :: Γ₁ ↔ z ∈ Γ) :=
  fun h => hy ((h y).mp List.mem_cons_self)

/-- **`no_construct_of_mono_left_from_R1`.**  The first inner premise lives at
`a :: Γ`; dropping `a` needs `a ∈ Γ`, which the row denies. -/
theorem no_construct_of_mono_left_from_R1 (ha : a ∉ Γ) :
    ¬ (∀ z ∈ a :: Γ, z ∈ Γ) :=
  fun h => ha (h a List.mem_cons_self)

/-- **`no_construct_of_congr_left_from_R1`.** -/
theorem no_construct_of_congr_left_from_R1 (ha : a ∉ Γ) :
    ¬ (∀ z, z ∈ a :: Γ ↔ z ∈ Γ) :=
  fun h => ha ((h a).mp List.mem_cons_self)

/-- **`no_construct_of_mono_left_from_L`.**  Weakening the row's outer premise
`Γ ⊢ a :: Δ` to the left fold premise needs the succedent inclusion
`a :: Δ ⊆ c :: Δ`, which forces `a = c` or `a ∈ Δ`; with `a ≠ c` the row's
`c ∉ sub a` case and `a ∉ Δ` no transport exists. -/
theorem no_construct_of_mono_left_from_L (hac : a ≠ c) (haΔ : a ∉ Δ) :
    ¬ (∀ z ∈ a :: Δ, z ∈ c :: Δ) := by
  intro h
  rcases List.mem_cons.mp (h a List.mem_cons_self) with heq | hin
  · exact hac heq
  · exact haΔ hin

/-- **`no_construct_of_mono_right_from_L`.**  The right fold premise's succedent
is `Δ`, so the transport forces `a ∈ Δ`. -/
theorem no_construct_of_mono_right_from_L (haΔ : a ∉ Δ) :
    ¬ (∀ z ∈ a :: Δ, z ∈ Δ) :=
  fun h => haΔ (h a List.mem_cons_self)

/-- **`no_construct_of_mono_left_from_A`.**  The first inner premise's succedent
is `x :: c :: Δ`; the transport to `c :: Δ` forces `x ∈ c :: Δ`.  (Its *context*
half `Γ₁ ⊆ Γ` does hold, so the succedent is the exact obstruction.) -/
theorem no_construct_of_mono_left_from_A (hx : x ∉ c :: Δ) :
    ¬ (∀ z ∈ x :: c :: Δ, z ∈ c :: Δ) :=
  fun h => hx (h x List.mem_cons_self)

/-- **`no_construct_of_mono_right_from_A2`.**  Dually, the transport of `A2`
forces `x ∈ Δ`. -/
theorem no_construct_of_mono_right_from_A2 (hx : x ∉ Δ) :
    ¬ (∀ z ∈ x :: Δ, z ∈ Δ) :=
  fun h => hx (h x List.mem_cons_self)

/-- **`no_construct_of_mono_right_from_B2`.**  The second inner premise's
secondary half lives at `y :: Γ₂`; the transport to `c :: Γ` forces
`y ∈ c :: Γ`. -/
theorem no_construct_of_mono_right_from_B2 (hy : y ∉ c :: Γ) :
    ¬ (∀ z ∈ y :: Γ₂, z ∈ c :: Γ) :=
  fun h => hy (h y List.mem_cons_self)

/-- **`no_construct_of_merge`.**  The `A`–`Q` merge of
`GbMDLBranchBuild.leftBranch_of_q_closure` (and the `A2`–`Q` dual) concludes
`Θ ⊢ (c :: Δ) ++ Δ₁`, whose succedent is the fold premise's succedent *plus* the
`→R` tail `Δ₁`.  A `mono` transport to the left fold premise would have to
shrink that succedent, so any `d ∈ Δ₁ \ (c :: Δ)` blocks it: the merge is a
weaker sequent than the fold premise, never a route to it. -/
theorem no_construct_of_merge {Θ Δ Δ₁ : List Formula} {c d : Formula}
    (hd : d ∈ Δ₁) (hnd : d ∉ c :: Δ) :
    ¬ (∀ z ∈ (c :: Δ) ++ Δ₁, z ∈ c :: Δ) :=
  fun h => hnd (h d (List.mem_append_right _ hd))

/-- **`no_construct_of_congr_merge`.**  The set-equality form of the same
obstruction. -/
theorem no_construct_of_congr_merge {Θ Δ Δ₁ : List Formula} {c d : Formula}
    (hd : d ∈ Δ₁) (hnd : d ∉ c :: Δ) :
    ¬ (∀ z, z ∈ (c :: Δ) ++ Δ₁ ↔ z ∈ c :: Δ) :=
  fun h => hnd ((h d).mp (List.mem_append_right _ hd))

/-- **`no_construct_of_mono_right_from_R2`.**  The second inner premise lives at
`c :: a :: Γ`; dropping `a` needs `a ∈ c :: Γ`, hence `a ∈ Γ` (the row's
`a ≠ c` case). -/
theorem no_construct_of_mono_right_from_R2 (ha : a ∉ Γ) (hac : a ≠ c) :
    ¬ (∀ z ∈ c :: a :: Γ, z ∈ c :: Γ) := by
  intro h
  rcases List.mem_cons.mp (h a (List.mem_cons_of_mem c List.mem_cons_self)) with heq | hin
  · exact hac heq
  · exact ha hin

end Audit

/-- **`no_construct_of_erasure`.**  The erasure route's passivity hypothesis is
not removable.  The premise `B = ax atom 0 : atom 0 :: [] ⊢ atom 1 :: [atom 0]`
essentially uses `y = atom 0` (the initial sequent's atom), yet the target of the
`y`-erasure, `[] ⊢ atom 1 :: [atom 0]`, is *invalid* — so no derivation of it
exists at any cut rank.  Hence in the residual position (`Uses y B`, `y ∉ Γ`)
the erasure route cannot supply the fold premise. -/
theorem no_construct_of_erasure :
    ∃ B : SDer true (Formula.atom 0 :: []) (Formula.atom 1 :: [Formula.atom 0]),
      Uses (Formula.atom 0) B ∧
        ¬ SValid [] (Formula.atom 1 :: [Formula.atom 0]) := by
  refine ⟨SDer.ax (p := 0) (by simp) (by simp), ?_, ?_⟩
  · rfl
  intro h
  have hF : MFrame (⟨fun _ _ => true, fun _ _ _ => false⟩ : Frame 1) := by
    refine ⟨fun w => rfl, fun u v w _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · intro w X Y h
      simp at h
    · intro w X Y Z h _ _
      simp at h
    · intro w X
      rfl
    · intro w X Y h
      simp at h
  obtain ⟨δ, hδ, hδt⟩ := h 1 ⟨fun _ _ => true, fun _ _ _ => false⟩ hF
    (fun _ _ => false) 0 (by intro γ hγ; simp at hγ)
  rcases List.mem_cons.mp hδ with rfl | hδ
  · simp [Frame.eval] at hδt
  · rcases List.mem_cons.mp hδ with rfl | hδ
    · simp [Frame.eval] at hδt
    · simp at hδ

/-- **`no_construct_of_reduct_deficit`.**  At the distinguished shape the fold
premise's tail discipline is *not* a consequence of validity and the cut-free
core.  The sequent `[atom 0 → atom 1, atom 0] ⊢ [atom 1]` is derivable, but with
the component `[atom 0]` every rank-zero derivation of it copies `atom 0` into an
explicit tail (`GbMDLDeepUseFold.noCopy_atom0_of_atom1_mem`), so no disciplined
witness over the fold alphabet `sub (atom 1) ++ [atom 0]` exists at rank `0`.
This is the fold-premise form of `validity_not_sufficient`: the deficit of §4 is
genuine, not an artifact of the route. -/
theorem no_construct_of_reduct_deficit :
    ¬ ClosedWitness (foldForbidden [Formula.atom 0] (Formula.atom 1)) 0
      [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
      [Formula.atom 1] := by
  rintro ⟨u, hk, -, hn⟩
  have hk0 : scrk u = 0 := by omega
  have hΓ : ∀ z ∈ [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0],
      z = Formula.atom 0 ∨ z = Formula.imp (Formula.atom 0) (Formula.atom 1) := by
    intro z hz
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hΔ : ∀ z ∈ [Formula.atom 1],
      (∃ p, z = Formula.atom p) ∨ z = Formula.bot := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    exact Or.inl ⟨1, rfl⟩
  have hmem1 : Formula.atom 1 ∈ ([Formula.atom 1] : List Formula) := by simp
  have hmem0 : Formula.atom 0 ∉ ([Formula.atom 1] : List Formula) := by simp
  have hnc := noCopy_atom0_of_atom1_mem u hΓ hΔ hk0 hmem1 hmem0
  exact hnc (hn (Formula.atom 0) (List.mem_append_right _ (List.mem_singleton_self _)))

/-- The distinguished fold premise's sequent is derivable (`→L` at
`atom 0 → atom 1` over two initial sequents), so §6's no-construct is not
vacuous on the semantic side: only the tail discipline fails. -/
theorem derivable_foldPremise_distinguished :
    Nonempty (SDer true [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
      [Formula.atom 1]) :=
  ⟨SDer.sImpL (x := Formula.atom 0) (y := Formula.atom 1)
    (Γ := [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0])
    (Δ := [Formula.atom 1]) (Γ₁ := [Formula.atom 0])
    (by simp) (by simp)
    (SDer.ax (p := 0) (Γ := [Formula.atom 0]) (Δ := Formula.atom 0 :: [Formula.atom 1])
      (by simp) (by simp))
    (SDer.ax (p := 1) (Γ := Formula.atom 1 :: [Formula.atom 0])
      (Δ := [Formula.atom 1]) (by simp) (by simp))⟩

/-- **The packaged deficit obstruction.**  The distinguished fold premise is
valid and has a rank-zero core, yet no rank-zero witness avoids the fold
alphabet `sub (atom 1) ++ [atom 0]`.  So the residual of the fold premises is
exactly the tail discipline on the deficit, and it is not implied by validity or
by derivability. -/
theorem validity_not_sufficient_foldPremise :
    SValid [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
        [Formula.atom 1] ∧
      Nonempty (SDer true [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
        [Formula.atom 1]) ∧
      ¬ ClosedWitness (foldForbidden [Formula.atom 0] (Formula.atom 1)) 0
        [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
        [Formula.atom 1] := by
  obtain ⟨w⟩ := derivable_foldPremise_distinguished
  exact ⟨SDer.sound w, ⟨w⟩, no_construct_of_reduct_deficit⟩

/-! ## 7. The row interface: the fresh route at a row, the `k + 1` near-miss,
and its blocked ingredient at the inhabited residual instance -/

section Row

variable {S : List Formula} {k : Nat} {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {x y c : Formula}
  {hm : Formula.imp x y ∈ Formula.imp x y :: Δ}
  {hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ}
  {Q : SDer true (x :: Γ) (y :: Δ₁)}
  {hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ}
  {hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ}
  {A : SDer true Γ₁ (x :: c :: Δ)} {B : SDer true (y :: Γ₁) (c :: Δ)}
  {hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ}
  {hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ}
  {A2 : SDer true Γ₂ (x :: Δ)} {B2 : SDer true (y :: Γ₂) Δ}

/-- The row's own cut node.  `EssLeftRootRow`'s first conjunct is `SatClS` of
this term. -/
def rowCut (hm : Formula.imp x y ∈ Formula.imp x y :: Δ)
    (hsub : ∀ z ∈ Δ₁, z ∈ Formula.imp x y :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ Formula.imp x y :: Γ)
    (hsub₁ : ∀ z ∈ Γ₁, z ∈ Formula.imp x y :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: Formula.imp x y :: Γ)
    (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: Formula.imp x y :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ) : SDer true Γ Δ :=
  SDer.sCut rfl
    (SDer.sImpR (x := x) (y := y) (Γ := Γ) (Δ := Formula.imp x y :: Δ)
      (Δ₁ := Δ₁) hm hsub Q)
    (SDer.sCut rfl
      (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
        (Γ₁ := Γ₁) hm₁ hsub₁ A B)
      (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
        (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2))

/-- **The row's own cut node is saturated and `S`-avoiding** (the row's first
conjunct, re-read on `rowCut`). -/
theorem rowCut_satClS
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    SatCl (rowCut hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) ∧
      NoCopyAll S (rowCut hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) :=
  h.1

/-- **The fresh route at a row.**  If no member of the fold alphabet `sub c ++ S`
occurs in the subformula universe of the row's shared conclusion `Γ ⊢ Δ`, the
fold holds at the row's rank: a cut-free reduct of `Γ ⊢ Δ` (valid, since the
row's own cut node derives it) weakens to both fold premises and the tail
discipline is free off the universe (§2–§3).  No `Q`-closure, no passivity, no
`y ∈ Γ`, no `→L` data. -/
theorem cutFold_of_row_alphabet_off_univ
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2)
    (hoff : ∀ b ∈ foldForbidden S c, b ∉ univ Γ Δ) :
    CutFold S k Γ Δ c :=
  cutFold_of_alphabet_off_univ (SDer.sound (rowCut hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2))
    hoff

/-- **The `k + 1` near-miss.**  Weakening the row's own cut node gives *both*
fold premises at cut rank exactly `k + 1` (`rank a = k + 1` is the row's rank
step), saturated and `S`-avoiding.  The only datum `CutFold S k Γ Δ c` still
needs is the `sub c`/`sub a` tail discipline, which weakening the cut node
cannot supply: the cut node's `sub c` group is the *outer* premise's, and that is
exactly the ingredient `GbMDLCutRoot.cutFold_succ_of_left_closure` names. -/
theorem foldPremises_at_succ
    (h : EssLeftRootRow S k Γ Δ Δ₁ Γ₁ Γ₂ x y c hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂
      A2 B2) :
    (∃ U1 : SDer true Γ (c :: Δ),
        scrk U1 ≤ k + 1 ∧ SatCl U1 ∧ NoCopyAll S U1) ∧
      (∃ U2 : SDer true (c :: Γ) Δ,
        scrk U2 ≤ k + 1 ∧ SatCl U2 ∧ NoCopyAll S U2) := by
  have hrank : rank (Formula.imp x y) = k + 1 := h.2.2.2.2.2.1
  have hLk : scrk (SDer.sImpR (x := x) (y := y) (Γ := Γ)
      (Δ := Formula.imp x y :: Δ) (Δ₁ := Δ₁) hm hsub Q) ≤ k := h.2.1
  have hRk : scrk (SDer.sCut rfl
      (SDer.sImpL (x := x) (y := y) (Γ := Formula.imp x y :: Γ) (Δ := c :: Δ)
        (Γ₁ := Γ₁) hm₁ hsub₁ A B)
      (SDer.sImpL (x := x) (y := y) (Γ := c :: Formula.imp x y :: Γ) (Δ := Δ)
        (Γ₁ := Γ₂) hm₂ hsub₂ A2 B2)) ≤ k := h.2.2.1
  have hu : scrk (rowCut hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) = k + 1 := by
    rw [rowCut, scrk_sCut, hrank, Nat.max_eq_right (by omega)]
  obtain ⟨hsat, hnc⟩ := h.1
  have hsat' : SatCl (rowCut hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2) := hsat
  refine ⟨⟨SDer.mono (rowCut hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
      (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz), ?_, ?_, ?_⟩,
    ⟨SDer.mono (rowCut hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2)
      (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz), ?_, ?_, ?_⟩⟩
  · rw [scrk_mono, hu]
    omega
  · exact (satCl_mono_iff _ _ _).mpr hsat'
  · exact (noCopyAll_mono_iff _ _ _).mpr hnc
  · rw [scrk_mono, hu]
    omega
  · exact (satCl_mono_iff _ _ _).mpr hsat'
  · exact (noCopyAll_mono_iff _ _ _).mpr hnc

end Row

/-- **The blocked ingredient at the inhabited residual instance `rl`.**  The
`k + 1` route (`foldPremises_at_succ`, `GbMDLCutRoot.cutFold_succ_of_left_closure`)
needs `NoCopy b rlL` for every `b ∈ sub rlC` — the *outer* premise's tail
discipline over the inner cut formula.  At `rl` the outer `→R` premise's tail is
the whole right context `rlΔ = [atom 5, atom 5 → atom 5]`, which contains
`atom 5 ∈ sub rlC`, so the ingredient fails while the fold itself holds
(`rl_cutFold`).  Hence the `k + 1` route is genuinely blocked at an inhabited row
and the fold there is not a weakening of the row's cut. -/
theorem rl_outer_noCopy_fails : ¬ (∀ b ∈ sub rlC, NoCopy b rlL) := by
  intro h
  have h5 : Formula.atom 5 ∈ sub rlC := by simp [rlC, sub]
  have hnc := h (Formula.atom 5) h5
  have hnot : Formula.atom 5 ∉ rlΔ₁ :=
    ((noCopy_sImpR_iff (a := Formula.atom 5)).mp hnc).1
  have hmem : Formula.atom 5 ∈ rlΔ₁ := by simp [rlΔ₁, rlΔ, rlP]
  exact hnot hmem

/-- **The near-miss at `rl`, packaged**: both fold premises exist at rank `2`
(the row's `k + 1`) from the row's cut node, and the `sub c` ingredient the
rank-`k` fold needs fails at the same instance. -/
theorem rl_foldPremises_succ_blocked :
    (∃ U1 : SDer true rlΓ (rlC :: rlΔ), scrk U1 ≤ 1 + 1 ∧ SatCl U1 ∧ NoCopyAll [] U1) ∧
      (∃ U2 : SDer true (rlC :: rlΓ) rlΔ, scrk U2 ≤ 1 + 1 ∧ SatCl U2 ∧
        NoCopyAll [] U2) ∧
      ¬ (∀ b ∈ sub rlC, NoCopy b rlL) :=
  ⟨(foldPremises_at_succ (S := []) rl_shape).1, (foldPremises_at_succ (S := []) rl_shape).2,
    rl_outer_noCopy_fails⟩

/-! ## 8. An inhabited row with an empty deficit (the fresh route is not vacuous) -/

/-- The antecedent `atom 0 → atom 0` (both `x` and `y`). -/
abbrev frX : Formula := Formula.imp (Formula.atom 0) (Formula.atom 0)

/-- The inner cut formula `atom 1 → atom 1`: compound, outside `sub (x → x)`. -/
abbrev frC : Formula := Formula.imp (Formula.atom 1) (Formula.atom 1)

/-- The shared conclusion's formula `atom 2 → atom 2`. -/
abbrev frD : Formula := Formula.imp (Formula.atom 2) (Formula.atom 2)

/-- The outer cut formula `x → x`. -/
abbrev frA : Formula := Formula.imp frX frX

/-- The shared left context: empty. -/
abbrev frΓ : List Formula := []

/-- The shared right context: `[atom 2 → atom 2]`. -/
abbrev frΔ : List Formula := [frD]

/-- The outer `→R` tail: empty. -/
abbrev frΔ₁ : List Formula := []

/-- The first inner premise's tail: empty. -/
abbrev frΓ₁ : List Formula := []

/-- The second inner premise's tail: empty. -/
abbrev frΓ₂ : List Formula := []

/-- The outer `→R` premise `x :: Γ ⊢ y :: Δ₁`. -/
abbrev frQ : SDer true (frX :: frΓ) (frX :: frΔ₁) :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 0)
    (Γ := frX :: frΓ) (Δ := frX :: frΔ₁) (Δ₁ := [])
    (by simp [frX]) (by simp) (SDer.ax (p := 0) (by simp) (by simp [frX]))

/-- The outer premise `Γ ⊢ a :: Δ`. -/
abbrev frL : SDer true frΓ (frA :: frΔ) :=
  SDer.sImpR (x := frX) (y := frX) (Γ := frΓ) (Δ := frA :: frΔ) (Δ₁ := [])
    (by simp [frA]) (by simp) frQ

/-- The first half of the first inner premise `Γ₁ ⊢ x :: c :: Δ`. -/
abbrev frA1 : SDer true frΓ₁ (frX :: frC :: frΔ) :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 0) (Γ := frΓ₁)
    (Δ := frX :: frC :: frΔ) (Δ₁ := [])
    (by simp [frX]) (by simp) (SDer.ax (p := 0) (by simp) (by simp [frX]))

/-- The second half of the first inner premise `y :: Γ₁ ⊢ c :: Δ`. -/
abbrev frB1 : SDer true (frX :: frΓ₁) (frC :: frΔ) :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1) (Γ := frX :: frΓ₁)
    (Δ := frC :: frΔ) (Δ₁ := [])
    (by simp [frC]) (by simp) (SDer.ax (p := 1) (by simp) (by simp [frC]))

/-- The first half of the second inner premise `Γ₂ ⊢ x :: Δ`. -/
abbrev frA2 : SDer true frΓ₂ (frX :: frΔ) :=
  SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 0) (Γ := frΓ₂)
    (Δ := frX :: frΔ) (Δ₁ := [])
    (by simp [frX]) (by simp) (SDer.ax (p := 0) (by simp) (by simp [frX]))

/-- The second half of the second inner premise `y :: Γ₂ ⊢ Δ`. -/
abbrev frB2 : SDer true (frX :: frΓ₂) frΔ :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2) (Γ := frX :: frΓ₂)
    (Δ := frΔ) (Δ₁ := [])
    (by simp [frΔ]) (by simp) (SDer.ax (p := 2) (by simp) (by simp [frΔ]))

/-- The first inner premise `a :: Γ ⊢ c :: Δ` (`→L` at `a`). -/
abbrev frR1 : SDer true (frA :: frΓ) (frC :: frΔ) :=
  SDer.sImpL (x := frX) (y := frX) (Γ := frA :: frΓ) (Δ := frC :: frΔ)
    (Γ₁ := frΓ₁) (by simp [frA]) (by simp) frA1 frB1

/-- The second inner premise `c :: a :: Γ ⊢ Δ` (`→L` at `a`). -/
abbrev frR2 : SDer true (frC :: frA :: frΓ) frΔ :=
  SDer.sImpL (x := frX) (y := frX) (Γ := frC :: frA :: frΓ) (Δ := frΔ)
    (Γ₁ := frΓ₂) (by simp [frA]) (by simp) frA2 frB2

/-- **The fresh row is inhabited.**  All four leaf derivations are initial
sequents over their own reflexivity principal, every explicit tail is empty, and
the row's data hold at `k = 1`. -/
theorem fr_row :
    EssLeftRootRow (S := []) (k := 1) (Γ := frΓ) (Δ := frΔ) (Δ₁ := frΔ₁)
      (Γ₁ := frΓ₁) (Γ₂ := frΓ₂) (x := frX) (y := frX) (c := frC)
      (hm := by simp [frA]) (hsub := by simp [frΔ₁])
      (Q := frQ) (hm₁ := by simp [frA]) (hsub₁ := by simp [frΓ₁])
      (A := frA1) (B := frB1) (hm₂ := by simp [frA, frC])
      (hsub₂ := by simp [frΓ₂]) (A2 := frA2) (B2 := frB2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · simp [SatCl, NoCopy, rowCut, frL, frQ, frR1, frR2, frA1, frB1, frA2, frB2,
        frA, frC, frX, frΓ, frΔ, frΔ₁, frΓ₁, frΓ₂]
    · intro a ha
      simp at ha
  · show scrk frL ≤ 1
    simp [frL, frQ]
  · show scrk (SDer.sCut rfl frR1 frR2) ≤ 1
    simp [frR1, frR2, frA1, frB1, frA2, frB2, frC]
  · exact nonAtom_of_eq_imp (c := frC) (x := Formula.atom 1) (y := Formula.atom 1) rfl
  · exact Or.inl (by
      show frA = Formula.imp frX frX ∨ Uses frA frA1 ∨ Uses frA frB1
      exact Or.inl rfl)
  · simp [frA, frX, rank_imp]
  · simp [frC, frA, frX, sub]
  · simp [frΓ]

/-- The inner cut formula's subformula closure, explicitly. -/
theorem fr_sub_c : sub frC = [frC, Formula.atom 1, Formula.atom 1] := by decide

/-- The conclusion's subformula closure, explicitly. -/
theorem fr_sub_d : sub frD = [frD, Formula.atom 2, Formula.atom 2] := by decide

/-- The reduct universe of the fresh row, explicitly. -/
theorem fr_univ_d : univ frΓ frΔ = [frD, Formula.atom 2, Formula.atom 2] := by decide

/-- **The fresh row's alphabet is off the reduct universe**: no member of
`sub c ++ S` occurs in `univ Γ Δ`. -/
theorem fr_fresh : ∀ b ∈ foldForbidden [] frC, b ∉ univ frΓ frΔ := by
  intro b hb
  have hb' : b ∈ [frC, Formula.atom 1, Formula.atom 1] := by
    simpa [foldForbidden, fr_sub_c] using hb
  rw [fr_univ_d]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb' ⊢
  rcases hb' with rfl | rfl | rfl <;> simp

/-- The fresh row's deficit is empty. -/
theorem fr_deficit_empty : foldDeficit [] frΓ frΔ frC = [] := by
  simp [foldDeficit, foldForbidden, univ, frΓ, frΔ, sub, frC, frD]

/-- **The fresh route at the inhabited row**: `CutFold` at the row's rank with no
`Q`-closure, no passivity, no `y ∈ Γ` and no `→L` construction. -/
theorem fr_cutFold : CutFold [] 1 frΓ frΔ frC :=
  cutFold_of_row_alphabet_off_univ (h := fr_row) fr_fresh

/-- The row's first inner premise does **not** essentially use `y`: its principal
is `c = atom 1 → atom 1`, and its leaf is the atom `atom 1`. -/
theorem fr_passive_B1 : ¬ Uses frX frB1 := by
  simp only [frB1, Uses]
  decide

/-- The row's second inner premise does **not** essentially use `y` either. -/
theorem fr_passive_B2 : ¬ Uses frX frB2 := by
  simp only [frB2, Uses]
  decide

/-- The row's `A2` essentially uses `x` (its principal is `x` itself). -/
theorem fr_uses_A2 : Uses frX frA2 := by
  simp only [frA2, Uses]
  decide

/-- The row's `A` essentially uses `x` (its principal is `x` itself). -/
theorem fr_uses_A1 : Uses frX frA1 := by
  simp only [frA1, Uses]
  decide

/-- **The fresh row also satisfies the earlier `y`-passivity route**: it is a
consistency check between §3 and `GbMDLBranchObl.branchPair_of_passive_y`, not a
separation of the routes. -/
theorem fr_cutFold_via_passive_y : CutFold [] 1 frΓ frΔ frC :=
  cutFold_of_branchPair fr_row
    (branchPair_of_passive_y fr_row fr_passive_B1 fr_passive_B2).1
    (branchPair_of_passive_y fr_row fr_passive_B1 fr_passive_B2).2

/-- The fresh fold premise `Γ ⊢ c :: Δ`, explicitly: `→R` at the reflexivity
principal `c` over an initial sequent. -/
abbrev frU1 : SDer true frΓ (frC :: frΔ) :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1) (Γ := frΓ)
    (Δ := frC :: frΔ) (Δ₁ := [])
    (by simp [frC]) (by simp) (SDer.ax (p := 1) (by simp) (by simp [frC]))

/-- The fresh row's fold premise carries the full tail discipline, explicitly. -/
theorem fr_foldPremise_left :
    scrk frU1 ≤ 1 ∧ SatCl frU1 ∧ NoCopyAll (sub frC) frU1 ∧ NoCopyAll [] frU1 := by
  refine ⟨by simp [frU1], by simp [frU1, SatCl], ?_, fun b hb => by simp at hb⟩
  intro b hb
  rw [fr_sub_c] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> simp [frU1, NoCopy]

/-- **The packaged non-vacuity.**  An inhabited essential `→L`-root row
(`fr_row`) whose fold alphabet avoids the reduct universe, with the deficit
empty and the fold a theorem at the row's rank.  The witness is deliberately
constructed over four reflexivity principals, so it also satisfies the earlier
`y`/`x`-passivity routes; it is a non-vacuity check of the *hypothesis* of §3,
not a separation of the fresh route from the erasure routes (the separating row,
if any, must satisfy the residual's `Uses` hypotheses, which is left open). -/
theorem fr_status :
    EssLeftRootRow (S := []) (k := 1) (Γ := frΓ) (Δ := frΔ) (Δ₁ := frΔ₁)
        (Γ₁ := frΓ₁) (Γ₂ := frΓ₂) (x := frX) (y := frX) (c := frC)
        (hm := by simp [frA]) (hsub := by simp [frΔ₁])
        (Q := frQ) (hm₁ := by simp [frA]) (hsub₁ := by simp [frΓ₁])
        (A := frA1) (B := frB1) (hm₂ := by simp [frA, frC])
        (hsub₂ := by simp [frΓ₂]) (A2 := frA2) (B2 := frB2) ∧
      foldDeficit [] frΓ frΔ frC = [] ∧
      CutFold [] 1 frΓ frΔ frC :=
  ⟨fr_row, fr_deficit_empty, fr_cutFold⟩

/-! ## 9. The contrast at the inhabited residual instance: the deficit is real -/

/-- **The fresh hypothesis fails at `rl`.**  `atom 5` is both a member of the
fold alphabet (`atom 5 ∈ sub rlC`) and a member of the reduct universe (it is a
member of the shared left context `rlΓ`), so `rl`'s deficit is nonempty and the
fresh route of §3 does not apply at `rl` — while the fold there is a theorem
(`rl_cutFold`).  Together with `fr_fresh` this shows the fresh hypothesis is a
genuine restriction on rows, not an artifact. -/
theorem rl_deficit_nonempty : Formula.atom 5 ∈ foldDeficit [] rlΓ rlΔ rlC := by
  refine mem_foldDeficit.mpr ⟨List.mem_append_left _ (by simp [rlC, sub]), ?_⟩
  simp [univ, rlΓ, rlΔ, rlP, rlU, sub]

/-- **The fresh route is not the `rl` fold**: its hypothesis fails there. -/
theorem rl_freshness_fails : ¬ (∀ b ∈ foldForbidden [] rlC, b ∉ univ rlΓ rlΔ) := by
  intro h
  have h5f : Formula.atom 5 ∈ foldForbidden [] rlC :=
    List.mem_append_left _ (by simp [rlC, sub])
  have h5u : Formula.atom 5 ∈ univ rlΓ rlΔ := by
    simp [univ, rlΓ, rlΔ, rlP, rlU, sub]
  exact h (Formula.atom 5) h5f h5u

/-! ## 10. The status -/

/-- **The status of the fold premises.**  Five conjuncts:

1. the fold premises are *exactly* their closed forms at every rank over the
   fold alphabet `sub c ++ S` (`cutFold_iff_branchClosed_pair`): no quantifier
   over derivations remains (and a `CutFree` witness at the two fold sequents
   over a disjoint alphabet settles them at every rank, `cutFold_of_cutFree`);
2. if the alphabet avoids the reduct universe `univ Γ Δ`, the fold holds at
   every rank with no `Q`-closure, no passivity and no `y ∈ Γ`
   (`cutFold_of_alphabet_off_univ`, at a row `cutFold_of_row_alphabet_off_univ`);
3. for the canonical cut-free reduct's weakenings the off-deficit part of the
   tail discipline is free, so the residual content is exactly the deficit
   `foldDeficit S Γ Δ c` (`foldTail_deficit_iff`);
4. the deficit is genuine: the distinguished fold premise is valid and has a
   rank-zero core, yet no rank-zero witness avoids `sub (atom 1) ++ [atom 0]`
   (`validity_not_sufficient_foldPremise`);
5. both ends are inhabited: the fresh hypothesis holds at `fr_row` with an empty
   deficit (`fr_status`) and fails at `rl` with a nonempty one
   (`rl_deficit_nonempty`), whose fold nevertheless holds (`rl_cutFold`).

The remaining §6–§7 statements — the forced memberships of every `mono`/`congr`
transport, the invalidity of the erasure target, the `k + 1` near-miss and its
blocked `sub c` ingredient at `rl` — are the audit of the canonical routes. -/
theorem foldConstr_status :
    (∀ {S : List Formula} {k : Nat} {Γ Δ : List Formula} {c : Formula},
        CutFold S k Γ Δ c ↔
          BranchClosed (foldForbidden S c) k Γ (c :: Δ) ∧
            BranchClosed (foldForbidden S c) k (c :: Γ) Δ) ∧
      (∀ {S : List Formula} {k : Nat} {Γ Δ : List Formula} {c : Formula}
          (hval : SValid Γ Δ),
        (∀ b ∈ foldForbidden S c, b ∉ univ Γ Δ) → CutFold S k Γ Δ c) ∧
      (∀ {S : List Formula} {Γ Δ : List Formula} {c : Formula}
          (w : SDer true Γ Δ), cutCount w = 0 →
        ((NoCopyAll (foldForbidden S c)
            (SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz)) ∧
          NoCopyAll (foldForbidden S c)
            (SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz))) ↔
          (NoCopyAll (foldDeficit S Γ Δ c)
            (SDer.mono w (fun z hz => hz) (fun z hz => List.mem_cons_of_mem c hz)) ∧
          NoCopyAll (foldDeficit S Γ Δ c)
            (SDer.mono w (fun z hz => List.mem_cons_of_mem c hz) (fun z hz => hz))))) ∧
      (¬ ClosedWitness (foldForbidden [Formula.atom 0] (Formula.atom 1)) 0
        [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 0]
        [Formula.atom 1]) ∧
      (Formula.atom 5 ∈ foldDeficit [] rlΓ rlΔ rlC ∧ CutFold [] 1 rlΓ rlΔ rlC) :=
  ⟨cutFold_iff_branchClosed_pair, fun hval hoff => cutFold_of_alphabet_off_univ hval hoff,
    (fun {S : List Formula} {Γ Δ : List Formula} {c : Formula} (w : SDer true Γ Δ)
        (hw : cutCount w = 0) => foldTail_deficit_iff (S := S) (c := c) w hw),
    no_construct_of_reduct_deficit,
    ⟨rl_deficit_nonempty, rl_cutFold⟩⟩




end Scripture.Vedic.GbMDLFoldConstr
