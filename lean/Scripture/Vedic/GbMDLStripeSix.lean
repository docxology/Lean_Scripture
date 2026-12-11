import Scripture.Vedic.GbMDLStripeFive
import Scripture.Vedic.GbMDLResidualRoot
import Scripture.Vedic.GbMDLCutResidual

/-!
# Layer 3 — GbMDL: the `(2,2)` redundancy-free boundary inspected below the
premise roots — the sixth rung, its exact surviving shape, and a weight-ten
residual inhabitant

`GbMDLStripeFive.ObstructedFive` is the last family of the stripe ladder: the
`(2,2)` pair — both premises weigh two, i.e. each is a single unary rule over a
leaf — with the cut formula in neither conclusion context (`a ∉ Γ`, `a ∉ Δ`), so
no `CtxLe` is available and neither premise's last rule re-fires.  StripeFive's
"What remains" asked for a device that inspects *below* the premise roots or for
a general conclusion reconstruction.  This module supplies both, and the answer
is **negative**: the family is *not* uniformly settleable.  A weight-ten residual
inhabitant is constructed and kernel-checked, so the unconditional `k = 4`
instance of `GbMDLCutStripe.cutResidual_weight_ge_of_stripe` is **false**, not
merely unclaimed; since the instance's premise weights sum to exactly four, the
same refutation kills every `k ≥ 4` candidate rung.

## What is proved

### §0. Rule `4` is absent from both roots

A weight-one derivation is a leaf (`eq_ax_or_botL_of_weight_le_one`), but a
`4`-node's premise lives over a boxed context, where neither an atom nor `⊥`
(the only leaf witnesses) can occur: `weight_ne_one_of_boxes_context`.  Hence the
`4` disjunct of `weight_two_cases` is empty at both premises: every
`ObstructedFive` member has left root `→R`, `T` or `D₁`
(`obstructedFive_left_root`) and right root `→R`, `T` or `D₁`
(`obstructedFive_right_root`).

### §1–§5. The hard instance and its residual proof

Instance: `Γ = []`, `Δ = [p → q, r → p]`, cut formula `p` (atoms `p = atom 0`,
`q = atom 1`, `r = atom 2`).  The left premise is `→R` at `p → q` over the
initial sequent `p ⊢ q, p` — the witness `p` sits in the **explicit tail**
`[p]`; the right premise is `→R` at `r → p` over `r, p ⊢ p` — the witness `p`
sits in the premise's **left body**.  Both premises weigh two, the cut formula is
in neither conclusion context, and the node weighs `10` (`hardU`, `hardV`,
`hardCut`, `hard_obstructedFive`, `hardCut_weight`).

* `AvoidAllBut z t` — every explicit tail of `t` avoids every formula other than
  `z`.  The cut node satisfies `AvoidAllBut (atom 0)`: its two tails are
  `[atom 0]` and `[]`, so for every `c ≠ atom 0` both premises avoid `c`
  (`hardU_noCopy`, `hardV_noCopy`, `hardCut_avoidAllBut`).
* `relocStep_target_avoidAllBut` — **every relocation target inherits the
  discipline** (`RelocStep.noCopyAll` applied at the singleton component `[a]`).
* `exists_cutfree_avoidAllBut_of_settled` — **the cut-free endgame preserves the
  discipline**: a settled derivation obeying `AvoidAllBut z` has a cut-free
  same-conclusion descendant of no greater weight that still obeys it.  This is
  `cutfree_le_of_settled` with the discipline carried through every clause: a
  closed cut falls back to `Discharge.der` (all tails empty,
  `avoidAllBut_of_emptyTails`), a rebuilt cut lands on its own relocation target
  (whose discipline is transported), and every other rule re-fires with its
  original explicit tail.
* `no_cutfree_avoidAllBut_hardΔ` — **no cut-free derivation of the instance's
  conclusion obeys the discipline**: the root must be `→R` (the left context is
  empty, so no leaf and no left-principal rule applies) and such a root's
  explicit tail must be empty, because the discipline forbids both principals
  (`p → q`, `r → p`) in a tail while the conclusion's right context lacks
  `atom 0`; the immediate premise is then a singleton-atom sequent, which admits
  no rule at all (`no_der_of_singleton_atoms`).
* `hard_no_settled_reloc`, `hard_cutResidual` — **the cut node is a genuine
  residual**: its conclusion is not closed (`hard_not_closed`) and no relocation
  step reaches a settled target.
* `hard_cutfree_must_use_foreign_tail` — **every cut-free proof of the
  conclusion breaks the discipline**: it must carry an explicit tail containing
  a formula other than the cut atom.  This is the concrete form of the cut-free
  proof obstruction that the residual represents; the formal lower-bound
  corollary `10 ≤ weight s` on cut-free empty-tailed proofs is recorded in
  `stripe_six_exact` (it is vacuous, since the stronger statement excludes every
  cut-free proof with the discipline, and empty tails imply the discipline).
* `not_uniform_stripe_four` — **the unconditional `(2,2)` rung is refuted**: not
  every cut whose premise weights sum to at most four is settled.

### §6–§10. The below-the-root settlements

The device the family lacked: inspect the leaf under each shell and refit it
across the deletion of the cut formula.

* `atom_mem_cons_filter_of_ne`, `atom_mem_of_mem_cons_of_ne` — an atom witness
  survives the deletion of a non-atom formula from a right tail / right context.
* `leaf_rebuild_left_drop`, `leaf_rebuild_left_filter` — a weight-one leaf is
  rebuilt across the deletion of a cut formula that is neither an atom nor `⊥`,
  from a two-element left body `z :: a :: Γ` and from a filtered body
  `b :: Γv.filter (≠a)`.  Both return the rebuilt leaf with its `NoCopy`
  obligation discharged.
* `settled_of_left_sImpR`, `settled_of_left_sT` and the `of_rebuilt` variants
  (`settled_of_left_sImpR_of_rebuilt`, `settled_of_left_sT_of_rebuilt`,
  `settled_of_right_sImpR_of_rebuilt`, `settled_of_right_sT_of_rebuilt`) — the
  shell re-fires at the cut's conclusion and the reduct is packaged by
  `settled_of_reduct` (a lighter cut-free same-conclusion derivation with the
  discipline transported).
* `settled_of_left_sImpR`, `settled_of_left_sT`,
  `settled_of_obstructedFive_of_left_roots` — **if the cut formula is neither an
  atom nor an implication** (`⊥`, `□`, `O`), every member is settled (`D₁` is
  `GbMDLStripeFive.settled_of_pairTwoTwo_of_sD1_left`).
* `settled_of_right_sImpR`, `settled_of_right_sT`, `settled_of_right_sD1`,
  `settled_of_obstructedFive_of_imp` — **if the cut formula is an implication**,
  every member is settled.
* `settled_of_obstructedFive_of_bot`, `..._of_box`, `..._of_ob` — the three
  constructor assemblies.

### §11. The surviving shape, named exactly

`HardShape u v`: the cut formula is an atom, the left premise is `→R` at `a → y`
over `a ⊢ y, Δu` with `a` in the explicit tail and `y ≠ a`, the right premise is
`→R` at `z → a` over `z, a ⊢ a, Δv` with `z ≠ a`, and both conclusion contexts
miss `a`.  Both leaves' witnesses are the cut formula, so neither leaf refits
across its deletion:

* `hardShape_obstructedFive` — it is a sub-family of `ObstructedFive`;
* `hardShape_left_tail_obstructed` — the left `→R` cannot re-fire: the tail
  containment would force `a` into the conclusion's right context;
* `hardShape_right_body_obstructed` — the right `→R` cannot re-fire: the leaf
  cannot be refitted across the deletion of `a` (`no_congr_drop`);
* `hard_shape` — the residual instance of §1 inhabits it.

### §12. The atom case: everything outside `HardShape` is settled

`atom_case` — at an atom cut formula, every member is settled or has the
surviving shape.  The proof inspects each shell's leaf: a leaf whose witness is
not the cut formula is refitted (`hkeep_of_right_tail`, the explicit rebuilt
leaves), the shell re-fires, and only the double-`→R` configuration with both
witnesses equal to the cut formula survives.  The one double-witness
configuration that is still settled — `T`-left at `□a` over `a ⊢ a` against a
`→R`-right whose leaf witnesses `a` in the cut slot — is discharged by
`settled_of_sT_witness_a_sImpR_witness_a`: the reduct is `→R` at the right
principal over a `T` at `□a`, with the explicit tails exactly the original ones
(`Γu` and `Δv`), hence weight `3` and discipline transported.
`obstructedFive_settled_of_not_hardShape` is the contrapositive form.

### §13. The sixth rung, assembled

`stripe_six_exact` records: the classification `ObstructedFive → Settled ∨
HardShape` at atom cut formulas; `HardShape ⊆ ObstructedFive`; the surviving
shape inhabited by the weight-ten residual; the conclusion not closed; the
refutation of the unconditional `(2,2)` rung; and the cut-free proof obstruction
of the conclusion.

## What remains, exactly

Build-ordered.

1. **The settled/residual split inside `HardShape` is open.**  The family is not
   uniformly settleable — the instance is a kernel-checked residual — but no
   `HardShape` member is proved settled either.  The instance shows the
   obstruction is not tail redundancy: both tails are minimal (`[atom 0]` and
   `[]`) and no relocation exists.  Deciding the split needs either a
   reconstruction whose explicit tails are sub-contexts of the two tails
   (`Δu`, `Δv`) — none exists at the instance, by §4 — or a proof that *no*
   `HardShape` member is settled, which would pin the failure of the rung at the
   whole surviving shape.
2. **The unconditional rung is false for every `k ≥ 4`.**  The counterexample
   has premise weights `(2,2)`, sum `4`, so the hypothesis of
   `cutResidual_weight_ge_of_stripe` fails at `k = 4` and at every larger `k`.
   The theorem `cutResidual_weight_ge_eleven_of_not_obstructedFive` remains the
   correct unconditional floor on the complement; inside `ObstructedFive` the
   weight-ten boundary is attained by `hard_cutResidual`, so the rung's
   hypothesis (beyond `k = 3`) can never be discharged.
3. **The higher rows of the residual program are untouched.**  The rank step
   `GbMDLFullElim.ResidualCut` and the `→R` root-use rows of
   `GbMDLResidualRoot` are not affected: this module decides the *weight-two*
   boundary, not the rank-recursive splice.
4. **Higher stripes (`k ≥ 5`) are not attempted.**  The `(2,3)`, `(3,2)` and
   heavier pairs are outside this module; the surviving weight-ten shape is the
   only boundary it pins.

**Frontier sentence.**  The `(2,2)` redundancy-free family is exactly
`Settled ∪ HardShape` at atom cut formulas; `HardShape` contains the
weight-ten residual `hardCut`, so no unconditional stripe beyond `k = 3` holds,
and the remaining frontier is the settled/residual split inside `HardShape`.

## Build order

1. §0's `weight_ne_one_of_boxes_context`.
2. §1's instance (`hardΓ` … `hardCut`, weights, `hard_obstructedFive`,
   `hard_not_closed`).
3. §2's `AvoidAllBut`, `avoidAllBut_of_emptyTails`, the instance's `NoCopy`
   facts, `hardCut_avoidAllBut`, `relocStep_target_avoidAllBut`.
4. §3's `exists_cutfree_avoidAllBut_of_settled`.
5. §4's `mem_hardΔ_cases`, `not_mem_hardΓ`, `hardΔ_atom0_not_mem`,
   `no_der_of_singleton_atoms`, `no_cutfree_avoidAllBut_hardΔ`.
6. §5's `hard_no_settled_reloc`, `hard_cutResidual`, `not_uniform_stripe_four`,
   `hard_cutfree_must_use_foreign_tail`.
7. §6's root matrix, then §7's refit primitives, then §8's left settlements,
   then §9's right settlements, then §10's constructor assemblies.
8. §11's `HardShape` and its shape facts, then `hard_shape`.
9. §12's `hkeep_of_right_tail`, the `of_rebuilt` settlements,
   `leaf_rebuild_left_filter_mem_delta`, `bot_mem_of_mem_cons_cons`,
   `settled_of_sT_witness_a_sImpR_witness_a`, `atom_case`,
   `obstructedFive_settled_of_not_hardShape`.
10. §13's `stripe_six_exact`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile
(`#print axioms`, probe concatenated and deleted): every declaration uses only a
subset of `[propext, Quot.sound, Classical.choice]`; the shape pins
`hardShape_left_tail_obstructed`, `hardShape_right_body_obstructed`,
`hard_shape`, `hkeep_of_right_tail`, `bot_mem_of_mem_cons_cons` and the atom
filter lemmas use no `Classical.choice`, and the instance's structural facts use
only `propext`/`Quot.sound`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLStripeSix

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
open Scripture.Vedic.GbMDLStripeFive

/-! ## 0. The `(2,2)` premises never start with rule `4`

A weight-one derivation is a leaf, but every leaf of a `4`-node's premise carries
its witness from a context of boxed formulas, where neither an atom nor `⊥` can
live.  So the `4` disjunct of `weight_two_cases` is empty, and the two premises
of an `ObstructedFive` pair are `→R`, `T` or `D₁` over a leaf. -/

/-- A derivation of `Γ₁ ⊢ [b]` over a boxed tail `Γ₁ ⊆ Γ^□` never weighs one:
the only weight-one derivations are `ax` and `botL`, and neither has an atom nor
`⊥` available in `Γ^□`. -/
theorem weight_ne_one_of_boxes_context {Γ Γ₁ : List Formula} {b : Formula}
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) (s : SDer true Γ₁ [b]) : weight s ≠ 1 := by
  intro hw
  rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
  · have hmem : Formula.atom p ∈ boxes Γ := hsub _ hp
    rw [mem_boxes] at hmem
    exact absurd hmem.2 (by simp [isBoxB])
  · have hmem : Formula.bot ∈ boxes Γ := hsub _ hb
    rw [mem_boxes] at hmem
    exact absurd hmem.2 (by simp [isBoxB])

/-! ## 1. The hard instance: two `→R` premises whose leaves witness the cut
formula

The instance is `Γ = []`, `Δ = [p → q, r → p]`, cut formula `p`.  Its left
premise is `→R` at `p → q` over the initial sequent `p ⊢ q, p` (the witness `p`
sits in the explicit tail), its right premise is `→R` at `r → p` over
`r, p ⊢ p` (the witness `p` sits in the premise's left body).  Neither leaf can
be refitted across the drop of `p`, and the conclusion's only cut-free proofs use
a tail carrying `p → q` or `r → p`. -/

/-- The instance's left context. -/
abbrev hardΓ : List Formula := []

/-- The instance's right context: two implications between atoms, hence
implication-only and atom-free. -/
abbrev hardΔ : List Formula :=
  [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.imp (Formula.atom 2) (Formula.atom 0)]

/-- The instance's cut formula. -/
abbrev hardA : Formula := Formula.atom 0

/-- The left premise's principal is `atom 0 → atom 1`. -/
abbrev hardU_hm : Formula.imp (Formula.atom 0) (Formula.atom 1) ∈ hardA :: hardΔ := by
  simp [hardA, hardΔ]

/-- The left premise's explicit tail is `[atom 0]`: the cut formula itself. -/
abbrev hardU_hsub : ∀ z ∈ [hardA], z ∈ hardA :: hardΔ := by
  intro z hz
  simp only [List.mem_singleton] at hz
  subst hz
  exact List.mem_cons_self

/-- The left premise's leaf: `atom 0 ⊢ atom 1, atom 0`. -/
abbrev hardU_su : SDer true (Formula.atom 0 :: hardΓ) (Formula.atom 1 :: [hardA]) :=
  .ax (p := 0) (Γ := Formula.atom 0 :: hardΓ) (Δ := Formula.atom 1 :: [hardA])
    (by simp [hardΓ]) (by simp [hardA])

/-- The left premise `Γ ⊢ p, Δ`: `→R` at `p → q` over the leaf. -/
abbrev hardU : SDer true hardΓ (hardA :: hardΔ) :=
  .sImpR (x := Formula.atom 0) (y := Formula.atom 1) (Δ := hardA :: hardΔ)
    (Δ₁ := [hardA]) hardU_hm hardU_hsub hardU_su

/-- The right premise's principal is `atom 2 → atom 0`. -/
abbrev hardV_hm : Formula.imp (Formula.atom 2) (Formula.atom 0) ∈ hardΔ := by
  simp [hardΔ]

/-- The right premise's explicit tail is empty. -/
abbrev hardV_hsub : ∀ z ∈ ([] : List Formula), z ∈ hardΔ := by
  intro z hz
  simp at hz

/-- The right premise's leaf: `atom 2, atom 0 ⊢ atom 0`. -/
abbrev hardV_sv : SDer true (Formula.atom 2 :: hardA :: hardΓ) (Formula.atom 0 :: []) :=
  .ax (p := 0) (Γ := Formula.atom 2 :: hardA :: hardΓ) (Δ := [hardA])
    (by simp [hardA, hardΓ]) (by simp [hardA])

/-- The right premise `p, Γ ⊢ Δ`: `→R` at `r → p` over the leaf. -/
abbrev hardV : SDer true (hardA :: hardΓ) hardΔ :=
  .sImpR (x := Formula.atom 2) (y := Formula.atom 0) (Δ := hardΔ) (Δ₁ := ([] : List Formula))
    hardV_hm hardV_hsub hardV_sv

/-- The cut node of the instance. -/
abbrev hardCut : SDer true hardΓ hardΔ := SDer.sCut rfl hardU hardV

theorem hardU_weight : weight hardU = 2 := by
  simp [hardU, hardU_su, weight]

theorem hardV_weight : weight hardV = 2 := by
  simp [hardV, hardV_sv, weight]

theorem hard_a_not_mem_left : hardA ∉ hardΓ := by simp [hardA, hardΓ]

theorem hard_a_not_mem_right : hardA ∉ hardΔ := by simp [hardA, hardΔ]

/-- **The hard instance is an `ObstructedFive` member**: both premises weigh two
and the cut formula occurs in neither conclusion context. -/
theorem hard_obstructedFive : ObstructedFive hardU hardV :=
  .pairTwoTwo hardU hardV hardU_weight hardV_weight hard_a_not_mem_left hard_a_not_mem_right

theorem hardCut_weight : weight hardCut = 10 := by
  rw [hardCut, weight_sCut, hardU_weight, hardV_weight]

/-- The instance's conclusion is not closed: `Γ = []`, so no `Discharge`
constructor applies. -/
theorem hard_not_closed : ¬ Nonempty (Discharge true hardΓ hardΔ) := by
  rintro ⟨d⟩
  cases d with
  | ax hp hq => simp [hardΓ] at hp
  | botL hb => simp [hardΓ] at hb
  | d1bot h => simp [hardΓ] at h
  | tbot h => simp [hardΓ] at h
  | monbot h1 h2 => simp [hardΓ] at h1
  | d2bot h1 h2 => simp [hardΓ] at h1

/-! ## 2. The saturation discipline of the instance: every formula except the
cut atom must be avoided

`NoCopy c (cut)` holds for the instance exactly when `c ≠ atom 0`: the two
explicit tails are `[atom 0]` and `[]`.  So every relocation target must avoid
*every* formula other than `atom 0` in all of its explicit tails. -/

/-- `AvoidAllBut z t`: every explicit tail of `t` avoids every formula other
than `z`.  This is the exact saturation discipline the hard instance's cut node
imposes on any relocation target. -/
def AvoidAllBut {c : Bool} {Γ Δ : List Formula} (z : Formula) (t : SDer c Γ Δ) : Prop :=
  ∀ a : Formula, a ≠ z → NoCopy a t

theorem avoidAllBut_of_emptyTails {z : Formula} {c : Bool} :
    ∀ {Γ Δ : List Formula} (t : SDer c Γ Δ), EmptyTails t → AvoidAllBut z t := by
  intro Γ Δ t h a _
  exact emptyTails_noCopyAll (S := [a]) t h a (List.mem_singleton_self a)

theorem hardU_noCopy {a : Formula} (ha : a ≠ Formula.atom 0) : NoCopy a hardU := by
  rw [hardU, noCopy_sImpR_iff]
  exact ⟨by simpa [hardA] using ha, noCopy_ax.mpr trivial⟩

theorem hardV_noCopy (a : Formula) : NoCopy a hardV := by
  rw [hardV, noCopy_sImpR_iff]
  exact ⟨by simp, noCopy_ax.mpr trivial⟩

/-- **The instance's cut node avoids every formula except its cut atom.** -/
theorem hardCut_avoidAllBut : AvoidAllBut (Formula.atom 0) hardCut := by
  intro a ha
  rw [hardCut, noCopy_sCut_iff]
  exact ⟨hardU_noCopy ha, hardV_noCopy a⟩

/-- **Every relocation target of the instance obeys the same discipline**: a
`RelocStep`'s `noCopyAll` transports the cut node's avoidance to its target, so
the target avoids every formula but `atom 0`. -/
theorem relocStep_target_avoidAllBut {R : RelocStep hardCut} :
    AvoidAllBut (Formula.atom 0) R.der := by
  intro a ha
  have hall : NoCopyAll [a] hardCut := by
    intro c hc
    rw [List.mem_singleton] at hc
    subst c
    exact hardCut_avoidAllBut a ha
  exact R.noCopyAll [a] hall a (List.mem_singleton_self a)

/-! ## 3. Settled derivations preserve the discipline, cut-free

`Settled`'s cut-free endgame (`GbMDLOpenCut.cutfree_le_of_settled`) re-fires every
rule with the *same* explicit tail and replaces a closed cut by a `Discharge`
(all of whose tails are empty) and a rebuilt cut by the cut's own relocation
target (whose discipline is transported).  Hence a settled derivation that obeys
the discipline has a cut-free same-conclusion descendant that still obeys it. -/

/-- **A `Settled` derivation obeying `AvoidAllBut z` has a cut-free same-
conclusion descendant of no greater weight that obeys it too.**  This is
`cutfree_le_of_settled` with the discipline carried along. -/
theorem exists_cutfree_avoidAllBut_of_settled {z : Formula} {Γ Δ : List Formula}
    {t : SDer true Γ Δ} (hs : Settled t) (hav : AvoidAllBut z t) :
    ∃ s : SDer true Γ Δ, cutCount s = 0 ∧ AvoidAllBut z s ∧ weight s ≤ weight t := by
  revert hav
  induction hs with
  | ax hp hq =>
      intro _
      exact ⟨.ax hp hq, rfl, fun a _ => noCopy_ax.mpr trivial, by simp [weight]⟩
  | botL hb =>
      intro _
      exact ⟨.botL hb, rfl, fun a _ => noCopy_botL.mpr trivial, by simp [weight]⟩
  | sImpL hm hsub f1 f2 ih1 ih2 =>
      intro hav
      obtain ⟨s1, hc1, ha1, hw1⟩ := ih1 (fun a hane => ((noCopy_sImpL_iff).mp (hav a hane)).2.1)
      obtain ⟨s2, hc2, ha2, hw2⟩ := ih2 (fun a hane => ((noCopy_sImpL_iff).mp (hav a hane)).2.2)
      refine ⟨.sImpL hm hsub s1 s2, by simp [hc1, hc2], fun a hane => ?_, ?_⟩
      · rw [noCopy_sImpL_iff]
        exact ⟨((noCopy_sImpL_iff).mp (hav a hane)).1, ha1 a hane, ha2 a hane⟩
      · simp only [weight, cutCount_sImpL, ssize_sImpL] at hw1 hw2 ⊢
        omega
  | sImpR hm hsub f ih =>
      intro hav
      obtain ⟨s, hc, ha, hw⟩ := ih (fun a hane => ((noCopy_sImpR_iff).mp (hav a hane)).2)
      refine ⟨.sImpR hm hsub s, by simp [hc], fun a hane => ?_, ?_⟩
      · rw [noCopy_sImpR_iff]
        exact ⟨((noCopy_sImpR_iff).mp (hav a hane)).1, ha a hane⟩
      · simp only [weight, cutCount_sImpR, ssize_sImpR] at hw ⊢
        omega
  | sFour hm hsub f ih =>
      intro hav
      obtain ⟨s, hc, ha, hw⟩ := ih (fun a hane => ((noCopy_sFour_iff).mp (hav a hane)).2)
      refine ⟨.sFour hm hsub s, by simp [hc], fun a hane => ?_, ?_⟩
      · rw [noCopy_sFour_iff]
        exact ⟨((noCopy_sFour_iff).mp (hav a hane)).1, ha a hane⟩
      · simp only [weight, cutCount_sFour, ssize_sFour] at hw ⊢
        omega
  | sT hm hsub f ih =>
      intro hav
      obtain ⟨s, hc, ha, hw⟩ := ih (fun a hane => ((noCopy_sT_iff).mp (hav a hane)).2)
      refine ⟨.sT hm hsub s, by simp [hc], fun a hane => ?_, ?_⟩
      · rw [noCopy_sT_iff]
        exact ⟨((noCopy_sT_iff).mp (hav a hane)).1, ha a hane⟩
      · simp only [weight, cutCount_sT, ssize_sT] at hw ⊢
        omega
  | sMon h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      intro hav
      obtain ⟨s1, hc1, ha1, hw1⟩ := ih1 (fun a hane => ((noCopy_sMon_iff).mp (hav a hane)).2.1)
      obtain ⟨s2, hc2, ha2, hw2⟩ := ih2 (fun a hane => ((noCopy_sMon_iff).mp (hav a hane)).2.2.1)
      obtain ⟨s3, hc3, ha3, hw3⟩ := ih3 (fun a hane => ((noCopy_sMon_iff).mp (hav a hane)).2.2.2)
      refine ⟨.sMon h1 h2 hsub s1 s2 s3, by simp [hc1, hc2, hc3], fun a hane => ?_, ?_⟩
      · rw [noCopy_sMon_iff]
        exact ⟨((noCopy_sMon_iff).mp (hav a hane)).1, ha1 a hane, ha2 a hane, ha3 a hane⟩
      · simp only [weight, cutCount_sMon, ssize_sMon] at hw1 hw2 hw3 ⊢
        omega
  | sD1 h1 hsub f ih =>
      intro hav
      obtain ⟨s, hc, ha, hw⟩ := ih (fun a hane => ((noCopy_sD1_iff).mp (hav a hane)).2)
      refine ⟨.sD1 h1 hsub s, by simp [hc], fun a hane => ?_, ?_⟩
      · rw [noCopy_sD1_iff]
        exact ⟨((noCopy_sD1_iff).mp (hav a hane)).1, ha a hane⟩
      · simp only [weight, cutCount_sD1, ssize_sD1] at hw ⊢
        omega
  | sD2 h1 h2 hsub f1 f2 f3 ih1 ih2 ih3 =>
      intro hav
      obtain ⟨s1, hc1, ha1, hw1⟩ := ih1 (fun a hane => ((noCopy_sD2_iff).mp (hav a hane)).2.1)
      obtain ⟨s2, hc2, ha2, hw2⟩ := ih2 (fun a hane => ((noCopy_sD2_iff).mp (hav a hane)).2.2.1)
      obtain ⟨s3, hc3, ha3, hw3⟩ := ih3 (fun a hane => ((noCopy_sD2_iff).mp (hav a hane)).2.2.2)
      refine ⟨.sD2 h1 h2 hsub s1 s2 s3, by simp [hc1, hc2, hc3], fun a hane => ?_, ?_⟩
      · rw [noCopy_sD2_iff]
        exact ⟨((noCopy_sD2_iff).mp (hav a hane)).1, ha1 a hane, ha2 a hane, ha3 a hane⟩
      · simp only [weight, cutCount_sD2, ssize_sD2] at hw1 hw2 hw3 ⊢
        omega
  | sCut_closed hc d u v =>
      intro _
      refine ⟨d.der, cutCount_discharge d, avoidAllBut_of_emptyTails d.der (emptyTails_discharge d), ?_⟩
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
      intro hav
      have havR : AvoidAllBut z R.der := by
        intro a hane
        have hall : NoCopyAll [a] (SDer.sCut hc u v) := by
          intro c hc'
          rw [List.mem_singleton] at hc'
          subst c
          exact hav a hane
        exact R.noCopyAll [a] hall a (List.mem_singleton_self a)
      obtain ⟨s, hc', ha', hw⟩ := ih havR
      exact ⟨s, hc', ha', by have := R.weight_lt; omega⟩

/-! ## 4. No cut-free proof of the instance's conclusion obeys the discipline

The conclusion `[] ⊢ [p → q, r → p]` forces a root `→R` (no leaf can conclude
it: the left context is empty), hence its explicit tail is empty and its premise
is `[p] ⊢ [q]` or `[r] ⊢ [p]`, where both contexts are single atoms: every rule
of the calculus fails on such a sequent. -/

/-- Membership in the instance's right context. -/
theorem mem_hardΔ_cases {z : Formula} (h : z ∈ hardΔ) :
    z = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
      z = Formula.imp (Formula.atom 2) (Formula.atom 0) := by
  simpa [hardΔ] using h

/-- The instance's left context is empty. -/
theorem not_mem_hardΓ {z : Formula} (h : z ∈ hardΓ) : False := by
  simp [hardΓ] at h

theorem hardΔ_atom0_not_mem : Formula.atom 0 ∉ hardΔ := by
  intro h
  rcases mem_hardΔ_cases h with h | h <;> cases h

/-- No derivation concludes a sequent whose two contexts are single distinct
atoms.  Every rule needs a principal in a one-formula context (impossible), and
the cut rule is excluded by cut-freeness. -/
theorem no_der_of_singleton_atoms {n m : Nat} (hne : Formula.atom n ≠ Formula.atom m)
    (s0 : SDer true [Formula.atom n] [Formula.atom m]) (hcut : cutCount s0 = 0) : False := by
  cases s0 with
  | ax hp hq =>
      rw [List.mem_singleton] at hp hq
      exact hne (hp.symm.trans hq)
  | botL hb => rw [List.mem_singleton] at hb; cases hb
  | sImpL hm hsub s1 s2 => rw [List.mem_singleton] at hm; cases hm
  | sImpR hm hsub s0 => rw [List.mem_singleton] at hm; cases hm
  | sFour hm hsub s0 => rw [List.mem_singleton] at hm; cases hm
  | sT hm hsub s0 => rw [List.mem_singleton] at hm; cases hm
  | sMon h1 h2 hsub s1 s2 s3 => rw [List.mem_singleton] at h1; cases h1
  | sD1 h1 hsub s0 => rw [List.mem_singleton] at h1; cases h1
  | sD2 h1 h2 hsub s1 s2 s3 => rw [List.mem_singleton] at h1; cases h1
  | sCut hc u v => rw [cutCount_sCut] at hcut; omega

/-- **No cut-free derivation of `[] ⊢ [p → q, r → p]` avoids every formula but
`p` in its explicit tails.**  The root is `→R` (the left context is empty), its
tail must be empty because the discipline forbids both principals in a tail and
the right context lacks `p`, and the immediate premise is a singleton-atom
sequent, where no rule applies. -/
theorem no_cutfree_avoidAllBut_hardΔ :
    ¬ ∃ s : SDer true hardΓ hardΔ, cutCount s = 0 ∧ AvoidAllBut (Formula.atom 0) s := by
  rintro ⟨s, hcut, hav⟩
  cases s with
  | ax hp hq => simp [hardΓ] at hp
  | botL hb => simp [hardΓ] at hb
  | sImpL hm hsub s1 s2 => simp [hardΓ] at hm
  | sT hm hsub s0 => simp [hardΓ] at hm
  | sMon h1 h2 hsub s1 s2 s3 => simp [hardΓ] at h1
  | sD1 h1 hsub s0 => simp [hardΓ] at h1
  | sD2 h1 h2 hsub s1 s2 s3 => simp [hardΓ] at h1
  | sFour hm hsub s0 =>
      rcases mem_hardΔ_cases hm with h | h
      · cases h
      · cases h
  | sCut hc u v => rw [cutCount_sCut] at hcut; omega
  | sImpR hm hsub s0 =>
      rename_i Δ₁ x y
      have hnil : Δ₁ = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro c hc
        have hmem : c ∈ hardΔ := hsub c hc
        have hcne : c ≠ Formula.atom 0 := by
          intro he
          subst he
          exact hardΔ_atom0_not_mem hmem
        exact ((noCopy_sImpR_iff (a := c) (hm := hm) (hsub := hsub) (s := s0)).mp
          (hav c hcne)).1 hc
      cases hnil
      rcases mem_hardΔ_cases hm with hxy | hxy
      · cases hxy
        exact no_der_of_singleton_atoms (by decide) s0 hcut
      · cases hxy
        exact no_der_of_singleton_atoms (by decide) s0 hcut

/-! ## 5. The instance is a residual: no relocation target is settled -/

/-- **No relocation target of the instance is settled.**  A target inherits the
discipline `AvoidAllBut (atom 0)` from the cut node, and a settled derivation
with that discipline would have a cut-free descendant with it, which §4 rules
out. -/
theorem hard_no_settled_reloc (R : RelocStep hardCut) : ¬ Settled R.der := by
  intro hs
  obtain ⟨s, hcut, hav, _⟩ := exists_cutfree_avoidAllBut_of_settled hs (relocStep_target_avoidAllBut (R := R))
  exact no_cutfree_avoidAllBut_hardΔ ⟨s, hcut, hav⟩

/-- **The hard instance's cut node is a residual**: its conclusion is not closed
and no relocation step reaches a settled target. -/
theorem hard_cutResidual : CutResidual rfl hardU hardV :=
  ⟨hard_not_closed, fun R => hard_no_settled_reloc R⟩

/-- The residual sits at weight ten, the floor of the residual scale. -/
theorem hard_cutResidual_weight : weight (SDer.sCut rfl hardU hardV) = 10 :=
  hardCut_weight

/-- **The unconditional `(2,2)` rung is refuted**: not every cut whose premise
weights sum to at most four is settled — the hard instance's premises weigh two
each and its node is a residual.  Consequently the `k = 4` instance of
`GbMDLCutStripe.cutResidual_weight_ge_of_stripe` cannot hold. -/
theorem not_uniform_stripe_four :
    ¬ (∀ {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
        (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ),
        weight u + weight v ≤ 4 → Settled (SDer.sCut hc u v)) := by
  intro H
  exact hard_cutResidual.not_settled
    (H rfl hardU hardV (by rw [hardU_weight, hardV_weight]; omega))

/-- **Every cut-free proof of the instance's conclusion breaks the saturation
discipline**: it must use an explicit tail containing a formula other than the
cut atom `p`.  Equivalently, no cut-free derivation is a same-conclusion
relocation target for the instance's cut node. -/
theorem hard_cutfree_must_use_foreign_tail :
    ∀ s : SDer true hardΓ hardΔ, cutCount s = 0 →
      ∃ a : Formula, a ≠ Formula.atom 0 ∧ ¬ NoCopy a s := by
  intro s hcut
  apply Classical.byContradiction
  intro h
  exact no_cutfree_avoidAllBut_hardΔ
    ⟨s, hcut, fun a ha => Classical.byContradiction fun hn => h ⟨a, ha, hn⟩⟩

/-! ## 6. The root matrix: no premise of the family starts with rule `4`

Both premises of an `ObstructedFive` pair are unary over a leaf, and `4` is
impossible: its premise lives over a boxed context, where neither an atom nor
`⊥` (the only leaf witnesses) can occur.  So the left premise is `→R`, `T` or
`D₁`, and so is the right premise. -/

/-- **The left premise's root.** -/
theorem obstructedFive_left_root {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (h : ObstructedFive u v) :
    (∃ (Δ₁ : List Formula) (x y : Formula) (hm : Formula.imp x y ∈ a :: Δ)
        (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ) (s : SDer true (x :: Γ) (y :: Δ₁)),
        weight s = 1 ∧ u = SDer.sImpR hm hsub s) ∨
      (∃ (Γ₁ : List Formula) (b : Formula) (hm : Formula.box b ∈ Γ)
        (hsub : ∀ z ∈ Γ₁, z ∈ Γ) (s : SDer true (b :: Γ₁) (a :: Δ)),
        weight s = 1 ∧ u = SDer.sT hm hsub s) ∨
      (∃ (Γ₁ : List Formula) (φ ψ : Formula) (h1 : Formula.ob φ ψ ∈ Γ)
        (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) (s : SDer true (φ :: Γ₁) []),
        weight s = 1 ∧ u = SDer.sD1 (Δ := a :: Δ) h1 hsub s) := by
  have hu : weight u = 2 := (obstructedFive_weights h).1
  rcases weight_two_cases u hu with
    ⟨Γ₀, Δ₁, x, y, hm, hsub, s, hs, rfl⟩ | ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩ |
      ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩ | ⟨Γ₁, φ, ψ, h1, hsub, s, hs, rfl⟩
  · exact Or.inl ⟨Δ₁, x, y, hm, hsub, s, hs, rfl⟩
  · exact absurd hs (weight_ne_one_of_boxes_context hsub s)
  · exact Or.inr (Or.inl ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩)
  · exact Or.inr (Or.inr ⟨Γ₁, φ, ψ, h1, hsub, s, hs, rfl⟩)

/-- **The right premise's root.** -/
theorem obstructedFive_right_root {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (h : ObstructedFive u v) :
    (∃ (Δ₁ : List Formula) (z w : Formula) (hm : Formula.imp z w ∈ Δ)
        (hsub : ∀ c ∈ Δ₁, c ∈ Δ) (s : SDer true (z :: a :: Γ) (w :: Δ₁)),
        weight s = 1 ∧ v = SDer.sImpR hm hsub s) ∨
      (∃ (Γ₁ : List Formula) (b : Formula) (hm : Formula.box b ∈ a :: Γ)
        (hsub : ∀ c ∈ Γ₁, c ∈ a :: Γ) (s : SDer true (b :: Γ₁) Δ),
        weight s = 1 ∧ v = SDer.sT hm hsub s) ∨
      (∃ (Γ₁ : List Formula) (φ ψ : Formula) (h1 : Formula.ob φ ψ ∈ a :: Γ)
        (hsub : ∀ c ∈ Γ₁, c ∈ boxes (a :: Γ)) (s : SDer true (φ :: Γ₁) []),
        weight s = 1 ∧ v = SDer.sD1 (Δ := Δ) h1 hsub s) := by
  have hv : weight v = 2 := (obstructedFive_weights h).2
  rcases weight_two_cases v hv with
    ⟨Γ₀, Δ₁, z, w, hm, hsub, s, hs, rfl⟩ | ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩ |
      ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩ | ⟨Γ₁, φ, ψ, h1, hsub, s, hs, rfl⟩
  · exact Or.inl ⟨Δ₁, z, w, hm, hsub, s, hs, rfl⟩
  · exact absurd hs (weight_ne_one_of_boxes_context hsub s)
  · exact Or.inr (Or.inl ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩)
  · exact Or.inr (Or.inr ⟨Γ₁, φ, ψ, h1, hsub, s, hs, rfl⟩)

/-! ## 7. The leaf's witness and the cut formula: the two refit primitives

The below-the-root device inspects the leaf under each shell.  A leaf is `ax`
(one atom witness on each side) or `botL` (a `⊥` witness on the left); refitting
it across the deletion of the cut formula `a` succeeds exactly when the witness
is not `a`. -/

/-- An atom witness survives the deletion of a non-atom head from a right tail. -/
theorem atom_mem_cons_filter_of_ne {a : Formula} {Δu : List Formula} {y : Formula}
    (haAtom : ∀ p, a ≠ Formula.atom p) :
    ∀ p, Formula.atom p ∈ y :: Δu →
      Formula.atom p ∈ y :: Δu.filter (fun c => c != a) := by
  intro p hp
  rcases List.mem_cons.mp hp with h | h
  · rw [← h]; exact List.mem_cons_self
  · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, ?_⟩)
    rw [bne_iff_ne]
    intro he
    exact haAtom p he.symm

/-- An atom witness survives the deletion of a non-atom head from a right
context. -/
theorem atom_mem_of_mem_cons_of_ne {a : Formula} {Δ : List Formula}
    (haAtom : ∀ p, a ≠ Formula.atom p) :
    ∀ p, Formula.atom p ∈ a :: Δ → Formula.atom p ∈ Δ := by
  intro p hp
  exact GbMDLStripeFour.mem_of_mem_cons_of_ne hp (fun he => haAtom p he.symm)

/-- **Left refit of a leaf across the deletion of the cut formula** from a
two-element left context `z :: a :: Γ`: succeeds whenever the cut formula is
neither an atom nor `⊥`, i.e. never is a leaf witness. -/
theorem leaf_rebuild_left_drop {Γ Ψ : List Formula} {z a : Formula}
    (s : SDer true (z :: a :: Γ) Ψ) (hs : weight s ≤ 1)
    (haAtom : ∀ p, a ≠ Formula.atom p) (haBot : a ≠ Formula.bot) :
    ∃ s' : SDer true (z :: Γ) Ψ, weight s' ≤ weight s ∧ ∀ c, NoCopy c s' := by
  rcases eq_ax_or_botL_of_weight_le_one s hs with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
  · have hp' : Formula.atom p ∈ z :: Γ := by
      rcases List.mem_cons.mp hp with h | h
      · rw [← h]; exact List.mem_cons_self
      · rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm (haAtom p)
        · exact List.mem_cons_of_mem _ h'
    exact ⟨SDer.ax hp' hq, by simp [weight], fun c => noCopy_ax.mpr trivial⟩
  · have hb' : Formula.bot ∈ z :: Γ := by
      rcases List.mem_cons.mp hb with h | h
      · rw [← h]; exact List.mem_cons_self
      · rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm haBot
        · exact List.mem_cons_of_mem _ h'
    exact ⟨SDer.botL hb', by simp [weight], fun c => noCopy_botL.mpr trivial⟩

/-- **Left refit of a leaf across the deletion of the cut formula** from the
body of a left context `b :: Γv`: succeeds whenever the cut formula is neither
an atom nor `⊥`. -/
theorem leaf_rebuild_left_filter {b a : Formula} {Γv : List Formula} {Δ : List Formula}
    (s : SDer true (b :: Γv) Δ) (hs : weight s ≤ 1)
    (haAtom : ∀ p, a ≠ Formula.atom p) (haBot : a ≠ Formula.bot) :
    ∃ s' : SDer true (b :: Γv.filter (fun c => c != a)) Δ,
      weight s' ≤ weight s ∧ ∀ c, NoCopy c s' := by
  rcases eq_ax_or_botL_of_weight_le_one s hs with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
  · have hp' : Formula.atom p ∈ b :: Γv.filter (fun c => c != a) := by
      rcases List.mem_cons.mp hp with h | h
      · rw [← h]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, ?_⟩)
        rw [bne_iff_ne]
        intro he
        exact haAtom p he.symm
    exact ⟨SDer.ax hp' hq, by simp [weight], fun c => noCopy_ax.mpr trivial⟩
  · have hb' : Formula.bot ∈ b :: Γv.filter (fun c => c != a) := by
      rcases List.mem_cons.mp hb with h | h
      · rw [← h]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, ?_⟩)
        rw [bne_iff_ne]
        intro he
        exact haBot he.symm
    exact ⟨SDer.botL hb', by simp [weight], fun c => noCopy_botL.mpr trivial⟩

/-! ## 8. The left-premise settlements: `→R`, `T`, `D₁` re-fire at the cut's
conclusion

Each premise is a shell over a leaf; the shell re-fires at `Γ ⊢ Δ` and the leaf is
refitted across the deletion of the cut formula. -/

/-- **The `→R`-left settlement.**  The principal is not the cut formula, so it
lies in `Δ`; the leaf is refitted to the filtered tail. -/
theorem settled_of_left_sImpR {Γ Δ : List Formula} {a x y : Formula}
    {Δu : List Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ c ∈ Δu, c ∈ a :: Δ} {s : SDer true (x :: Γ) (y :: Δu)}
    {v : SDer true (a :: Γ) Δ}
    (hne : Formula.imp x y ≠ a) (hs : weight s ≤ 1)
    (hkeep : ∀ p, Formula.atom p ∈ y :: Δu →
      Formula.atom p ∈ y :: Δu.filter (fun c => c != a)) :
    Settled (SDer.sCut rfl (SDer.sImpR hm hsub s) v) := by
  obtain ⟨s', hw', hn', hc'⟩ := leaf_refit s hs hkeep
  have hm' : Formula.imp x y ∈ Δ := GbMDLStripeFour.mem_of_mem_cons_of_ne hm hne
  have hsub' : ∀ c ∈ Δu.filter (fun c => c != a), c ∈ Δ := by
    intro c hc
    have h1 : c ∈ Δu := (List.mem_filter.mp hc).1
    have h2 : c ≠ a := by
      have h3 := (List.mem_filter.mp hc).2
      rwa [bne_iff_ne] at h3
    exact GbMDLStripeFour.mem_of_mem_cons_of_ne (hsub c h1) h2
  have hcut : cutCount (SDer.sImpR hm' hsub' s') = 0 := by
    rw [cutCount_sImpR]; exact hc'
  refine Settled.sCut_rebuilt rfl (SDer.sImpR hm hsub s) v
    ⟨.sImpR hm' hsub' s', ?_, ?_, ?_⟩ (settled_of_cutfree _ hcut)
  · rw [weight_sCut, weight_sImpR, weight_sImpR]
    have hv := weight_ge_one v
    omega
  · intro _; exact satCl_of_cutfree _ hcut
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sImpR_iff] at h1 ⊢
    refine ⟨?_, hn' c⟩
    intro hc'
    exact h1.1.1 (List.mem_filter.mp hc').1

/-- **The `T`-left settlement.**  `T` never reads the cut formula on the right,
so the leaf is refitted at `Δ`. -/
theorem settled_of_left_sT {Γ Δ : List Formula} {a b : Formula}
    {Γu : List Formula} {hm : Formula.box b ∈ Γ} {hsub : ∀ c ∈ Γu, c ∈ Γ}
    {s : SDer true (b :: Γu) (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hs : weight s ≤ 1) (haAtom : ∀ p, a ≠ Formula.atom p) :
    Settled (SDer.sCut rfl (SDer.sT hm hsub s) v) := by
  obtain ⟨s', hw', hn', hc'⟩ :=
    leaf_refit s hs (atom_mem_of_mem_cons_of_ne haAtom)
  have hcut : cutCount (SDer.sT hm hsub s') = 0 := by
    rw [cutCount_sT]; exact hc'
  refine Settled.sCut_rebuilt rfl (SDer.sT hm hsub s) v
    ⟨.sT hm hsub s', ?_, ?_, ?_⟩ (settled_of_cutfree _ hcut)
  · rw [weight_sCut, weight_sT, weight_sT]
    have hv := weight_ge_one v
    omega
  · intro _; exact satCl_of_cutfree _ hcut
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sT_iff] at h1 ⊢
    exact ⟨h1.1.1, hn' c⟩

/-- **The left-root assembly**: if the cut formula is neither an atom nor an
implication, every `ObstructedFive` member at it is settled.  (`D₁` is the
`GbMDLStripeFive` settlement; `→R` and `T` are §8.) -/
theorem settled_of_obstructedFive_of_left_roots {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (h : ObstructedFive u v)
    (haAtom : ∀ p, a ≠ Formula.atom p) (haImp : ∀ x y, a ≠ Formula.imp x y) :
    Settled (SDer.sCut rfl u v) := by
  obtain ⟨hu2, hv2, -, -⟩ := obstructedFive_iff.mp h
  rcases obstructedFive_left_root h with
    ⟨Δ₁, x, y, hm, hsub, s, hs, rfl⟩ | ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩ |
      ⟨Γ₁, φ, ψ, h1, hsub, s, hs, rfl⟩
  · exact settled_of_left_sImpR (hne := fun he => haImp x y he.symm) (hs := by omega)
      (atom_mem_cons_filter_of_ne haAtom)
  · exact settled_of_left_sT (hs := by omega) haAtom
  · exact settled_of_pairTwoTwo_of_sD1_left hu2 hv2

/-! ## 9. The right-premise settlements for an implication cut formula

If `a = x → y`, then `a` is none of `⊥`, an atom, a box, or an `ob`, so every leaf
witness differs from it and every shell re-fires at `Γ ⊢ Δ`. -/

/-- **The `→R`-right settlement**: refit the leaf across the deletion of the cut
formula from the premise's left body. -/
theorem settled_of_right_sImpR {Γ Δ : List Formula} {a z w : Formula}
    {Δv : List Formula} {hm : Formula.imp z w ∈ Δ}
    {hsub : ∀ c ∈ Δv, c ∈ Δ} {s : SDer true (z :: a :: Γ) (w :: Δv)}
    {u : SDer true Γ (a :: Δ)}
    (hs : weight s ≤ 1) (haAtom : ∀ p, a ≠ Formula.atom p) (haBot : a ≠ Formula.bot) :
    Settled (SDer.sCut rfl u (SDer.sImpR hm hsub s)) := by
  obtain ⟨s', hw, hn⟩ := leaf_rebuild_left_drop s hs haAtom haBot
  have hcut : cutCount (SDer.sImpR hm hsub s') = 0 := by
    rw [cutCount_sImpR]
    exact cutCount_eq_zero_of_weight_le_three (by have := hw; have h2 := weight_ge_one s; omega)
  refine Settled.sCut_rebuilt rfl u (SDer.sImpR hm hsub s)
    ⟨.sImpR hm hsub s', ?_, ?_, ?_⟩ (settled_of_cutfree _ hcut)
  · rw [weight_sCut, weight_sImpR, weight_sImpR]
    have hu := weight_ge_one u
    omega
  · intro _; exact satCl_of_cutfree _ hcut
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sImpR_iff] at h1 ⊢
    exact ⟨h1.2.1, hn c⟩

/-- **The `T`-right settlement**: `T`'s own principal is a box, hence not the
implication `a`, so it survives in `Γ`; the leaf refits across the filtered
body. -/
theorem settled_of_right_sT {Γ Δ : List Formula} {a b : Formula}
    {Γv : List Formula} {hm : Formula.box b ∈ a :: Γ}
    {hsub : ∀ c ∈ Γv, c ∈ a :: Γ} {s : SDer true (b :: Γv) Δ}
    {u : SDer true Γ (a :: Δ)}
    (hs : weight s ≤ 1) (haAtom : ∀ p, a ≠ Formula.atom p) (haBot : a ≠ Formula.bot)
    (hbox : Formula.box b ≠ a) :
    Settled (SDer.sCut rfl u (SDer.sT hm hsub s)) := by
  have hm' : Formula.box b ∈ Γ := GbMDLStripeFour.mem_of_mem_cons_of_ne hm hbox
  obtain ⟨s', hw, hn⟩ := leaf_rebuild_left_filter s hs haAtom haBot
  have hsub' : ∀ c ∈ Γv.filter (fun c => c != a), c ∈ Γ := by
    intro c hc
    have h1 : c ∈ Γv := (List.mem_filter.mp hc).1
    have h2 : c ≠ a := by
      have h3 := (List.mem_filter.mp hc).2
      rwa [bne_iff_ne] at h3
    exact GbMDLStripeFour.mem_of_mem_cons_of_ne (hsub c h1) h2
  have hcut : cutCount (SDer.sT hm' hsub' s') = 0 := by
    rw [cutCount_sT]
    exact cutCount_eq_zero_of_weight_le_three (by have := hw; have h2 := weight_ge_one s; omega)
  refine Settled.sCut_rebuilt rfl u (SDer.sT hm hsub s)
    ⟨.sT hm' hsub' s', ?_, ?_, ?_⟩ (settled_of_cutfree _ hcut)
  · rw [weight_sCut, weight_sT, weight_sT]
    have hu := weight_ge_one u
    omega
  · intro _; exact satCl_of_cutfree _ hcut
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sT_iff] at h1 ⊢
    refine ⟨?_, hn c⟩
    intro hc'
    exact h1.2.1 (List.mem_filter.mp hc').1

/-- **The `D₁`-right settlement**: the `ob` principal of `D₁` is not an
implication, so it survives in `Γ`, and the boxed tail loses only the cut
formula (which is not a box). -/
theorem settled_of_right_sD1 {Γ Δ : List Formula} {a φ ψ : Formula}
    {Γv : List Formula} {h1 : Formula.ob φ ψ ∈ a :: Γ}
    {hsub : ∀ c ∈ Γv, c ∈ boxes (a :: Γ)} {s : SDer true (φ :: Γv) []}
    {u : SDer true Γ (a :: Δ)}
    (hs : weight s ≤ 1) (hob : Formula.ob φ ψ ≠ a) (hbox : isBoxB a = false) :
    Settled (SDer.sCut rfl u (SDer.sD1 (Δ := Δ) h1 hsub s)) := by
  have h1' : Formula.ob φ ψ ∈ Γ := GbMDLStripeFour.mem_of_mem_cons_of_ne h1 hob
  have hsub' : ∀ c ∈ Γv, c ∈ boxes Γ :=
    fun c hc => mem_boxes_cons_of_not_box hbox (hsub c hc)
  have hcut : cutCount (SDer.sD1 (Δ := Δ) h1' hsub' s) = 0 := by
    rw [cutCount_sD1]
    exact cutCount_eq_zero_of_weight_le_three (by have := weight_ge_one s; omega)
  refine Settled.sCut_rebuilt rfl u (SDer.sD1 (Δ := Δ) h1 hsub s)
    ⟨.sD1 (Δ := Δ) h1' hsub' s, ?_, ?_, ?_⟩ (settled_of_cutfree _ hcut)
  · rw [weight_sCut, weight_sD1, weight_sD1]
    have hu := weight_ge_one u
    omega
  · intro _; exact satCl_of_cutfree _ hcut
  · intro S hS c hcS
    have h1c := hS c hcS
    rw [noCopy_sCut_iff] at h1c
    rw [noCopy_sD1_iff] at h1c ⊢
    exact h1c.2

/-- **The implication-cut-formula assembly**: if `a = x → y`, every
`ObstructedFive` member at `a` is settled. -/
theorem settled_of_obstructedFive_of_imp {Γ Δ : List Formula} {a x y : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (h : ObstructedFive u v)
    (ha : a = Formula.imp x y) : Settled (SDer.sCut rfl u v) := by
  have haAtom : ∀ p, a ≠ Formula.atom p := by
    intro p
    rw [ha]
    exact imp_ne_atom
  have haBot : a ≠ Formula.bot := by
    rw [ha]; exact imp_ne_bot
  have haBoxNe : ∀ b, Formula.box b ≠ a := by
    intro b he
    rw [ha] at he
    cases he
  have haBoxFalse : isBoxB a = false := by
    rw [ha]; rfl
  have haObNe : ∀ φ ψ : Formula, Formula.ob φ ψ ≠ a := by
    intro φ ψ he
    rw [ha] at he
    cases he
  obtain ⟨hu2, hv2, -, -⟩ := obstructedFive_iff.mp h
  rcases obstructedFive_right_root h with hR | hT | hD1
  · obtain ⟨Δ₁, z, w, hm, hsub, s, hs, rfl⟩ := hR
    exact settled_of_right_sImpR (hs := by omega) haAtom haBot
  · obtain ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩ := hT
    exact settled_of_right_sT (hs := by omega) haAtom haBot (haBoxNe b)
  · obtain ⟨Γ₁, φ, ψ, h1, hsub, s, hs, rfl⟩ := hD1
    exact settled_of_right_sD1 (hs := by omega) (haObNe φ ψ) haBoxFalse

/-! ## 10. The constructor assemblies: `⊥`, `□` and `O` cut formulas are
uniformly settled

For these three constructors the cut formula is neither an atom nor an
implication, so §8's left-root settlements apply verbatim. -/

/-- Every `ObstructedFive` member whose cut formula is `⊥` is settled. -/
theorem settled_of_obstructedFive_of_bot {Γ Δ : List Formula}
    {u : SDer true Γ (Formula.bot :: Δ)} {v : SDer true (Formula.bot :: Γ) Δ}
    (h : ObstructedFive u v) : Settled (SDer.sCut rfl u v) :=
  settled_of_obstructedFive_of_left_roots h
    (fun p => by intro he; cases he) (fun x y => by intro he; cases he)

/-- Every `ObstructedFive` member whose cut formula is a box is settled. -/
theorem settled_of_obstructedFive_of_box {Γ Δ : List Formula} {c : Formula}
    {u : SDer true Γ (Formula.box c :: Δ)} {v : SDer true (Formula.box c :: Γ) Δ}
    (h : ObstructedFive u v) : Settled (SDer.sCut rfl u v) :=
  settled_of_obstructedFive_of_left_roots h
    (fun p => by intro he; cases he) (fun x y => by intro he; cases he)

/-- Every `ObstructedFive` member whose cut formula is an obligation formula is
settled. -/
theorem settled_of_obstructedFive_of_ob {Γ Δ : List Formula} {φ ψ : Formula}
    {u : SDer true Γ (Formula.ob φ ψ :: Δ)} {v : SDer true (Formula.ob φ ψ :: Γ) Δ}
    (h : ObstructedFive u v) : Settled (SDer.sCut rfl u v) :=
  settled_of_obstructedFive_of_left_roots h
    (fun p => by intro he; cases he) (fun x y => by intro he; cases he)

/-! ## 11. The surviving shape, named exactly

The only configuration whose two leaves both witness the cut formula (so that
neither leaf refits across its deletion and neither shell re-fires at the cut's
conclusion) is: the cut formula is an atom `a`, the left premise is `→R` at
`a → y` over `a ⊢ y, Δu` with `a` **in the explicit tail** and `y ≠ a`, and the
right premise is `→R` at `z → a` over `z, a ⊢ a, Δv` with `z ≠ a`.  Both
conclusion contexts miss `a`. -/

/-- **The surviving shape** of the sixth rung, at an atom cut formula. -/
def HardShape {Γ Δ : List Formula} {n : Nat}
    (u : SDer true Γ (Formula.atom n :: Δ)) (v : SDer true (Formula.atom n :: Γ) Δ) :
    Prop :=
  ∃ (Δu : List Formula) (y z : Formula) (Δv : List Formula),
    Formula.atom n ∈ Δu ∧ y ≠ Formula.atom n ∧ z ≠ Formula.atom n ∧
    Formula.atom n ∉ Γ ∧ Formula.atom n ∉ Δ ∧
    (∃ (hm : Formula.imp (Formula.atom n) y ∈ Formula.atom n :: Δ)
       (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: Δ)
       (hp : Formula.atom n ∈ Formula.atom n :: Γ)
       (hq : Formula.atom n ∈ y :: Δu),
       u = SDer.sImpR (x := Formula.atom n) (y := y) (Δ := Formula.atom n :: Δ)
         (Δ₁ := Δu) hm hsub (SDer.ax hp hq)) ∧
    (∃ (hm' : Formula.imp z (Formula.atom n) ∈ Δ) (hsub' : ∀ c ∈ Δv, c ∈ Δ)
       (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
       (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
       v = SDer.sImpR (x := z) (y := Formula.atom n) (Δ := Δ) (Δ₁ := Δv) hm' hsub'
         (SDer.ax hp' hq'))

/-- The surviving shape is a sub-family of `ObstructedFive`. -/
theorem hardShape_obstructedFive {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) : ObstructedFive u v := by
  obtain ⟨Δu, y, z, Δv, hmem, hya, hza, haΓ, haΔ,
    ⟨hm, hsub, hp, hq, rfl⟩, ⟨hm', hsub', hp', hq', rfl⟩⟩ := h
  refine .pairTwoTwo _ _ ?_ ?_ haΓ haΔ
  · rw [weight_sImpR, weight_ax]
  · rw [weight_sImpR, weight_ax]

/-- **The left leaf's witness is the cut formula and sits in the explicit
tail**: the `→R` shell cannot re-fire at the cut's conclusion, because the tail
containment would force the cut formula into the conclusion's right context. -/
theorem hardShape_left_tail_obstructed {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) :
    ∃ Δu : List Formula, Formula.atom n ∈ Δu ∧ ¬ (∀ c ∈ Δu, c ∈ Δ) := by
  obtain ⟨Δu, y, z, Δv, hmem, hya, hza, haΓ, haΔ, -, -⟩ := h
  exact ⟨Δu, hmem, fun hsub => haΔ (hsub _ hmem)⟩

/-- **The right leaf's witness is the cut formula and sits in the premise's left
body**: the `→R` shell cannot re-fire at the cut's conclusion, because the leaf
cannot be refitted across the deletion of the cut formula. -/
theorem hardShape_right_body_obstructed {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) :
    ∃ z : Formula, z ≠ Formula.atom n ∧
      ¬ (∀ x, x ∈ z :: Formula.atom n :: Γ ↔ x ∈ z :: Γ) := by
  obtain ⟨Δu, y, z, Δv, hmem, hya, hza, haΓ, haΔ, -, -⟩ := h
  exact ⟨z, hza, Scripture.Vedic.GbMDLResidualRoot.no_congr_drop (fun h => hza h.symm) haΓ⟩

/-! ## 12. The atom case: everything outside the surviving shape is settled

The cut formula is an atom `a`.  Each premise's shell is inspected below its root
and its leaf is rebuilt across the deletion of `a` whenever the leaf's witness is
not `a` itself; the only surviving configuration is §11's `HardShape`, and the
one configuration whose *two* leaves are both blocked by a `T`-left shell is
settled by discharging the left witness through `T` at `□a`. -/

/-- Packaging: a lighter cut-free same-conclusion reduct that transports the
discipline settles the cut node. -/
theorem settled_of_reduct {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (w : SDer true Γ Δ) (hw : weight w < weight (SDer.sCut rfl u v))
    (hn : ∀ S : List Formula, NoCopyAll S (SDer.sCut rfl u v) → NoCopyAll S w)
    (hcut : cutCount w = 0) : Settled (SDer.sCut rfl u v) :=
  Settled.sCut_rebuilt rfl u v
    { der := w, weight_lt := hw, satCl := fun _ => satCl_of_cutfree w hcut,
      noCopyAll := hn }
    (settled_of_cutfree w hcut)

/-- **Right-tail filtering is harmless when the witness is the head or the cut
formula is absent from the tail.** -/
theorem hkeep_of_right_tail {a : Formula} {Δ₁ : List Formula} {y : Formula}
    (h : y = a ∨ a ∉ Δ₁) :
    ∀ p, Formula.atom p ∈ y :: Δ₁ →
      Formula.atom p ∈ y :: Δ₁.filter (fun c => c != a) := by
  intro p hp
  rcases List.mem_cons.mp hp with hhead | htail
  · rw [← hhead]; exact List.mem_cons_self
  · by_cases hpa : Formula.atom p = a
    · rcases h with hya | hna
      · rw [hya, ← hpa]; exact List.mem_cons_self
      · exact absurd (hpa ▸ htail) hna
    · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨htail, ?_⟩)
      rw [bne_iff_ne]; exact hpa

/-- The `→R`-left re-firing at a supplied rebuilt premise. -/
theorem settled_of_left_sImpR_of_rebuilt {Γ Δ : List Formula} {a x y : Formula}
    {Δu : List Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ c ∈ Δu, c ∈ a :: Δ} {s : SDer true (x :: Γ) (y :: Δu)}
    {v : SDer true (a :: Γ) Δ}
    (hne : Formula.imp x y ≠ a)
    {s' : SDer true (x :: Γ) (y :: Δu.filter (fun c => c != a))}
    (hw : weight s' ≤ weight s) (hn : ∀ c, NoCopy c s')
    (hcut : cutCount s' = 0) :
    Settled (SDer.sCut rfl (SDer.sImpR hm hsub s) v) := by
  have hm' : Formula.imp x y ∈ Δ := GbMDLStripeFour.mem_of_mem_cons_of_ne hm hne
  have hsub' : ∀ c ∈ Δu.filter (fun c => c != a), c ∈ Δ := by
    intro c hc
    have h1 : c ∈ Δu := (List.mem_filter.mp hc).1
    have h2 : c ≠ a := by
      have h3 := (List.mem_filter.mp hc).2
      rwa [bne_iff_ne] at h3
    exact GbMDLStripeFour.mem_of_mem_cons_of_ne (hsub c h1) h2
  refine settled_of_reduct (w := SDer.sImpR hm' hsub' s') ?_ ?_ ?_
  · rw [weight_sCut, weight_sImpR, weight_sImpR]
    have hv := weight_ge_one v
    omega
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sImpR_iff] at h1 ⊢
    refine ⟨?_, hn c⟩
    intro hc'
    exact h1.1.1 (List.mem_filter.mp hc').1
  · rw [cutCount_sImpR]; exact hcut

/-- The `T`-left re-firing at a supplied rebuilt premise. -/
theorem settled_of_left_sT_of_rebuilt {Γ Δ : List Formula} {a b : Formula}
    {Γu : List Formula} {hm : Formula.box b ∈ Γ} {hsub : ∀ c ∈ Γu, c ∈ Γ}
    {s : SDer true (b :: Γu) (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    {s' : SDer true (b :: Γu) Δ}
    (hw : weight s' ≤ weight s) (hn : ∀ c, NoCopy c s') (hcut : cutCount s' = 0) :
    Settled (SDer.sCut rfl (SDer.sT hm hsub s) v) := by
  refine settled_of_reduct (w := SDer.sT hm hsub s') ?_ ?_ ?_
  · rw [weight_sCut, weight_sT, weight_sT]
    have hv := weight_ge_one v
    omega
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sT_iff] at h1 ⊢
    exact ⟨h1.1.1, hn c⟩
  · rw [cutCount_sT]; exact hcut

/-- The `→R`-right re-firing at a supplied rebuilt premise. -/
theorem settled_of_right_sImpR_of_rebuilt {Γ Δ : List Formula} {a z w : Formula}
    {Δv : List Formula} {hm : Formula.imp z w ∈ Δ} {hsub : ∀ c ∈ Δv, c ∈ Δ}
    {s : SDer true (z :: a :: Γ) (w :: Δv)} {u : SDer true Γ (a :: Δ)}
    {s' : SDer true (z :: Γ) (w :: Δv)}
    (hw : weight s' ≤ weight s) (hn : ∀ c, NoCopy c s') (hcut : cutCount s' = 0) :
    Settled (SDer.sCut rfl u (SDer.sImpR hm hsub s)) := by
  refine settled_of_reduct (w := SDer.sImpR hm hsub s') ?_ ?_ ?_
  · rw [weight_sCut, weight_sImpR, weight_sImpR]
    have hu := weight_ge_one u
    omega
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sImpR_iff] at h1 ⊢
    exact ⟨h1.2.1, hn c⟩
  · rw [cutCount_sImpR]; exact hcut

/-- The `T`-right re-firing at a supplied rebuilt premise. -/
theorem settled_of_right_sT_of_rebuilt {Γ Δ : List Formula} {a b : Formula}
    {Γv : List Formula} {hm : Formula.box b ∈ a :: Γ}
    {hsub : ∀ c ∈ Γv, c ∈ a :: Γ} {s : SDer true (b :: Γv) Δ}
    {u : SDer true Γ (a :: Δ)} (hm' : Formula.box b ∈ Γ)
    {s' : SDer true (b :: Γv.filter (fun c => c != a)) Δ}
    (hw : weight s' ≤ weight s) (hn : ∀ c, NoCopy c s') (hcut : cutCount s' = 0) :
    Settled (SDer.sCut rfl u (SDer.sT hm hsub s)) := by
  have hsub' : ∀ c ∈ Γv.filter (fun c => c != a), c ∈ Γ := by
    intro c hc
    have h1 : c ∈ Γv := (List.mem_filter.mp hc).1
    have h2 : c ≠ a := by
      have h3 := (List.mem_filter.mp hc).2
      rwa [bne_iff_ne] at h3
    exact GbMDLStripeFour.mem_of_mem_cons_of_ne (hsub c h1) h2
  refine settled_of_reduct (w := SDer.sT hm' hsub' s') ?_ ?_ ?_
  · rw [weight_sCut, weight_sT, weight_sT]
    have hu := weight_ge_one u
    omega
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sT_iff] at h1 ⊢
    refine ⟨?_, hn c⟩
    intro hc'
    exact h1.2.1 (List.mem_filter.mp hc').1
  · rw [cutCount_sT]; exact hcut

/-- A leaf under a `T`-right premise is rebuilt at the filtered body whenever
its left witness is not the cut formula; the right witness lives in `Δ`, so it
already differs from the cut formula. -/
theorem leaf_rebuild_left_filter_mem_delta {b a : Formula} {Γv : List Formula}
    {Δ : List Formula} (s : SDer true (b :: Γv) Δ) (hs : weight s ≤ 1)
    (haBot : a ≠ Formula.bot) (haΔ : a ∉ Δ) :
    ∃ s' : SDer true (b :: Γv.filter (fun c => c != a)) Δ,
      weight s' ≤ weight s ∧ ∀ c, NoCopy c s' := by
  rcases eq_ax_or_botL_of_weight_le_one s hs with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
  · have hpa : Formula.atom p ≠ a := fun he => haΔ (he ▸ hq)
    have hp' : Formula.atom p ∈ b :: Γv.filter (fun c => c != a) := by
      rcases List.mem_cons.mp hp with h | h
      · rw [← h]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, ?_⟩)
        rw [bne_iff_ne]; exact hpa
    exact ⟨SDer.ax hp' hq, by simp [weight], fun c => noCopy_ax.mpr trivial⟩
  · have hb' : Formula.bot ∈ b :: Γv.filter (fun c => c != a) := by
      rcases List.mem_cons.mp hb with h | h
      · rw [← h]; exact List.mem_cons_self
      · refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h, ?_⟩)
        rw [bne_iff_ne]; exact fun he => haBot he.symm
    exact ⟨SDer.botL hb', by simp [weight], fun c => noCopy_botL.mpr trivial⟩

/-- **The `T`-left/`→R`-right double-witness settlement.**  The left leaf's `a` is
discharged by `T` at `□a` (which is in `Γ`), the right leaf is rebuilt in `Δv`,
and the reduct is `→R` at the right principal over that `T`.  The explicit tails
are exactly the original ones, so the discipline transports. -/
theorem settled_of_sT_witness_a_sImpR_witness_a {Γ Δ : List Formula} {n : Nat}
    {z : Formula} {Γu Δv : List Formula}
    {hm : Formula.box (Formula.atom n) ∈ Γ} {hsub : ∀ c ∈ Γu, c ∈ Γ}
    {hp : Formula.atom n ∈ Formula.atom n :: Γu}
    {hq : Formula.atom n ∈ Formula.atom n :: Δ}
    {hm' : Formula.imp z (Formula.atom n) ∈ Δ} {hsub' : ∀ c ∈ Δv, c ∈ Δ}
    {hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ}
    {hq' : Formula.atom n ∈ Formula.atom n :: Δv} :
    Settled (SDer.sCut rfl
      (SDer.sT (Δ := Formula.atom n :: Δ) hm hsub (SDer.ax hp hq))
      (SDer.sImpR (Δ := Δ) (Δ₁ := Δv) hm' hsub' (SDer.ax hp' hq'))) := by
  refine settled_of_reduct
    (w := SDer.sImpR (Δ := Δ) (Δ₁ := Δv) hm' hsub'
      (SDer.sT (Γ := z :: Γ) (Δ := Formula.atom n :: Δv) (Γ₁ := Γu)
        (List.mem_cons_of_mem z hm)
        (fun c hc => List.mem_cons_of_mem z (hsub c hc))
        (SDer.ax hp List.mem_cons_self))) ?_ ?_ ?_
  · rw [weight_sCut, weight_sImpR, weight_sT, weight_ax,
      weight_sT, weight_ax]
    omega
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sImpR_iff] at h1 ⊢
    rw [noCopy_sT_iff]
    refine ⟨h1.2.1, ?_, noCopy_ax.mpr trivial⟩
    exact ((noCopy_sT_iff (a := c) (hm := hm) (hsub := hsub)
      (s := (SDer.ax hp hq))).mp h1.1).1
  · rw [cutCount_sImpR, cutCount_sT, cutCount_ax]

theorem hard_shape : HardShape hardU hardV := by
  refine ⟨[hardA], Formula.atom 1, Formula.atom 2, [],
    List.mem_cons_self, by simp [hardA], by simp [hardA],
    hard_a_not_mem_left, hard_a_not_mem_right, ?_, ?_⟩
  · exact ⟨hardU_hm, hardU_hsub, List.mem_cons_self,
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact ⟨hardV_hm, hardV_hsub,
      List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- A `⊥` witness survives the deletion of a non-`⊥` cut formula from a: the
left body `z :: a :: Γ`. -/
theorem bot_mem_of_mem_cons_cons {a z : Formula} {Γ : List Formula}
    (haBot : a ≠ Formula.bot) (h : Formula.bot ∈ z :: a :: Γ) : Formula.bot ∈ z :: Γ := by
  rcases List.mem_cons.mp h with h1 | h1
  · rw [← h1]; exact List.mem_cons_self
  · rcases List.mem_cons.mp h1 with h2 | h2
    · exact absurd h2.symm haBot
    · exact List.mem_cons_of_mem _ h2

/-- **Every `ObstructedFive` member at an atom cut formula is settled or has the
surviving shape.**  The proof inspects each shell's leaf: a leaf whose witness is
not the cut formula refits across its deletion, the shell re-fires at the cut's
conclusion, and only the double-`→R` configuration with both witnesses equal to
the cut formula survives; the `T`-left/`→R`-right configuration is settled by
discharging the left witness through `T`. -/
theorem atom_case {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : ObstructedFive u v) :
    Settled (SDer.sCut rfl u v) ∨ HardShape u v := by
  obtain ⟨hu2, hv2, hΓ, hΔ⟩ := obstructedFive_iff.mp h
  rcases obstructedFive_left_root h with
    ⟨Δ₁, x, y, hm, hsub, s, hs, rfl⟩ | ⟨Γ₁, b, hm, hsub, s, hs, rfl⟩ |
      ⟨Γ₁, φ, ψ, h1, hsub, s, hs, rfl⟩
  · -- =============== LEFT →R ===============
    rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
    · -- initial leaf
      by_cases hpa : Formula.atom p = Formula.atom n
      · -- the leaf's witness is the cut formula
        by_cases hya : y = Formula.atom n
        · exact Or.inl (settled_of_left_sImpR (hne := imp_ne_atom)
            (hs := by omega) (hkeep_of_right_tail (Or.inl hya)))
        · have hqmem : Formula.atom n ∈ Δ₁ := by
            rcases List.mem_cons.mp hq with hh | hh
            · exact absurd (hh.symm.trans hpa) hya
            · exact hpa ▸ hh
          rcases obstructedFive_right_root h with hR | hT | hD1
          · obtain ⟨Δv, z, w, hmv, hsubv, sv, hsv, rfl⟩ := hR
            rcases eq_ax_or_botL_of_weight_le_one sv (by omega) with ⟨q, hpv, hqv, rfl⟩ | ⟨hbv, rfl⟩
            · by_cases hqa : Formula.atom q = Formula.atom n
              · by_cases hza : z = Formula.atom n
                · subst z
                  have hpv' : Formula.atom q ∈ Formula.atom n :: Γ := by
                    rcases List.mem_cons.mp hpv with h1 | h1
                    · rw [← h1]; exact List.mem_cons_self
                    · rcases List.mem_cons.mp h1 with h2 | h2
                      · rw [← h2]; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ h2
                  exact Or.inl (settled_of_right_sImpR_of_rebuilt (s' := SDer.ax hpv' hqv)
                    (hw := by rw [weight_ax, hsv]; omega)
                    (fun c => noCopy_ax.mpr trivial) rfl)
                · have hw_a : w = Formula.atom n := by
                    rcases List.mem_cons.mp hqv with h1 | h1
                    · exact h1.symm.trans hqa
                    · exact absurd (hsubv _ h1) (hqa ▸ hΔ)
                  subst w
                  cases hqa
                  have hx : x = Formula.atom n := by
                    rcases List.mem_cons.mp hp with h1 | h1
                    · exact h1.symm.trans hpa
                    · exact absurd (hpa ▸ h1) hΓ
                  subst x
                  cases hpa
                  exact Or.inr ⟨Δ₁, y, z, Δv, hqmem, hya, hza, hΓ, hΔ,
                    ⟨hm, hsub, hp, hq, rfl⟩,
                    ⟨hmv, hsubv, hpv, hqv, rfl⟩⟩
              · have hpv' : Formula.atom q ∈ z :: Γ := by
                  rcases List.mem_cons.mp hpv with h1 | h1
                  · rw [← h1]; exact List.mem_cons_self
                  · rcases List.mem_cons.mp h1 with h2 | h2
                    · exact absurd h2 hqa
                    · exact List.mem_cons_of_mem _ h2
                exact Or.inl (settled_of_right_sImpR_of_rebuilt (s' := SDer.ax hpv' hqv)
                  (hw := by rw [weight_ax, hsv]; omega)
                  (fun c => noCopy_ax.mpr trivial) rfl)
            · have hbv' : Formula.bot ∈ z :: Γ :=
                bot_mem_of_mem_cons_cons (by intro he; cases he) hbv
              exact Or.inl (settled_of_right_sImpR_of_rebuilt (s' := SDer.botL hbv')
                (hw := by rw [weight_botL, hsv]; omega)
                (fun c => noCopy_botL.mpr trivial) rfl)
          · obtain ⟨Γ₂, b₂, hm₂, hsub₂, s₂, hs₂, rfl⟩ := hT
            have hb₂ne : Formula.box b₂ ≠ Formula.atom n := by intro he; cases he
            have hb₂Γ : Formula.box b₂ ∈ Γ :=
              GbMDLStripeFour.mem_of_mem_cons_of_ne hm₂ hb₂ne
            obtain ⟨s₂', hw₂, hn₂⟩ :=
              leaf_rebuild_left_filter_mem_delta s₂ (by omega)
                (by intro he; cases he) hΔ
            exact Or.inl (settled_of_right_sT_of_rebuilt hb₂Γ
              (hw := hw₂) hn₂
              (cutCount_eq_zero_of_weight_le_three
                (by have := hw₂; have := weight_ge_one s₂; omega)))
          · obtain ⟨Γ₂, φ₂, ψ₂, h1₂, hsub₂, s₂, hs₂, rfl⟩ := hD1
            exact Or.inl (settled_of_right_sD1 (hs := by omega)
              (hob := by intro he; cases he) rfl)
      · -- the leaf's witness is not the cut formula: rebuild and settle
        have hq' : Formula.atom p ∈ y :: Δ₁.filter (fun c => c != Formula.atom n) := by
          rcases List.mem_cons.mp hq with hh | hh
          · rw [← hh]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (List.mem_filter.mpr ⟨hh, by rw [bne_iff_ne]; exact hpa⟩)
        exact Or.inl (settled_of_left_sImpR_of_rebuilt (hne := imp_ne_atom)
          (s' := SDer.ax hp hq') (hw := by rw [weight_ax, hs]; omega)
          (fun c => noCopy_ax.mpr trivial) rfl)
    · -- explosive leaf
      exact Or.inl (settled_of_left_sImpR_of_rebuilt (hne := imp_ne_atom)
        (s' := SDer.botL hb) (hw := by rw [weight_botL, hs]; omega)
        (fun c => noCopy_botL.mpr trivial) rfl)
  · -- =============== LEFT T ===============
    rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
    · by_cases hpa : Formula.atom p = Formula.atom n
      · -- the leaf's witness is the cut formula: `b = a`
        have hb_a : b = Formula.atom n := by
          rcases List.mem_cons.mp hp with h1 | h1
          · exact h1.symm.trans hpa
          · exact absurd (hpa ▸ hsub _ h1) hΓ
        subst b
        cases hpa
        rcases obstructedFive_right_root h with hR | hT | hD1
        · obtain ⟨Δv, z, w, hmv, hsubv, sv, hsv, rfl⟩ := hR
          rcases eq_ax_or_botL_of_weight_le_one sv (by omega) with ⟨q, hpv, hqv, rfl⟩ | ⟨hbv, rfl⟩
          · by_cases hqa : Formula.atom q = Formula.atom n
            · by_cases hza : z = Formula.atom n
              · subst z
                have hpv' : Formula.atom q ∈ Formula.atom n :: Γ := by
                  rcases List.mem_cons.mp hpv with h1 | h1
                  · rw [← h1]; exact List.mem_cons_self
                  · rcases List.mem_cons.mp h1 with h2 | h2
                    · rw [← h2]; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ h2
                exact Or.inl (settled_of_right_sImpR_of_rebuilt (s' := SDer.ax hpv' hqv)
                  (hw := by rw [weight_ax, hsv]; omega)
                  (fun c => noCopy_ax.mpr trivial) rfl)
              · have hw_a : w = Formula.atom n := by
                  rcases List.mem_cons.mp hqv with h1 | h1
                  · exact h1.symm.trans hqa
                  · exact absurd (hsubv _ h1) (hqa ▸ hΔ)
                subst w
                cases hqa
                exact Or.inl (settled_of_sT_witness_a_sImpR_witness_a
                  (hm := hm) (hsub := hsub) (hp := hp) (hq := hq)
                  (hm' := hmv) (hsub' := hsubv) (hp' := hpv) (hq' := hqv))
            · have hpv' : Formula.atom q ∈ z :: Γ := by
                rcases List.mem_cons.mp hpv with h1 | h1
                · rw [← h1]; exact List.mem_cons_self
                · rcases List.mem_cons.mp h1 with h2 | h2
                  · exact absurd h2 hqa
                  · exact List.mem_cons_of_mem _ h2
              exact Or.inl (settled_of_right_sImpR_of_rebuilt (s' := SDer.ax hpv' hqv)
                (hw := by rw [weight_ax, hsv]; omega)
                (fun c => noCopy_ax.mpr trivial) rfl)
          · have hbv' : Formula.bot ∈ z :: Γ :=
              bot_mem_of_mem_cons_cons (by intro he; cases he) hbv
            exact Or.inl (settled_of_right_sImpR_of_rebuilt (s' := SDer.botL hbv')
              (hw := by rw [weight_botL, hsv]; omega)
              (fun c => noCopy_botL.mpr trivial) rfl)
        · obtain ⟨Γ₂, b₂, hm₂, hsub₂, s₂, hs₂, rfl⟩ := hT
          have hb₂ne : Formula.box b₂ ≠ Formula.atom n := by intro he; cases he
          have hb₂Γ : Formula.box b₂ ∈ Γ :=
            GbMDLStripeFour.mem_of_mem_cons_of_ne hm₂ hb₂ne
          obtain ⟨s₂', hw₂, hn₂⟩ :=
            leaf_rebuild_left_filter_mem_delta s₂ (by omega)
              (by intro he; cases he) hΔ
          exact Or.inl (settled_of_right_sT_of_rebuilt hb₂Γ (hw := hw₂) hn₂
            (cutCount_eq_zero_of_weight_le_three
              (by have := hw₂; have := weight_ge_one s₂; omega)))
        · obtain ⟨Γ₂, φ₂, ψ₂, h1₂, hsub₂, s₂, hs₂, rfl⟩ := hD1
          exact Or.inl (settled_of_right_sD1 (hs := by omega)
            (hob := by intro he; cases he) rfl)
      · -- the leaf's witness is not the cut formula: settle via `T`
        have hq' : Formula.atom p ∈ Δ := by
          rcases List.mem_cons.mp hq with hh | hh
          · exact absurd hh hpa
          · exact hh
        exact Or.inl (settled_of_left_sT_of_rebuilt (s' := SDer.ax hp hq')
          (hw := by rw [weight_ax, hs]; omega) (fun c => noCopy_ax.mpr trivial) rfl)
    · exact Or.inl (settled_of_left_sT_of_rebuilt (s' := SDer.botL hb)
        (hw := by rw [weight_botL, hs]; omega) (fun c => noCopy_botL.mpr trivial) rfl)
  · -- =============== LEFT D₁ ===============
    exact Or.inl (settled_of_pairTwoTwo_of_sD1_left hu2 hv2)

/-- **Every member outside the surviving shape is settled**: the non-settled part
of the family is confined to the atom-headed `HardShape`. -/
theorem obstructedFive_settled_of_not_hardShape {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : ObstructedFive u v) (hno : ¬ HardShape u v) :
    Settled (SDer.sCut rfl u v) :=
  (atom_case h).resolve_right hno

/-! ## 13. The sixth rung, assembled -/

/-- **The sixth rung.**  The `(2,2)` redundancy-free family is settled except at
the surviving shape; that shape is a sub-family of the family, it is inhabited by
the weight-ten residual `hardCut`, and the existence of that residual refutes the
unconditional `(2,2)` rung: not every cut whose premise weights sum to at most
four is settled.  Every cut-free proof of the residual's conclusion must break
the cut node's saturation discipline in an explicit tail. -/
theorem stripe_six_exact :
    (∀ {Γ Δ : List Formula} {n : Nat} {u : SDer true Γ (Formula.atom n :: Δ)}
        {v : SDer true (Formula.atom n :: Γ) Δ}, ObstructedFive u v →
      Settled (SDer.sCut rfl u v) ∨ HardShape u v) ∧
      (∀ {Γ Δ : List Formula} {n : Nat} {u : SDer true Γ (Formula.atom n :: Δ)}
        {v : SDer true (Formula.atom n :: Γ) Δ}, HardShape u v → ObstructedFive u v) ∧
      (HardShape hardU hardV ∧ CutResidual rfl hardU hardV ∧
        weight (SDer.sCut rfl hardU hardV) = 10) ∧
      (¬ Nonempty (Discharge true hardΓ hardΔ)) ∧
      (¬ (∀ {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
          (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ),
          weight u + weight v ≤ 4 → Settled (SDer.sCut hc u v))) ∧
      (∀ s : SDer true hardΓ hardΔ, cutCount s = 0 →
        ∃ a : Formula, a ≠ Formula.atom 0 ∧ ¬ NoCopy a s) ∧
      (∀ s : SDer true hardΓ hardΔ, cutCount s = 0 → EmptyTails s →
        10 ≤ weight s) :=
  ⟨fun h => atom_case h,
    fun h => hardShape_obstructedFive h,
    ⟨hard_shape, hard_cutResidual, hard_cutResidual_weight⟩,
    hard_not_closed,
    not_uniform_stripe_four,
    hard_cutfree_must_use_foreign_tail,
    fun s hcut htails => cutResidual_lower_bound hard_cutResidual s hcut htails⟩

end Scripture.Vedic.GbMDLStripeSix
