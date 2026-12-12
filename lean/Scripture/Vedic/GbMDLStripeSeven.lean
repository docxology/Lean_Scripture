import Scripture.Vedic.GbMDLStripeSix

/-!
# Layer 3 — GbMDL: the settled/residual split inside `HardShape` — the seventh
rung, and the tail-sensitivity of the surviving shape

`GbMDLStripeSix` left the `(2,2)` staircase at one surviving shape,
`GbMDLStripeSix.HardShape`, with the split inside it open: the family is not
uniformly settleable (the weight-ten instance `hardCut` is a kernel-checked
residual) but no `HardShape` member was proved settled either.  StripeSix's
"What remains" asked for either a reconstruction whose explicit tails are
sub-contexts of `Δu`/`Δv`, or a proof that *no* `HardShape` member is settled.

This module decides the split: **no shape-level verdict exists**.  `HardShape`
is inhabited on both sides, and the two sides meet at a *single conclusion
sequent*.  `hardU`/`hardV` and the redundant-tail member `redU`/`redV` conclude
the same sequent `[] ⊢ [p → q, r → p]`, with identical principals `p → q` and
`r → p`; the first is a residual, the second is settled.  The splitting
attribute is the **explicit tail**: the residual is tail-minimal (left tail
`[p]`, right tail `[]`), while the settled member carries the redundant tail
`[p, r → p]`, which lets the right principal re-fire inside a weight-three
cut-free reconstruction.  The strong direction `HardShape → ¬ Settled` is
therefore **false**, on the non-closed side, not merely through the `Discharge`
exit.

## What is proved

### §0. The two exits and the exact cut-node criterion

* `not_discharge_nil` — no sequent with empty left context is closed: every
  `Discharge` constructor reads its witness from the left context.
* `hardShape_settled_of_discharge` — **the closed exit**: a `HardShape` member
  whose conclusion is discharged is settled (`Settled.sCut_closed`).
* `hardShape_settled_iff` — **the exact criterion at a surviving-shape cut
  node**: `Settled` holds iff the conclusion is discharged or a relocation step
  reaches a settled target (`GbMDLOpenCut.settled_sCut_iff` at the shape).  It is
  a derivational condition, not a condition on the principal formulas.
* `hardShape_settled_or_residual` — every `HardShape` member is settled or of the
  residual shape (`CutResidual`).
* §0.1's `softU`, `softV`, `soft_hardShape`, `soft_discharge`, `soft_settled` — a
  concrete closed member (`Γ = [atom 1]`, `Δ = [p → q, r → p, atom 1]`,
  discharged by `atom 1` on both sides), so the closed exit is inhabited.

### §1. The strong direction is false on the non-closed side

Over the *same* conclusion as the weight-ten residual (`Γ = []`,
`Δ = [p → q, r → p]`):

* `redU`, `redV`, `red_hardShape` — a `HardShape` member whose left explicit
  tail is the redundant `[p, r → p]`; `redV` is `hardV`, so the right premise is
  literally the residual's right premise and the conclusion is the residual's.
* `redW`, `redW_weight`, `redW_cutCount`, `red_settled` — the weight-three
  cut-free reconstruction `→R` at `p → q` with tail `[r → p]` over `→R` at
  `r → p` with empty tail over `r, p ⊢ p`, packaged by `settled_of_reduct`.  Its
  only tail is `[r → p]`, which the cut node's own discipline already forces out,
  so the `NoCopy` transport is immediate.
* `redU_weight`, `redV_weight`, `redCut_weight`, `not_hardShape_all_residual`,
  `same_conclusion_split`, `not_hardShape_all_settled` — the weights, the
  refutation of the strong direction, the same-conclusion split, and the
  refutation of the opposite uniform verdict.

### §2. The residual side: a two-parameter family, exactly the tail-minimal side

StripeSix §4 is generalized from the single weight-ten instance to two
parameters:

* `rigΔ n m k = [atom n → atom m, atom k → atom n]`, with `mem_rigΔ_cases` and
  `not_mem_rigΔ_atom`.
* `rigU`, `rigV`, `rigU_weight`, `rigV_weight`, `rigCut_weight`,
  `rig_hardShape`, `rig_hardShapeMin`, `rig_avoidAllBut` — the canonical
  tail-minimal member over `rigΔ n m k`: left tail `[atom n]`, right tail `[]`,
  conclusion weight ten.
* `no_cutfree_avoidAllBut_rigΔ (m ≠ n) (k ≠ n)` — **no cut-free derivation of
  `[] ⊢ [p → atom m, atom k → p]` obeys the discipline "every explicit tail
  avoids every formula other than `p`"**: the root is `→R` (the left context is
  empty and the rigid context has no box), the discipline forces its tail empty,
  and the immediate premise is a singleton-atom sequent (`p ⊢ atom m` or
  `atom k ⊢ p`), where no rule applies.
* `HardShapeMin` — the **tail-minimal surviving shape**: the right explicit tail
  is empty and every element of the left one is the cut atom.  With
  `hardShapeMin_hardShape`, `hardShapeMin_avoidAllBut`, and the converse
  `hardShapeMin_of_avoidAllBut` (the discipline forces tail-minimality), so
  inside `HardShape` tail-minimality and the discipline coincide.
* `hardShapeMin_cutResidual`, `rig_cutResidual`, `rig_not_settled` — **the exact
  residual side**: every tail-minimal `HardShape` member over `rigΔ n m k` is a
  residual for every `n`, `m ≠ n`, `k ≠ n`; the canonical member is, and so is
  the named weight-ten instance (`hard_shapeMin`).
* `hardShape_cutResidual_of_minimal` — the same statement in discipline form,
  independently of the membership proofs and of the shape's witnesses.

### §3. The seventh rung, assembled

`stripe_seven_exact` records: the exact cut-node criterion; the split
dichotomy; the settled closed member; the settled non-closed member over the
residual's own conclusion; the residual; the parametric residual family; the
tail-minimality of the named instance; and the equivalence of the discipline with
tail-minimality.

## What remains, exactly

1. **The split is not decidable at the shape level.**  `hardShape_settled_iff` is
   exact but is the general cut-node criterion: deciding a given member needs the
   leaf reconstruction, i.e. whether the leaf sequents (`p ⊢ y` and `z ⊢ p`) have
   disciplined tail-free derivations.  §2 proves no such derivation exists for
   atomic leaves; §1 exhibits a redundant tail that supplies one.  A structural
   characterization of the derivable leaf sequents is not attempted.
2. **The non-minimal tails are not classified.**  §1 settles the redundant tail
   `[p, r → p]` over the residual's conclusion.  Whether every non-minimal tail
   settles, or only those exposing a re-fireable principal, is open; the member
   whose left tail is `[p, p → q]` (which exposes the left principal itself) is
   not decided here.
3. **Higher stripes (`k ≥ 5`) and the rank rows remain untouched.**  The
   `(2,3)`/`(3,2)` pairs and `GbMDLFullElim.ResidualCut` are outside this
   module, as in StripeSix.

**Frontier sentence.**  Inside `HardShape` the settled/residual split is proper
and tail-sensitive: every tail-minimal member over `[] ⊢ [p → atom m,
atom k → p]` is a residual for all `m ≠ n ≠ k`, while the redundant-tail member
over the residual's own conclusion is settled by a weight-three reconstruction,
so no shape-level verdict exists and the remaining frontier is the derivation of
disciplined tail-free leaf sequents.

## Build order

1. §0's `not_discharge_nil`, `hardShape_settled_of_discharge`,
   `hardShape_settled_iff`, `hardShape_settled_or_residual`.
2. §0.1's closed instance (`softΓ` … `soft_settled`).
3. §1's redundant-tail instance (`redΔu` … `red_settled`), then
   `not_hardShape_all_residual`, `same_conclusion_split`,
   `not_hardShape_all_settled`.
4. §2's `HardShapeMin` and its three closure/extraction laws.
5. §2's `rigΔ`, `mem_rigΔ_cases`, `not_mem_rigΔ_atom`, the canonical member
   `rigU`/`rigV`, the weight facts, `rig_hardShape`, `rig_hardShapeMin`,
   `rig_avoidAllBut`.
6. §2's `no_cutfree_avoidAllBut_rigΔ`, then `hardShape_cutResidual_of_minimal`,
   `hardShapeMin_cutResidual`, `rig_cutResidual`, `rig_not_settled`,
   `hard_shapeMin`.
7. §3's `stripe_seven_exact`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile
(`#print axioms`, probe concatenated and deleted): every declaration uses only a
subset of `[propext, Quot.sound, Classical.choice]`; the structural facts use
only `propext`/`Quot.sound`, and `Classical.choice` enters only through the
classical case splits inherited from `GbMDLOpenCut`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLStripeSeven

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLOpenCut
open Scripture.Vedic.GbMDLStripeFour
open Scripture.Vedic.GbMDLStripeFive
open Scripture.Vedic.GbMDLStripeSix

/-! ## 0. The exits from the surviving shape and the exact cut-node criterion -/

/-- No sequent with empty left context is closed: every `Discharge` constructor
reads its witness from the left context. -/
theorem not_discharge_nil {c : Bool} {Δ : List Formula} :
    ¬ Nonempty (Discharge c [] Δ) := by
  rintro ⟨d⟩
  cases d with
  | ax hp hq => simp at hp
  | botL hb => simp at hb
  | d1bot h => simp at h
  | tbot h => simp at h
  | monbot h1 h2 => simp at h1
  | d2bot h1 h2 => simp at h1

/-- **The closed exit**: a `HardShape` member whose conclusion is discharged is
settled.  Nothing from the shape is used beyond its existence. -/
theorem hardShape_settled_of_discharge {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) (hd : Nonempty (Discharge true Γ Δ)) :
    Settled (SDer.sCut rfl u v) := by
  obtain ⟨d⟩ := hd
  exact .sCut_closed rfl d u v

/-- **The exact criterion at a surviving-shape cut node**: settledness is
exactly a discharged conclusion or a settled relocation target.  This is
`GbMDLOpenCut.settled_sCut_iff` at the shape; it is a derivational condition,
not a condition on the shape's principal formulas. -/
theorem hardShape_settled_iff {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) :
    Settled (SDer.sCut rfl u v) ↔
      Nonempty (Discharge true Γ Δ) ∨
        ∃ R : RelocStep (SDer.sCut rfl u v), Settled R.der :=
  settled_sCut_iff rfl u v

/-- **The split dichotomy inside `HardShape`**: every member is settled or of
the residual shape. -/
theorem hardShape_settled_or_residual {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) :
    Settled (SDer.sCut rfl u v) ∨ CutResidual rfl u v :=
  settled_or_residual rfl u v

/-! ### 0.1 A closed member: the discharge exit is inhabited -/

/-- The left context of the discharged instance: one atom. -/
abbrev softΓ : List Formula := [Formula.atom 1]

/-- The right context of the discharged instance: the two principals plus the
discharging atom `1`. -/
abbrev softΔ : List Formula :=
  [Formula.imp (Formula.atom 0) (Formula.atom 1),
    Formula.imp (Formula.atom 2) (Formula.atom 0), Formula.atom 1]

/-- The left principal lies in `p :: softΔ`. -/
abbrev softU_hm : Formula.imp (Formula.atom 0) (Formula.atom 1) ∈ hardA :: softΔ := by
  simp [hardA, softΔ]

/-- The left explicit tail is the singleton `[p]`. -/
abbrev softU_hsub : ∀ c ∈ [hardA], c ∈ hardA :: softΔ := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  exact List.mem_cons_self

/-- The left leaf: `p, atom 1 ⊢ atom 1, p`. -/
abbrev softU_su : SDer true (hardA :: softΓ) (Formula.atom 1 :: [hardA]) :=
  .ax (p := 0) (Γ := hardA :: softΓ) (Δ := [Formula.atom 1, hardA])
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The left premise of the discharged instance. -/
abbrev softU : SDer true softΓ (hardA :: softΔ) :=
  .sImpR (x := Formula.atom 0) (y := Formula.atom 1) (Δ := hardA :: softΔ)
    (Δ₁ := [hardA]) softU_hm softU_hsub softU_su

/-- The right principal lies in `softΔ`. -/
abbrev softV_hm : Formula.imp (Formula.atom 2) (Formula.atom 0) ∈ softΔ := by
  simp [softΔ]

/-- The right explicit tail is empty. -/
abbrev softV_hsub : ∀ c ∈ ([] : List Formula), c ∈ softΔ := by
  intro c hc
  simp at hc

/-- The right leaf: `atom 2, p, atom 1 ⊢ p`. -/
abbrev softV_sv : SDer true (Formula.atom 2 :: hardA :: softΓ) (hardA :: []) :=
  .ax (p := 0) (Γ := Formula.atom 2 :: hardA :: softΓ) (Δ := [hardA])
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self

/-- The right premise of the discharged instance. -/
abbrev softV : SDer true (hardA :: softΓ) softΔ :=
  .sImpR (x := Formula.atom 2) (y := Formula.atom 0) (Δ := softΔ) (Δ₁ := [])
    softV_hm softV_hsub softV_sv

/-- The discharged instance inhabits the surviving shape. -/
theorem soft_hardShape : HardShape softU softV := by
  refine ⟨[hardA], Formula.atom 1, Formula.atom 2, ([] : List Formula),
    List.mem_cons_self, by simp [hardA], by simp [hardA],
    by simp [softΓ], by simp [hardA, softΔ], ?_, ?_⟩
  · exact ⟨softU_hm, softU_hsub, List.mem_cons_self,
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact ⟨softV_hm, softV_hsub,
      List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- The discharged instance's conclusion is initial at the atom `1`. -/
theorem soft_discharge : Nonempty (Discharge true softΓ softΔ) :=
  ⟨.ax (p := 1) (by simp [softΓ]) (by simp [softΔ])⟩

/-- **The closed exit is inhabited inside `HardShape`.** -/
theorem soft_settled : Settled (SDer.sCut rfl softU softV) :=
  hardShape_settled_of_discharge soft_hardShape soft_discharge

/-! ## 1. The strong direction is false on the non-closed side

The redundant-tail member below concludes *the same sequent* as the weight-ten
residual: `[] ⊢ [p → q, r → p]`.  Its left explicit tail is `[p, r → p]` rather
than `[p]`, and that redundancy is exactly what a weight-three reconstruction
consumes. -/

/-- The redundant left explicit tail `[p, r → p]`: the cut atom plus the right
principal of the very cut. -/
abbrev redΔu : List Formula :=
  [hardA, Formula.imp (Formula.atom 2) (Formula.atom 0)]

/-- The redundant tail is a sub-context of `p :: Δ`. -/
abbrev redU_hsub : ∀ c ∈ redΔu, c ∈ hardA :: hardΔ := by
  intro c hc
  have hc' : c = hardA ∨ c = Formula.imp (Formula.atom 2) (Formula.atom 0) := by
    simpa [redΔu] using hc
  rcases hc' with rfl | rfl
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (by simp [hardΔ])

/-- The left leaf: `p ⊢ q, p, r → p`. -/
abbrev redU_su : SDer true (hardA :: hardΓ) (Formula.atom 1 :: redΔu) :=
  .ax (p := 0) (Γ := hardA :: hardΓ) (Δ := Formula.atom 1 :: redΔu)
    List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)

/-- The left premise with the redundant tail. -/
abbrev redU : SDer true hardΓ (hardA :: hardΔ) :=
  .sImpR (x := Formula.atom 0) (y := Formula.atom 1) (Δ := hardA :: hardΔ)
    (Δ₁ := redΔu) hardU_hm redU_hsub redU_su

/-- The redundant-tail member keeps the residual's right premise verbatim: its
conclusion is the residual's conclusion. -/
abbrev redV : SDer true (hardA :: hardΓ) hardΔ := hardV

theorem redU_weight : weight redU = 2 := by
  simp [redU, redU_su, weight]

theorem redV_weight : weight redV = 2 := by
  simp [redV, hardV_weight]

/-- **The redundant-tail member inhabits the surviving shape.**  Same cut atom,
same right premise, same conclusion as the residual; only the left explicit tail
differs. -/
theorem red_hardShape : HardShape redU redV := by
  refine ⟨redΔu, Formula.atom 1, Formula.atom 2, ([] : List Formula),
    List.mem_cons_self, by simp [hardA], by simp [hardA],
    hard_a_not_mem_left, hard_a_not_mem_right, ?_, ?_⟩
  · exact ⟨hardU_hm, redU_hsub, List.mem_cons_self,
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact ⟨hardV_hm, hardV_hsub,
      List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- The weight-three reconstruction: `→R` at `p → q` with tail `[r → p]` over a
`→R` at `r → p` with empty tail over the initial sequent `r, p ⊢ p`.  The tail
is the redundant element itself. -/
abbrev redW : SDer true hardΓ hardΔ :=
  .sImpR (x := Formula.atom 0) (y := Formula.atom 1) (Δ := hardΔ)
    (Δ₁ := [Formula.imp (Formula.atom 2) (Formula.atom 0)])
    (by simp [hardΔ])
    (by intro c hc; simp only [List.mem_singleton] at hc; subst hc; simp [hardΔ])
    (.sImpR (x := Formula.atom 2) (y := Formula.atom 0)
      (Δ := Formula.atom 1 :: [Formula.imp (Formula.atom 2) (Formula.atom 0)])
      (Δ₁ := ([] : List Formula))
      (by simp)
      (by intro c hc; simp at hc)
      (.ax (p := 0) (Γ := Formula.atom 2 :: hardA :: hardΓ)
        (Δ := [hardA]) (by simp [hardA, hardΓ]) (by simp)))

theorem redW_weight : weight redW = 3 := by
  simp [redW, weight]

theorem redW_cutCount : cutCount redW = 0 := by
  simp [redW]

theorem redCut_weight : weight (SDer.sCut rfl redU redV) = 10 := by
  rw [weight_sCut, redU_weight, redV_weight]

/-- **The redundant-tail member is settled.**  The reconstruction's only
explicit tail is `[r → p]`, and the cut node's own discipline already forces its
non-`p` formulas out of every tail, so the `NoCopy` transport is immediate;
`saturation` is trivial because the reconstruction is cut-free. -/
theorem red_settled : Settled (SDer.sCut rfl redU redV) := by
  refine settled_of_reduct (w := redW) ?_ ?_ redW_cutCount
  · rw [redW_weight, redCut_weight]
    omega
  · intro S hS c hcS
    have h1 := hS c hcS
    rw [noCopy_sCut_iff] at h1
    rw [noCopy_sImpR_iff] at h1 ⊢
    refine ⟨fun hc => h1.1.1 (List.mem_cons_of_mem _ hc), ?_⟩
    rw [noCopy_sImpR_iff]
    exact ⟨by simp, noCopy_ax.mpr trivial⟩

/-- **The strong direction `HardShape → ¬ Settled` is refuted** — on the
non-closed side. -/
theorem not_hardShape_all_residual :
    ¬ (∀ {Γ Δ : List Formula} {n : Nat}
        {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ},
        HardShape u v → ¬ Settled (SDer.sCut rfl u v)) := by
  intro H
  exact H red_hardShape red_settled

/-- **The two sides meet at one conclusion sequent**: `[] ⊢ [p → q, r → p]`
carries both a settled `HardShape` member (`redU`/`redV`) and the weight-ten
residual (`hardU`/`hardV`). -/
theorem same_conclusion_split :
    (HardShape redU redV ∧ Settled (SDer.sCut rfl redU redV)) ∧
      (HardShape hardU hardV ∧ CutResidual rfl hardU hardV) :=
  ⟨⟨red_hardShape, red_settled⟩, ⟨hard_shape, hard_cutResidual⟩⟩

/-- The opposite uniform verdict is also false: not every member settles. -/
theorem not_hardShape_all_settled :
    ¬ (∀ {Γ Δ : List Formula} {n : Nat}
        {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ},
        HardShape u v → Settled (SDer.sCut rfl u v)) := by
  intro H
  exact hard_cutResidual.not_settled (H hard_shape)

/-! ## 2. The residual family: rigidity-minimal atomic `HardShape` members

StripeSix §4's no-relocation argument is generalized: over the rigid two-principal
context `[p → atom m, atom k → p]`, the discipline "every explicit tail avoids
every formula other than `p`" forces every `→R` tail empty; the immediate
premise is then a singleton-atom sequent, where no rule applies. -/

/-! ### 2.1 The tail-minimal surviving shape

The discipline "every explicit tail avoids every formula other than the cut
atom" is exactly tail-minimality of the shape: the right explicit tail must be
empty and every element of the left one must be the cut atom.  `HardShapeMin`
packs that in, and §2.2 proves that over the rigid context the residual side is
*exactly* this family. -/

/-- **The tail-minimal surviving shape**: the surviving shape whose left
explicit tail consists of copies of the cut atom and whose right explicit tail
is empty.  Over a context missing the cut atom this is the minimal configuration
`[p]`/`[]` of the weight-ten residual. -/
def HardShapeMin {Γ Δ : List Formula} {n : Nat}
    (u : SDer true Γ (Formula.atom n :: Δ)) (v : SDer true (Formula.atom n :: Γ) Δ) :
    Prop :=
  ∃ (Δu : List Formula) (y z : Formula),
    (∀ c ∈ Δu, c = Formula.atom n) ∧ y ≠ Formula.atom n ∧ z ≠ Formula.atom n ∧
    Formula.atom n ∉ Γ ∧ Formula.atom n ∉ Δ ∧
    (∃ (hm : Formula.imp (Formula.atom n) y ∈ Formula.atom n :: Δ)
       (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: Δ)
       (hp : Formula.atom n ∈ Formula.atom n :: Γ)
       (hq : Formula.atom n ∈ y :: Δu),
       u = SDer.sImpR (x := Formula.atom n) (y := y) (Δ := Formula.atom n :: Δ)
         (Δ₁ := Δu) hm hsub (SDer.ax hp hq)) ∧
    (∃ (hm' : Formula.imp z (Formula.atom n) ∈ Δ)
       (hsub' : ∀ c ∈ ([] : List Formula), c ∈ Δ)
       (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
       (hq' : Formula.atom n ∈ Formula.atom n :: ([] : List Formula)),
       v = SDer.sImpR (x := z) (y := Formula.atom n) (Δ := Δ) (Δ₁ := []) hm' hsub'
         (SDer.ax hp' hq'))

/-- Every tail-minimal member is a surviving-shape member. -/
theorem hardShapeMin_hardShape {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShapeMin u v) : HardShape u v := by
  obtain ⟨Δu, y, z, htail, hya, hza, haΓ, haΔ, ⟨hm, hsub, hp, hq, rfl⟩,
    ⟨hm', hsub', hp', hq', rfl⟩⟩ := h
  have hmem : Formula.atom n ∈ Δu := by
    rcases List.mem_cons.mp hq with he | hin
    · exact absurd he.symm hya
    · exact hin
  exact ⟨Δu, y, z, [], hmem, hya, hza,
    haΓ, haΔ, ⟨hm, hsub, hp, hq, rfl⟩, ⟨hm', hsub', hp', hq', rfl⟩⟩

/-- **Tail-minimality implies the discipline.** -/
theorem hardShapeMin_avoidAllBut {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShapeMin u v) : AvoidAllBut (Formula.atom n) (SDer.sCut rfl u v) := by
  intro a ha
  obtain ⟨Δu, y, z, htail, hya, hza, haΓ, haΔ, ⟨hm, hsub, hp, hq, rfl⟩,
    ⟨hm', hsub', hp', hq', rfl⟩⟩ := h
  rw [noCopy_sCut_iff]
  refine ⟨?_, ?_⟩
  · rw [noCopy_sImpR_iff]
    refine ⟨?_, noCopy_ax.mpr trivial⟩
    intro hc
    exact ha (htail a hc)
  · rw [noCopy_sImpR_iff]
    exact ⟨by simp, noCopy_ax.mpr trivial⟩

/-- **The discipline forces tail-minimality.**  In a surviving-shape member whose
cut node obeys `AvoidAllBut (atom n)`, every element of the left explicit tail is
the cut atom and the right explicit tail is empty.  Combined with
`hardShapeMin_avoidAllBut`, over a context missing the cut atom the discipline
and tail-minimality are the same condition. -/
theorem hardShapeMin_of_avoidAllBut {Γ Δ : List Formula} {n : Nat}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) (hav : AvoidAllBut (Formula.atom n) (SDer.sCut rfl u v)) :
    HardShapeMin u v := by
  obtain ⟨Δu, y, z, Δv, hmem, hya, hza, haΓ, haΔ, ⟨hm, hsub, hp, hq, rfl⟩,
    ⟨hm', hsub', hp', hq', rfl⟩⟩ := h
  have htail : ∀ c ∈ Δu, c = Formula.atom n := by
    intro c hc
    rcases List.mem_cons.mp (hsub c hc) with he | hd
    · exact he
    · exfalso
      have hcne : c ≠ Formula.atom n := fun hceq => haΔ (hceq ▸ hd)
      have hn := ((noCopy_sCut_iff rfl _ _).mp (hav c hcne)).1
      exact ((noCopy_sImpR_iff (a := c)).mp hn).1 hc
  have hΔv : Δv = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro c hc
    have hcne : c ≠ Formula.atom n := fun hceq => haΔ (hceq ▸ hsub' c hc)
    have hn := ((noCopy_sCut_iff rfl _ _).mp (hav c hcne)).2
    exact ((noCopy_sImpR_iff (a := c)).mp hn).1 hc
  subst hΔv
  exact ⟨Δu, y, z, htail, hya, hza, haΓ, haΔ, ⟨hm, hsub, hp, hq, rfl⟩,
    ⟨hm', hsub', hp', hq', rfl⟩⟩

/-- The rigid two-principal right context `[atom n → atom m, atom k → atom n]`. -/
abbrev rigΔ (n m k : Nat) : List Formula :=
  [Formula.imp (Formula.atom n) (Formula.atom m),
    Formula.imp (Formula.atom k) (Formula.atom n)]

/-- Membership in the rigid context. -/
theorem mem_rigΔ_cases {n m k : Nat} {z : Formula} (h : z ∈ rigΔ n m k) :
    z = Formula.imp (Formula.atom n) (Formula.atom m) ∨
      z = Formula.imp (Formula.atom k) (Formula.atom n) := by
  simpa [rigΔ] using h

/-- The cut atom is not a member of the rigid context: both members are
implications. -/
theorem not_mem_rigΔ_atom (n m k : Nat) : Formula.atom n ∉ rigΔ n m k := by
  intro h
  rcases mem_rigΔ_cases h with h' | h' <;> cases h'

/-- The canonical left principal lies in `p :: rigΔ n m k`. -/
abbrev rigU_hm (n m k : Nat) :
    Formula.imp (Formula.atom n) (Formula.atom m) ∈ Formula.atom n :: rigΔ n m k := by
  simp [rigΔ]

/-- The canonical left explicit tail is the singleton `[p]`. -/
abbrev rigU_hsub (n m k : Nat) :
    ∀ c ∈ [Formula.atom n], c ∈ Formula.atom n :: rigΔ n m k := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  exact List.mem_cons_self

/-- The canonical left leaf: `p ⊢ atom m, p`. -/
abbrev rigU_su (n m k : Nat) :
    SDer true (Formula.atom n :: []) (Formula.atom m :: [Formula.atom n]) :=
  .ax (p := n) (by simp) (by simp)

/-- The canonical left premise. -/
abbrev rigU (n m k : Nat) : SDer true [] (Formula.atom n :: rigΔ n m k) :=
  .sImpR (x := Formula.atom n) (y := Formula.atom m) (Δ := Formula.atom n :: rigΔ n m k)
    (Δ₁ := [Formula.atom n]) (rigU_hm n m k) (rigU_hsub n m k) (rigU_su n m k)

/-- The canonical right principal lies in `rigΔ n m k`. -/
abbrev rigV_hm (n m k : Nat) :
    Formula.imp (Formula.atom k) (Formula.atom n) ∈ rigΔ n m k := by
  simp [rigΔ]

/-- The canonical right explicit tail is empty. -/
abbrev rigV_hsub (n m k : Nat) :
    ∀ c ∈ ([] : List Formula), c ∈ rigΔ n m k := by
  intro c hc
  simp at hc

/-- The canonical right leaf: `atom k, p ⊢ p`. -/
abbrev rigV_sv (n m k : Nat) :
    SDer true (Formula.atom k :: Formula.atom n :: []) (Formula.atom n :: []) :=
  .ax (p := n) (by simp) (by simp)

/-- The canonical right premise. -/
abbrev rigV (n m k : Nat) : SDer true (Formula.atom n :: []) (rigΔ n m k) :=
  .sImpR (x := Formula.atom k) (y := Formula.atom n) (Δ := rigΔ n m k)
    (Δ₁ := []) (rigV_hm n m k) (rigV_hsub n m k) (rigV_sv n m k)

theorem rigU_weight (n m k : Nat) : weight (rigU n m k) = 2 := by
  simp [rigU, rigU_su, weight]

theorem rigV_weight (n m k : Nat) : weight (rigV n m k) = 2 := by
  simp [rigV, rigV_sv, weight]

/-- The canonical member's cut node weighs ten. -/
theorem rigCut_weight (n m k : Nat) :
    weight (SDer.sCut rfl (rigU n m k) (rigV n m k)) = 10 := by
  rw [weight_sCut, rigU_weight, rigV_weight]

/-- **Every canonical member inhabits the surviving shape**, for every `n` and
every `m ≠ n`, `k ≠ n`. -/
theorem rig_hardShape {n m k : Nat} (hmn : m ≠ n) (hkn : k ≠ n) :
    HardShape (rigU n m k) (rigV n m k) := by
  refine ⟨[Formula.atom n], Formula.atom m, Formula.atom k, ([] : List Formula),
    List.mem_cons_self, by simp [hmn], by simp [hkn], by simp,
    not_mem_rigΔ_atom n m k, ?_, ?_⟩
  · exact ⟨rigU_hm n m k, rigU_hsub n m k, List.mem_cons_self,
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact ⟨rigV_hm n m k, rigV_hsub n m k,
      List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- **The canonical member is tail-minimal**: its left explicit tail is `[p]`
and its right explicit tail is empty. -/
theorem rig_hardShapeMin {n m k : Nat} (hmn : m ≠ n) (hkn : k ≠ n) :
    HardShapeMin (rigU n m k) (rigV n m k) := by
  refine ⟨[Formula.atom n], Formula.atom m, Formula.atom k, ?_, by simp [hmn],
    by simp [hkn], by simp, not_mem_rigΔ_atom n m k, ?_, ?_⟩
  · intro c hc
    exact List.mem_singleton.mp hc
  · exact ⟨rigU_hm n m k, rigU_hsub n m k, List.mem_cons_self,
      List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
  · exact ⟨rigV_hm n m k, rigV_hsub n m k,
      List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, rfl⟩

/-- **The canonical cut node obeys the tail discipline**: every explicit tail
avoids every formula other than the cut atom `p`.  Both tails are minimal
(`[p]` and `[]`). -/
theorem rig_avoidAllBut (n m k : Nat) :
    AvoidAllBut (Formula.atom n) (SDer.sCut rfl (rigU n m k) (rigV n m k)) := by
  intro a ha
  rw [noCopy_sCut_iff]
  refine ⟨?_, ?_⟩
  · rw [noCopy_sImpR_iff]
    exact ⟨by simpa using ha, noCopy_ax.mpr trivial⟩
  · rw [noCopy_sImpR_iff]
    exact ⟨by simp, noCopy_ax.mpr trivial⟩

/-- **No disciplined cut-free derivation of the rigid conclusion.**  The root is
`→R` (the left context is empty, and the rigid context has no box), and the
discipline forces its tail empty because every member of the rigid context is an
implication, hence differs from the cut atom.  The immediate premise is then
`p ⊢ atom m` or `atom k ⊢ p`: a singleton-atom sequent with distinct atoms, where
no rule applies. -/
theorem no_cutfree_avoidAllBut_rigΔ {n m k : Nat} (hmn : m ≠ n) (hkn : k ≠ n) :
    ¬ ∃ s : SDer true [] (rigΔ n m k),
      cutCount s = 0 ∧ AvoidAllBut (Formula.atom n) s := by
  rintro ⟨s, hcut, hav⟩
  cases s with
  | ax hp hq => simp at hp
  | botL hb => simp at hb
  | sImpL hm hsub s1 s2 => simp at hm
  | sFour hm hsub s0 => simp [rigΔ] at hm
  | sT hm hsub s0 => simp at hm
  | sMon h1 h2 hsub s1 s2 s3 => simp at h1
  | sD1 h1 hsub s0 => simp at h1
  | sD2 h1 h2 hsub s1 s2 s3 => simp at h1
  | sCut hc u v =>
      rw [cutCount_sCut] at hcut
      omega
  | sImpR hm hsub s0 =>
      rename_i Δ₁ x y
      rw [cutCount_sImpR] at hcut
      have hΔ₁ : Δ₁ = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro c hc
        have hcne : c ≠ Formula.atom n := by
          intro he
          exact not_mem_rigΔ_atom n m k (he ▸ hsub c hc)
        exact ((noCopy_sImpR_iff (a := c) (hm := hm) (hsub := hsub) (s := s0)).mp
          (hav c hcne)).1 hc
      subst hΔ₁
      rcases mem_rigΔ_cases hm with hxy | hxy
      · cases hxy
        exact no_der_of_singleton_atoms
          (fun he => hmn (by cases he; rfl)) s0 hcut
      · cases hxy
        exact no_der_of_singleton_atoms (n := k) (m := n)
          (fun he => hkn (by cases he; rfl)) s0 hcut

/-- **The exact residual side inside the rigid context**: *every* `HardShape`
member over `[atom n → atom m, atom k → atom n]`, with empty left context and
with the tail discipline, is a residual — independently of the membership
proofs and of the shape's witnesses.  By `hardShapeMin_of_avoidAllBut` the
discipline says exactly that every element of the left explicit tail is the cut
atom and the right explicit tail is empty, i.e. that the member is tail-minimal;
`hardShapeMin_cutResidual` is the same statement in that form. -/
theorem hardShape_cutResidual_of_minimal {n m k : Nat} (hmn : m ≠ n) (hkn : k ≠ n)
    {u : SDer true [] (Formula.atom n :: rigΔ n m k)}
    {v : SDer true (Formula.atom n :: []) (rigΔ n m k)}
    (h : HardShape u v)
    (hav : AvoidAllBut (Formula.atom n) (SDer.sCut rfl u v)) :
    CutResidual rfl u v where
  not_closed := not_discharge_nil
  no_rebuild := by
    intro R hS
    have havR : AvoidAllBut (Formula.atom n) R.der := by
      intro a ha
      have hall : NoCopyAll [a] (SDer.sCut rfl u v) := by
        intro c hc
        rw [List.mem_singleton] at hc
        rw [hc]
        exact hav a ha
      exact R.noCopyAll [a] hall a (List.mem_singleton_self a)
    obtain ⟨s, hcut, hav', -⟩ := exists_cutfree_avoidAllBut_of_settled hS havR
    exact no_cutfree_avoidAllBut_rigΔ hmn hkn ⟨s, hcut, hav'⟩

/-- **The tail-minimal members over the rigid context are exactly the proved
residuals**: every `HardShapeMin` member over `[atom n → atom m, atom k → atom n]`
is a residual, for every `n`, `m ≠ n`, `k ≠ n`. -/
theorem hardShapeMin_cutResidual {n m k : Nat} (hmn : m ≠ n) (hkn : k ≠ n)
    {u : SDer true [] (Formula.atom n :: rigΔ n m k)}
    {v : SDer true (Formula.atom n :: []) (rigΔ n m k)}
    (h : HardShapeMin u v) : CutResidual rfl u v :=
  hardShape_cutResidual_of_minimal hmn hkn (hardShapeMin_hardShape h)
    (hardShapeMin_avoidAllBut h)
/-- **The canonical member is a residual** for every `n`, `m ≠ n`, `k ≠ n`.  A
settled relocation target inherits the tail discipline and would cut down to a
disciplined cut-free derivation, which §2 rules out. -/
theorem rig_cutResidual {n m k : Nat} (hmn : m ≠ n) (hkn : k ≠ n) :
    CutResidual rfl (rigU n m k) (rigV n m k) :=
  hardShapeMin_cutResidual hmn hkn (rig_hardShapeMin hmn hkn)

/-- The canonical member is not settled. -/
theorem rig_not_settled {n m k : Nat} (hmn : m ≠ n) (hkn : k ≠ n) :
    ¬ Settled (SDer.sCut rfl (rigU n m k) (rigV n m k)) :=
  (rig_cutResidual hmn hkn).not_settled


/-- The named weight-ten instance is tail-minimal: its explicit tails are `[p]`
and `[]`. -/
theorem hard_shapeMin : HardShapeMin hardU hardV :=
  hardShapeMin_of_avoidAllBut hard_shape hardCut_avoidAllBut

/-! ## 3. The seventh rung, assembled -/

/-- **The seventh rung.**  The settled/residual split inside `HardShape` is
proper and tail-sensitive:

* every member is settled or of the residual shape, and settledness is exactly a
  discharged conclusion or a settled relocation target;
* the closed exit is inhabited (`softU`/`softV`);
* the non-closed exit is inhabited over the residual's *own* conclusion: the
  redundant-tail member `redU`/`redV` settles while `hardU`/`hardV` is a
  residual, so the strong direction `HardShape → ¬ Settled` fails;
* the residual side is a two-parameter family plus an arbitrary separated
  atom-implication context: the canonical member over
  `[atom n → atom m, atom k → atom n]` is a residual for every `n`, `m ≠ n`,
  `k ≠ n`, and every `HardShapeMin` member over that context is a residual;
* the tail discipline and tail-minimality coincide inside `HardShape`, and the
  named instance is tail-minimal.

The named weight-ten instance is the `(n, m, k) = (0, 1, 2)` case
(`hardΔ = rigΔ 0 1 2`). -/
theorem stripe_seven_exact :
    (∀ {Γ Δ : List Formula} {n : Nat} {u : SDer true Γ (Formula.atom n :: Δ)}
        {v : SDer true (Formula.atom n :: Γ) Δ}, HardShape u v →
      (Settled (SDer.sCut rfl u v) ↔
        Nonempty (Discharge true Γ Δ) ∨
          ∃ R : RelocStep (SDer.sCut rfl u v), Settled R.der)) ∧
      (∀ {Γ Δ : List Formula} {n : Nat} {u : SDer true Γ (Formula.atom n :: Δ)}
        {v : SDer true (Formula.atom n :: Γ) Δ}, HardShape u v →
        Settled (SDer.sCut rfl u v) ∨ CutResidual rfl u v) ∧
      (HardShape softU softV ∧ Settled (SDer.sCut rfl softU softV)) ∧
      (HardShape redU redV ∧ Settled (SDer.sCut rfl redU redV) ∧
        ¬ Nonempty (Discharge true hardΓ hardΔ)) ∧
      (HardShape hardU hardV ∧ CutResidual rfl hardU hardV) ∧
      (∀ {n m k : Nat}, m ≠ n → k ≠ n →
        CutResidual rfl (rigU n m k) (rigV n m k)) ∧
      (∀ {n m k : Nat}, m ≠ n → k ≠ n →
        ∀ {u : SDer true [] (Formula.atom n :: rigΔ n m k)}
          {v : SDer true (Formula.atom n :: []) (rigΔ n m k)},
          HardShapeMin u v → CutResidual rfl u v) ∧
      HardShapeMin hardU hardV ∧
      (∀ {Γ Δ : List Formula} {n : Nat}
        {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ},
        HardShape u v → AvoidAllBut (Formula.atom n) (SDer.sCut rfl u v) →
          HardShapeMin u v) :=
  ⟨fun h => hardShape_settled_iff h,
    fun h => hardShape_settled_or_residual h,
    ⟨soft_hardShape, soft_settled⟩,
    ⟨red_hardShape, red_settled, hard_not_closed⟩,
    ⟨hard_shape, hard_cutResidual⟩,
    fun hmn hkn => rig_cutResidual hmn hkn,
    fun hmn hkn _ _ h => hardShapeMin_cutResidual hmn hkn h,
    hard_shapeMin,
    fun h hav => hardShapeMin_of_avoidAllBut h hav⟩

end Scripture.Vedic.GbMDLStripeSeven
