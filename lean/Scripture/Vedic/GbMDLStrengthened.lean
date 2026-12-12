import Scripture.Vedic.GbMDLCopyRows
import Scripture.Vedic.GbMDLObligationPairs

/-!
# Layer 3 — GbMDL: the strengthened induction — the copying rows' tail discipline
threaded through the frontier

`GbMDLCopyRows` pinned the three re-firing copying rows (left `→L`, left `T`,
right `→R`) to *two* ingredients each: the residual at the strictly smaller
inner cuts (`MergeStepUpTo k n`, the same cut formula at the same rank equation)
and the **tail discipline** at the commutant — `S ∩ (T ++ Γ) = ∅`, resp.
`S ∩ (Δ ++ Δ₁) = ∅`, which, since `T ⊆ Γ` and `Δ₁ ⊆ Δ`, is exactly the
*one-sided context avoidance* `Avoid S Γ` (left rows) / `Avoid S Δ` (right row).
The discipline is not implied by the row data: the canonical commutant loses the
component (`leftImpL_commutation_obstructed`, `leftT_commutation_obstructed`,
`rightImpR_commutation_obstructed`).

This module runs the **strengthened induction** the copy-row analysis calls for:
the discipline is carried as part of the induction invariant, so that the three
rows become instances of the frontier-minus-discipline instead of residual rows.
The module also kernel-checks exactly how far the invariant can be pushed.

## What is proved

### §1. The one-sided discipline

* `Avoid S A` — the component list `S` is outside the context list `A`; this is
  the exact hypothesis of the three re-firing rows (`Avoid S Γ` for `→L`/`T`,
  `Avoid S Δ` for `→R`), and it is *weaker* than the two-sided conclusion-side
  component `GbMDLNestedCut.SeqAvoid` (`avoid_of_seqAvoid_left`/`_right`,
  `seqAvoid_of_avoid`).
* `avoid_append_iff`, `avoid_of_sub` — its structural theory: merging of
  contexts and the passage to sub-contexts (which turns `Avoid S Γ` into the
  rows' literal tails `T ++ Γ`, `Δ ++ Δ₁`).

### §2. The row shapes and the disciplined-row class

* `RefireLeft a L` / `RefireRight a R` — the *live-use* copying shapes at the
  left `→L` / `T` and the right `→R` roots (the shape disjunction of the copy
  rows' live-use condition `Uses`).
* `NestedLeftRow` / `NestedRightRow` — the two nested-cut shapes together with
  their sibling closure `NoCopyAll (sub b)` (the `R`/`L` premise side).
* `CopyRowDisciplined S Γ Δ a L R` — the union of the five shapes **with** the
  discipline each row closure consumes: `Avoid S Γ` (left re-fire rows),
  `Avoid S Δ` (right re-fire row), the sibling closure (nested rows).

### §3. The five rows close under their discipline

The `GbMDLCopyRows` theorems with the tail rebuilt from `Avoid`:
`leftImpL_row_of_avoid`, `leftT_row_of_avoid`, `rightImpR_row_of_avoid`, and the
`SeqAvoid` corollaries `*_row_of_seqAvoid`.  The two nested rows
(`leftCut_row_of_inner_of_subB`, `rightCut_row_of_inner_of_subB`) are consumed
verbatim from the sibling module, now at the *same* size induction.

### §4. The strengthened frontier, its exactness, and the induction

* `FrontierTailMinusCopy k` — the frontier with **all five disciplined rows
  removed**: it is `GbMDLObligationPairs.FrontierCutMinusObligation` with the
  extra hypothesis `¬ CopyRowDisciplined S Γ Δ a L R`, and its remaining content
  is exactly (i) the five copying rows *when their discipline fails*
  (`S ∩ Γ ≠ ∅` / `S ∩ Δ ≠ ∅` / `¬ NoCopyAll (sub b)` on the sibling), and (ii)
  the deletable cuts outside `AllDel`.
* `cutStepUpTo_all_of_frontierTail` — **the strengthened induction**: for a
  fixed rank `k`, every cut node of size `≤ n` reduces, by induction on `n`.
  The non-copy rows are dispatched node-wise (contraction, deletion class,
  implication/box principal pairs, obligation-root pairs) or handed to the
  frontier; the three re-firing rows consume their `Avoid` discipline and the
  flattened residual `MergeStepUpTo k n` at the strictly smaller inner nodes
  (`mergeStepUpTo_of_cutStepUpTo` at the induction hypothesis); the two nested
  rows consume their sibling closure and the same inner residual.
* `cutDeletion_of_frontierTail` and `satClSStep_all_of_frontierTail` — hence the
  strengthened frontier implies the component-carrying rank step at every rank.
* `frontierTail_of_satClSStep` — the converse: the step gives every frontier
  instance.  `satClSStep_all_iff_frontierTail` is the exact reduction.
* `frontierTail_of_frontierMinusObligation` — inclusion: the refined frontier
  is a *restriction* of `FrontierCutMinusObligation` (fewer obligations).
* `SatClSStepTail k` — the strengthened step carrying the conclusion-side
  invariant `SeqAvoid`: it produces a rank-`k` reduct which again satisfies
  `SeqAvoid` at the same conclusion.  `satClSStepTail_of_satClSStep`: the plain
  step implies the strengthened one; `satClSStepTail_all_of_frontierTail`: the
  strengthened step is a theorem of the refined frontier.
* `satClSStep_all_iff_frontierMinusObligation_and_frontierTail` — the endgame
  restated through both equivalences (this module's and
  `GbMDLObligationPairs.satClSStep_all_iff_frontierMinusObligation`).
* `seqAvoid_of_avoid_univ`, `satClSStep_avoid_univ_of_tail` — the sub-fragment
  on which the invariant is automatic: a component disjoint from the sequent's
  subformula universe satisfies `SeqAvoid`, so the strengthened step settles the
  disjoint-universe fragment at every rank without the frontier.
* `gderiv_of_frontierTail`, `gderiv_cut_elimination_of_frontierTail` — the
  syntactic endforms from the refined frontier.

### §5. Where the invariant breaks, exactly

The discipline `SeqAvoid` cannot be threaded *through the cut rule*: the cut
places the cut formula at the head of both premise conclusions while the
component grows by `sub a`, and `a ∈ sub a`.

* `seqAvoid_premise_left_impossible`, `seqAvoid_premise_right_impossible` —
  `¬ SeqAvoid (S ++ sub a) Γ (a :: Δ)` and `¬ SeqAvoid (S ++ sub a) (a :: Γ) Δ`:
  the invariant is *never* available at a cut's premises.
* `satClS_not_seqAvoid` — `SatClS` does not imply the discipline, so the plain
  step cannot be obtained by dropping it (`satClSStepTail_of_satClSStep` is the
  only implication; the reverse is unobtainable this way).
* `obsS`/`obsΓ`/`obsΔ`/`obsT`/`obsP1`/`obsP2`/`obsR` — an inhabited live-use
  left `→L` row: `refireRow_discipline_not_implied` shows `Uses a P2` holds, the
  component meets the context (`∃ z ∈ S ∩ Γ`), and the canonical commutant loses
  `NoCopyAll S`; `refireRow_disciplined_witness` shows the disciplined class is
  inhabited too, so the refinement is not vacuous.

## What remains, exactly

The three re-firing copying rows are **closed whenever their one-sided tail
discipline holds** (`Avoid S Γ` / `Avoid S Δ`), and the two nested-cut rows
whenever the sibling side carries `NoCopyAll (sub b)`; the strengthened
induction threads all five at the same rank equation and at strictly smaller
nodes (`cutStepUpTo_all_of_frontierTail`), and the frontier shrinks exactly to
`FrontierTailMinusCopy` (`satClSStep_all_iff_frontierTail`), i.e. to the five
copying rows *with their discipline failing* together with the deletable cuts
outside `AllDel`.  The discipline is not implied by the row data, and it cannot
be threaded through the cut rule (`seqAvoid_premise_left_impossible`), so the
`S ∩ Γ ≠ ∅` / `S ∩ Δ ≠ ∅` half of the three re-firing rows and the
`¬ NoCopyAll (sub b)` half of the two nested rows remain the frontier's content.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLStrengthened

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLEndgame
open Scripture.Vedic.GbMDLCopyRows
open Scripture.Vedic.GbMDLObligationPairs

/-! ## 1. The one-sided tail discipline -/

/-- `Avoid S A`: every formula of the component list `S` is outside the context
list `A`.  This is the exact hypothesis of the three re-firing rows: `Avoid S Γ`
for the left `→L` / `T` rows (their literal tails `T ++ Γ` are inside `Γ`) and
`Avoid S Δ` for the right `→R` row (its tail `Δ ++ Δ₁` is inside `Δ`). -/
def Avoid (S A : List Formula) : Prop := ∀ z ∈ S, z ∉ A

/-- The one-sided discipline on a concatenation. -/
theorem avoid_append_iff {S A B : List Formula} :
    Avoid S (A ++ B) ↔ Avoid S A ∧ Avoid S B := by
  constructor
  · intro h
    exact ⟨fun z hz hmem => h z hz (List.mem_append_left _ hmem),
      fun z hz hmem => h z hz (List.mem_append_right _ hmem)⟩
  · rintro ⟨hA, hB⟩ z hz hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact hA z hz hmem
    · exact hB z hz hmem

/-- Passage to a sub-context. -/
theorem avoid_of_sub {S A B : List Formula} (hsub : ∀ z ∈ B, z ∈ A) (h : Avoid S A) :
    Avoid S B := fun z hz hmem => h z hz (hsub z hmem)

/-- The discipline is vacuous at the empty context. -/
theorem avoid_nil {S : List Formula} : Avoid S [] := fun _ _ hmem => by simp at hmem

/-- The empty component satisfies every discipline. -/
theorem avoid_nil_left {A : List Formula} : Avoid [] A := fun _ hz _ => by simp at hz

/-- The left half of the two-sided conclusion-side component. -/
theorem avoid_of_seqAvoid_left {S Γ Δ : List Formula} (h : SeqAvoid S Γ Δ) : Avoid S Γ :=
  fun z hz => (h z hz).1

/-- The right half of the two-sided conclusion-side component. -/
theorem avoid_of_seqAvoid_right {S Γ Δ : List Formula} (h : SeqAvoid S Γ Δ) : Avoid S Δ :=
  fun z hz => (h z hz).2

/-- The two-sided component assembled from the two one-sided disciplines. -/
theorem seqAvoid_of_avoid {S Γ Δ : List Formula} (hΓ : Avoid S Γ) (hΔ : Avoid S Δ) :
    SeqAvoid S Γ Δ := fun z hz => ⟨hΓ z hz, hΔ z hz⟩

/-! ## 2. The copying-row shapes and the disciplined-row class -/

/-- The left premise of a live-use copying row: the root is `→L` with the cut
formula used in a premise, or `T` with the cut formula used in its premise. -/
def RefireLeft (a : Formula) {Γ Δ : List Formula} (L : SDer true Γ (a :: Δ)) : Prop :=
  (∃ (T : List Formula) (x y : Formula) (hm : Formula.imp x y ∈ Γ)
      (hsub : ∀ z ∈ T, z ∈ Γ) (P1 : SDer true T (x :: a :: Δ))
      (P2 : SDer true (y :: T) (a :: Δ)),
      L = SDer.sImpL hm hsub P1 P2 ∧ (Uses a P1 ∨ Uses a P2))
  ∨ (∃ (T : List Formula) (b : Formula) (hm : Formula.box b ∈ Γ)
      (hsub : ∀ z ∈ T, z ∈ Γ) (B : SDer true (b :: T) (a :: Δ)),
      L = SDer.sT hm hsub B ∧ Uses a B)

/-- The right premise of the live-use copying row at `→R`. -/
def RefireRight (a : Formula) {Γ Δ : List Formula} (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (Δ₁ : List Formula) (x y : Formula) (hm : Formula.imp x y ∈ Δ)
    (hsub : ∀ z ∈ Δ₁, z ∈ Δ) (Q : SDer true (x :: a :: Γ) (y :: Δ₁)),
    R = SDer.sImpR hm hsub Q ∧ Uses a Q

/-- The nested-cut shape on the left, together with its sibling closure. -/
def NestedLeftRow (a : Formula) {Γ Δ : List Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (b : Formula) (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ)),
    L = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v) ∧ NoCopyAll (sub b) R

/-- The nested-cut shape on the right, together with its sibling closure. -/
def NestedRightRow (a : Formula) {Γ Δ : List Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (b : Formula) (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ),
    R = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v) ∧ NoCopyAll (sub b) L

/-- **The disciplined-row class**: the five live copying rows together with the
discipline each of their closures consumes.  These are exactly the rows the
strengthened induction closes at the node; the frontier is taken to exclude
them. -/
def CopyRowDisciplined (S Γ Δ : List Formula) (a : Formula)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  (RefireLeft a L ∧ Avoid S Γ) ∨ (RefireRight a R ∧ Avoid S Δ)
    ∨ NestedLeftRow a L R ∨ NestedRightRow a L R

/-! ## 3. The five rows close under their discipline -/

/-- **The left `→L` row, closed under the one-sided discipline `Avoid S Γ`.**
The literal tail `T ++ Γ` of the re-fired node is inside `Γ`. -/
theorem leftImpL_row_of_avoid {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (hL : scrk (SDer.sImpL hm hsub P1 P2) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a P1 ∨ Uses a P2)
    (hav : Avoid S Γ)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (leftImpLCut₁ P1 R) ≤ n)
    (hs2 : ssize (leftImpLCut₂ P2 R) ≤ n) :
    RowReduct S k Γ Δ :=
  leftImpL_row_of_inner_of_tail hm hsub P1 P2 R hS hL hR hrank huse
    (fun z hz hmem => by
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact avoid_of_sub hsub hav z hz hmem
      · exact hav z hz hmem) H hs1 hs2

/-- **The left `T` row, closed under `Avoid S Γ`.** -/
theorem leftT_row_of_avoid {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (hL : scrk (SDer.sT hm hsub B) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a B)
    (hav : Avoid S Γ)
    (H : MergeStepUpTo k n) (hs : ssize (leftTCut B R) ≤ n) :
    RowReduct S k Γ Δ :=
  leftT_row_of_inner_of_tail hm hsub B R hS hL hR hrank huse
    (fun z hz hmem => by
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact avoid_of_sub hsub hav z hz hmem
      · exact hav z hz hmem) H hs

/-- **The right `→R` row, closed under `Avoid Ŝ Δ`.** -/
theorem rightImpR_row_of_avoid {S : List Formula} {k n : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a Q)
    (hav : Avoid S Δ)
    (H : MergeStepUpTo k n) (hs : ssize (rightImpRCut L Q) ≤ n) :
    RowReduct S k Γ Δ :=
  rightImpR_row_of_inner_of_tail hm hsub Q L hS hL hR hrank huse
    (fun z hz hmem => by
      rcases List.mem_append.mp hmem with hmem | hmem
      · exact hav z hz hmem
      · exact avoid_of_sub hsub hav z hz hmem) H hs

/-- The left `→L` row under the two-sided conclusion-side invariant. -/
theorem leftImpL_row_of_seqAvoid {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (hL : scrk (SDer.sImpL hm hsub P1 P2) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a P1 ∨ Uses a P2)
    (hav : SeqAvoid S Γ Δ)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (leftImpLCut₁ P1 R) ≤ n)
    (hs2 : ssize (leftImpLCut₂ P2 R) ≤ n) :
    RowReduct S k Γ Δ :=
  leftImpL_row_of_avoid hm hsub P1 P2 R hS hL hR hrank huse
    (avoid_of_seqAvoid_left hav) H hs1 hs2

/-- The left `T` row under the two-sided invariant. -/
theorem leftT_row_of_seqAvoid {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (hL : scrk (SDer.sT hm hsub B) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a B)
    (hav : SeqAvoid S Γ Δ)
    (H : MergeStepUpTo k n) (hs : ssize (leftTCut B R) ≤ n) :
    RowReduct S k Γ Δ :=
  leftT_row_of_avoid hm hsub B R hS hL hR hrank huse
    (avoid_of_seqAvoid_left hav) H hs

/-- The right `→R` row under the two-sided invariant. -/
theorem rightImpR_row_of_seqAvoid {S : List Formula} {k n : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a Q)
    (hav : SeqAvoid S Γ Δ)
    (H : MergeStepUpTo k n) (hs : ssize (rightImpRCut L Q) ≤ n) :
    RowReduct S k Γ Δ :=
  rightImpR_row_of_avoid hm hsub Q L hS hL hR hrank huse
    (avoid_of_seqAvoid_right hav) H hs

/-! ## 4. The strengthened frontier, its exactness, and the induction -/

/-- **The frontier with all five disciplined copying rows removed.**  This is
`FrontierCutMinusObligation` plus the hypothesis that the cut node is not one of
the five rows in its disciplined form.  Its remaining content is the five rows
*with their discipline failing*, and the deletable cuts outside `AllDel`. -/
def FrontierTailMinusCopy (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      ¬ (DelCut L R ∧ AllDel L ∧ AllDel R) →
      a ∉ Γ → a ∉ Δ → ¬ PrincipalPairImpBox a L R →
      ¬ ObligationRootPair Γ Δ a L R →
      ¬ CopyRowDisciplined S Γ Δ a L R →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The strengthened induction.**  For a fixed rank `k`, every cut node of
size at most `n` has its rank-`k` reduct: the five disciplined rows are closed
by their row theorems (the three re-firing rows consuming `Avoid`, the two
nested rows their sibling closure) with the inner residual
`MergeStepUpTo k n` supplied by the induction hypothesis at strictly smaller
nodes; every other row is dispatched node-wise or handed to the strengthened
frontier. -/
theorem cutStepUpTo_all_of_frontierTail {k : Nat} (H : FrontierTailMinusCopy k) :
    ∀ n, CutStepUpTo k n := by
  intro n
  induction n with
  | zero =>
      intro S Γ Δ a L R hsz _ _ _ _
      exfalso
      have hpos := ssize_pos (SDer.sCut rfl L R)
      omega
  | succ n ih =>
      intro S Γ Δ a L R hsz hS hL hR hrank
      have hmerge : MergeStepUpTo k n := mergeStepUpTo_of_cutStepUpTo ih
      by_cases haΓ : a ∈ Γ
      · exact cutDeletion_of_contraction_left rfl L R hS hR haΓ
      by_cases haΔ : a ∈ Δ
      · exact cutDeletion_of_contraction_right rfl L R hS hL haΔ
      by_cases hdel : DelCut L R ∧ AllDel L ∧ AllDel R
      · exact cutDeletion_of_delCut rfl L R hS hL hR hdel.1 hdel.2.1 hdel.2.2
      by_cases hpp : PrincipalPairImpBox a L R
      · exact principalPair_reduct rfl L R hS hL hR hrank haΓ haΔ hpp
      by_cases hob : ObligationRootPair Γ Δ a L R
      · exact obligationRootPair_reduct rfl L R hS hL hR hrank hob
      by_cases hcd : CopyRowDisciplined S Γ Δ a L R
      · rcases hcd with ⟨hcopy, hav⟩ | ⟨hcopy, hav⟩ | hn | hn
        · rcases hcopy with ⟨T, x, y, hm, hsub, P1, P2, rfl, huse⟩
            | ⟨T, b, hm, hsub, B, rfl, huse⟩
          · exact leftImpL_row_of_avoid hm hsub P1 P2 R hS hL hR hrank huse hav hmerge
              (by
                simp only [leftImpLCut₁, ssize_merge, ssize_congr]
                simp only [ssize_sCut, ssize_sImpL] at hsz
                have hpos := ssize_pos P2
                omega)
              (by
                simp only [leftImpLCut₂, ssize_merge]
                simp only [ssize_sCut, ssize_sImpL] at hsz
                have hpos := ssize_pos P1
                omega)
          · exact leftT_row_of_avoid hm hsub B R hS hL hR hrank huse hav hmerge
              (by
                simp only [leftTCut, ssize_merge]
                simp only [ssize_sCut, ssize_sT] at hsz
                omega)
        · rcases hcopy with ⟨Δ₁, x, y, hm, hsub, Q, rfl, huse⟩
          · exact rightImpR_row_of_avoid hm hsub Q L hS hL hR hrank huse hav hmerge
              (by
                simp only [rightImpRCut, ssize_merge, ssize_congr]
                simp only [ssize_sCut, ssize_sImpR] at hsz
                omega)
        · rcases hn with ⟨b, hc', u, v, rfl, huse, hB⟩
          · exact leftCut_row_of_inner_of_subB hc' u v R hS hL hR hrank huse hB hmerge
              (by
                simp only [leftCutCut₁, ssize_merge, ssize_congr]
                simp only [ssize_sCut] at hsz
                have hpos := ssize_pos v
                omega)
              (by
                simp only [leftCutCut₂, ssize_merge]
                simp only [ssize_sCut] at hsz
                have hpos := ssize_pos u
                omega)
        · rcases hn with ⟨b, hc', u, v, rfl, huse, hB⟩
          · exact rightCut_row_of_inner_of_subB hc' u v L hS hL hR hrank huse hB hmerge
              (by
                simp only [rightCutCut₁, ssize_congr, ssize_merge]
                simp only [ssize_sCut] at hsz
                have hpos := ssize_pos v
                omega)
              (by
                simp only [rightCutCut₂, ssize_congr, ssize_merge]
                simp only [ssize_sCut] at hsz
                have hpos := ssize_pos u
                omega)
      · exact H S rfl L R hS hL hR hrank hdel haΓ haΔ hpp hob hcd

/-- The rank step at a cut node, from the strengthened frontier. -/
theorem cutDeletion_of_frontierTail {k : Nat} (H : FrontierTailMinusCopy k) :
    CutDeletion k := by
  intro S Γ Δ a hc L R hS hL hR hrank
  have hSe : SatClS S (SDer.sCut rfl L R) := by
    rw [Subsingleton.elim hc rfl] at hS
    exact hS
  have hsz : ssize (SDer.sCut rfl L R) ≤ ssize (SDer.sCut hc L R) := by
    simp only [ssize_sCut]
    omega
  exact cutStepUpTo_all_of_frontierTail H (ssize (SDer.sCut hc L R)) S L R hsz hSe
    hL hR hrank

/-- **The component-carrying rank step from the refined frontier.** -/
theorem satClSStep_all_of_frontierTail (H : ∀ k, FrontierTailMinusCopy k) :
    ∀ k, SatClSStep k :=
  satClSStep_of_cutDeletion fun k => cutDeletion_of_frontierTail (H k)

/-- **The converse**: the rank step settles every refined-frontier instance. -/
theorem frontierTail_of_satClSStep (H : ∀ k, SatClSStep k) :
    ∀ k, FrontierTailMinusCopy k := by
  intro k S Γ Δ a hc L R hS hL hR hrank _ _ _ _ _ _
  have hcrk : scrk (SDer.sCut hc L R) ≤ k + 1 := by
    rw [scrk_sCut]; omega
  exact H k S (SDer.sCut hc L R) hS hcrk

/-- **The refined frontier is exact.**  The component-carrying rank step for all
ranks is equivalent to the frontier with the five disciplined copying rows
removed. -/
theorem satClSStep_all_iff_frontierTail :
    (∀ k, SatClSStep k) ↔ (∀ k, FrontierTailMinusCopy k) :=
  ⟨frontierTail_of_satClSStep, satClSStep_all_of_frontierTail⟩

/-- The refined frontier is a restriction of the frontier without the
obligation-root pairs: its extra hypothesis can be ignored. -/
theorem frontierTail_of_frontierMinusObligation
    (H : ∀ k, FrontierCutMinusObligation k) : ∀ k, FrontierTailMinusCopy k := by
  intro k S Γ Δ a hc L R hS hL hR hrank hnd haΓ haΔ hpp hob _
  exact H k S hc L R hS hL hR hrank hnd haΓ haΔ hpp hob

/-! ## 5. The strengthened step carrying the conclusion-side invariant -/

/-- **The strengthened step.**  The cut-elimination step at rank `k` carrying the
conclusion-side tail discipline `SeqAvoid S Γ Δ` as its invariant: the reduct is
of cut rank at most `k`, carries `SatClS S`, and *again* satisfies the
discipline at the same conclusion. -/
def SatClSStepTail (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
    SatClS S t → scrk t ≤ k + 1 → SeqAvoid S Γ Δ →
      ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' ∧ SeqAvoid S Γ Δ

/-- The invariant conjunct in the conclusion is free: the discipline is a
property of the component and the conclusion alone. -/
theorem satClSStepTail_iff {k : Nat} :
    SatClSStepTail k ↔
      (∀ (S : List Formula) {Γ Δ : List Formula} (t : SDer true Γ Δ),
        SatClS S t → scrk t ≤ k + 1 → SeqAvoid S Γ Δ →
          ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t') := by
  constructor
  · intro H S Γ Δ t hS hcrk hseq
    obtain ⟨t', ht', hS', -⟩ := H S t hS hcrk hseq
    exact ⟨t', ht', hS'⟩
  · intro H S Γ Δ t hS hcrk hseq
    obtain ⟨t', ht', hS'⟩ := H S t hS hcrk hseq
    exact ⟨t', ht', hS', hseq⟩

/-- **The plain step implies the strengthened step**: `SatClS` follows from
`SeqAvoid`-carrying instances, and the discipline is preserved because the
reduct shares the conclusion. -/
theorem satClSStepTail_of_satClSStep {k : Nat} (H : SatClSStep k) :
    SatClSStepTail k := by
  intro S Γ Δ t hS hcrk hseq
  obtain ⟨t', ht', hS'⟩ := H S t hS hcrk
  exact ⟨t', ht', hS', hseq⟩

/-- **The strengthened step's own induction**: it holds at every rank on the
refined frontier. -/
theorem satClSStepTail_all_of_frontierTail (H : ∀ k, FrontierTailMinusCopy k) :
    ∀ k, SatClSStepTail k := fun k =>
  satClSStepTail_of_satClSStep (satClSStep_all_of_frontierTail H k)

/-- Universe avoidance implies the conclusion-side discipline: a component
disjoint from the sequent's subformula universe is, in particular, disjoint from
both conclusion contexts. -/
theorem seqAvoid_of_avoid_univ {S Γ Δ : List Formula}
    (h : ∀ c ∈ S, c ∉ univ Γ Δ) : SeqAvoid S Γ Δ :=
  fun c hc => ⟨fun hmem => h c hc (over_univ_l (Γ := Γ) (Δ := Δ) c hmem),
    fun hmem => h c hc (over_univ_r (Γ := Γ) (Δ := Δ) c hmem)⟩

/-- **The strengthened step settles the disjoint-universe fragment** at every
rank: on a component disjoint from the sequent's subformula universe the
conclusion-side invariant is automatic (`seqAvoid_of_avoid_univ`), so the plain
step's obligation there is exactly one instance of `SatClSStepTail`.  This is
the sub-fragment on which the invariant is stable, and it is not an extra
hypothesis: `GbMDLEndgame.residualCut_of_avoid_univ` closes the same fragment at
the residual. -/
theorem satClSStep_avoid_univ_of_tail (HT : ∀ k, SatClSStepTail k) :
    ∀ (k : Nat) (S : List Formula) {Γ Δ : List Formula},
      (∀ c ∈ S, c ∉ univ Γ Δ) → ∀ (t : SDer true Γ Δ),
        SatClS S t → scrk t ≤ k + 1 →
          ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  intro k S Γ Δ hav t hS hcrk
  exact satClSStepTail_iff.mp (HT k) S t hS hcrk (seqAvoid_of_avoid_univ hav)

/-- **The endgame restated through both equivalences.**  The component-carrying
step is equivalent to the conjunction of
`GbMDLObligationPairs.FrontierCutMinusObligation` (the frontier without the
obligation-root pairs) and this module's `FrontierTailMinusCopy` (the frontier
without the five disciplined copying rows). -/
theorem satClSStep_all_iff_frontierMinusObligation_and_frontierTail :
    (∀ k, SatClSStep k) ↔
      ((∀ k, FrontierCutMinusObligation k) ∧ (∀ k, FrontierTailMinusCopy k)) := by
  constructor
  · intro H
    exact ⟨satClSStep_all_iff_frontierMinusObligation.mp H,
      frontierTail_of_satClSStep H⟩
  · rintro ⟨-, hT⟩
    exact satClSStep_all_of_frontierTail hT

/-- The syntactic endgame from the refined frontier: every derivation carrying
the pair `SatClS S` has a cut-free `GbMDL` derivation. -/
theorem gderiv_of_frontierTail (H : ∀ k, FrontierTailMinusCopy k)
    {S : List Formula} {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatClS S t) :
    GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_of_satClSStep (satClSStep_all_of_frontierTail H) t h

/-- The syntactic endform from the refined frontier: every saturated derivation
has a cut-free `GbMDL` derivation. -/
theorem gderiv_cut_elimination_of_frontierTail (H : ∀ k, FrontierTailMinusCopy k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  GbMDLNestedCut.gderiv_cut_elimination_of_satClSStep
    (satClSStep_all_of_frontierTail H) t h

/-! ## 6. Where the invariant breaks, exactly -/

/-- **The discipline cannot be pushed to the left premise of a cut.**  The
component grows by `sub a` at the premise while the premise's right context is
`a :: Δ`, and `a ∈ sub a`.  So the conclusion-side invariant is *never* available
at a cut's premises: the strengthened induction must drop to `SatClS` there, and
that is exactly where the plain step re-enters. -/
theorem seqAvoid_premise_left_impossible {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} :
    ¬ SeqAvoid (S ++ sub a) Γ (a :: Δ) :=
  not_seqAvoid_of_mem_right (List.mem_append_right _ (self_mem_sub a))
    List.mem_cons_self

/-- **The discipline cannot be pushed to the right premise of a cut.** -/
theorem seqAvoid_premise_right_impossible {S : List Formula} {a : Formula}
    {Γ Δ : List Formula} :
    ¬ SeqAvoid (S ++ sub a) (a :: Γ) Δ :=
  not_seqAvoid_of_mem_left (List.mem_append_right _ (self_mem_sub a))
    List.mem_cons_self

/-- The initial sequent on `atom 0` at both sides. -/
abbrev axZero : SDer true [Formula.atom 0] [Formula.atom 0] :=
  SDer.ax (p := 0) (by simp) (by simp)

theorem axZero_satCl : SatCl axZero := by
  unfold axZero
  simp only [SatCl]

theorem axZero_noCopyAll (S : List Formula) : NoCopyAll S axZero := by
  intro a _
  unfold axZero
  simp only [NoCopy]

/-- `SatClS` does not imply the conclusion-side discipline: an initial sequent
whose context contains a component formula. -/
theorem satClS_not_seqAvoid :
    ∃ (S Γ Δ : List Formula) (t : SDer true Γ Δ), SatClS S t ∧ ¬ SeqAvoid S Γ Δ := by
  refine ⟨[Formula.atom 0], [Formula.atom 0], [Formula.atom 0], axZero, ?_, ?_⟩
  · exact ⟨axZero_satCl, axZero_noCopyAll _⟩
  · intro h
    exact (h (Formula.atom 0) (by simp)).1 (by simp)

/-! ### An inhabited undisciplined live-use row

The concrete row below has `→L` at the cut formula's position (principal
`atom 0 → atom 1`), the position `atom 1` used in the second premise, and the
component `S` meeting the cut's left context `Γ` — so the discipline fails and
the canonical commutant loses `NoCopyAll S` (the `GbMDLCopyRows` obstruction).
This is the exact shape the refined frontier keeps. -/

/-- The component of the witness: the principal `atom 0 → atom 1`. -/
abbrev obsS : List Formula := [Formula.imp (Formula.atom 0) (Formula.atom 1)]

/-- The cut's left context, containing `⊥`, the tail formula `atom 0` and the
principal. -/
abbrev obsΓ : List Formula :=
  [Formula.bot, Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 1)]

/-- The cut's right context. -/
abbrev obsΔ : List Formula := []

/-- The `→L` tail. -/
abbrev obsT : List Formula := [Formula.atom 0]

/-- First `→L` premise. -/
def obsP1 : SDer true obsT (Formula.atom 0 :: Formula.atom 1 :: obsΔ) :=
  SDer.ax (p := 0) (by simp [obsT]) (by simp [obsΔ])

/-- Second `→L` premise. -/
def obsP2 : SDer true (Formula.atom 1 :: obsT) (Formula.atom 1 :: obsΔ) :=
  SDer.ax (p := 1) (by simp [obsT, obsΔ]) (by simp [obsΔ])

/-- The cut's right premise. -/
def obsR : SDer true (Formula.atom 1 :: obsΓ) obsΔ :=
  SDer.botL (by simp [obsΓ, obsΔ])

theorem obs_hm : Formula.imp (Formula.atom 0) (Formula.atom 1) ∈ obsΓ := by
  simp [obsΓ]

theorem obs_hsub : ∀ z ∈ obsT, z ∈ obsΓ := by
  intro z hz
  simp [obsT] at hz
  subst hz
  simp [obsΓ]

theorem obs_hzS : Formula.imp (Formula.atom 0) (Formula.atom 1) ∈ obsS := by
  simp [obsS]

theorem obs_hzΓ : Formula.imp (Formula.atom 0) (Formula.atom 1) ∈ obsΓ := obs_hm

theorem obs_huse : Uses (Formula.atom 1) obsP2 := by
  simp only [Uses, obsP2]

theorem obs_avoid_fails : ¬ Avoid obsS obsΓ :=
  fun h => h _ obs_hzS obs_hzΓ

/-- **The discipline is not implied by the row data.**  The inhabited live-use
left `→L` row has the position used in its second premise, the component meeting
the cut's left context, and the canonical commutant loses the component. -/
theorem refireRow_discipline_not_implied :
    ∃ (S Γ Δ T : List Formula) (a x y : Formula) (hm : Formula.imp x y ∈ Γ)
      (hsub : ∀ z ∈ T, z ∈ Γ) (P1 : SDer true T (x :: a :: Δ))
      (P2 : SDer true (y :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ),
      (∃ z, z ∈ S ∧ z ∈ Γ) ∧ Uses a P2 ∧
        ¬ NoCopyAll S (leftImpLComm hm hsub P1 P2 R) := by
  refine ⟨obsS, obsΓ, obsΔ, obsT, Formula.atom 1, Formula.atom 0, Formula.atom 1,
    obs_hm, obs_hsub, obsP1, obsP2, obsR, ⟨Formula.imp (Formula.atom 0)
      (Formula.atom 1), obs_hzS, obs_hzΓ⟩, obs_huse, ?_⟩
  exact leftImpL_commutation_obstructed obs_hm obs_hsub obsP1 obsP2 obsR obs_hzS obs_hzΓ

/-- **The disciplined class is inhabited**: the same row with the empty component
satisfies `RefireLeft` and `Avoid`. -/
theorem refireRow_disciplined_witness :
    ∃ (S Γ Δ : List Formula) (a : Formula)
      (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
      RefireLeft a L ∧ Avoid S Γ := by
  refine ⟨[], obsΓ, obsΔ, Formula.atom 1,
    SDer.sImpL obs_hm obs_hsub obsP1 obsP2, obsR, ?_, avoid_nil_left⟩
  exact Or.inl ⟨obsT, Formula.atom 0, Formula.atom 1, obs_hm, obs_hsub, obsP1, obsP2,
    rfl, Or.inr obs_huse⟩

end Scripture.Vedic.GbMDLStrengthened
