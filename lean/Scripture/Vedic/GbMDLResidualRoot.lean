import Scripture.Vedic.GbMDLResidual
import Scripture.Vedic.GbMDLStripeFour

/-!
# Layer 3 — GbMDL: the root-use `→R` row of the residual — the root case matrix,
the two fold obligations, and the escape classes

`GbMDLResidual`'s "What remains" names the last live case of the syntactic
cut-elimination residual: at a maximal-rank cut on `a` whose **left** premise ends
in `→R` at the principal `a` itself (`UsesRoot a L`), the left premise supplies
`Q : x :: Γ ⊢ y :: Δ₁` with `a = x → y`, `Δ₁ ⊆ a :: Δ` and
`NoCopy (x → y) L`, so every tail of `Q` avoids the whole subformula closure of
`a`.  The standard splice `SharedSplice` cannot be replayed: its re-firing step
needs the parent's principal `x → y` in the *conclusion* right context `Δ`, and
here `a` **is** the parent's principal, so `x → y ∈ Δ` is exactly the contraction
case and no re-use of the same tail is available otherwise.  This module attacks
the row as a row: it fixes its exact statement (`RootImpRRow`), unpacks the
invariant it carries, closes every root of the right premise by a direct
re-firing, and isolates the three roots that no re-firing can reach — with the two
*fold* obligations named, stated, and proved sufficient.

## What is proved

### §1. The row, exactly

* `RowReduct S k Γ Δ` — the row's conclusion at one instance: a same-conclusion
  derivation `t' : Γ ⊢ Δ` of cut rank `≤ k` carrying `SatClS S`.
* `RootImpRRow` — the row: for every component `S`, every rank `k`, every
  instance (the `UsesRoot`-forced `a = x → y`, the `→R` node `L`, the arbitrary
  right premise `R`, the invariant `SatClS S (sCut L R)`, the two rank bounds,
  the rank equation `rank a = k + 1`, and the non-deletion hypothesis
  `¬ (DelCut L R ∧ AllDel L ∧ AllDel R)`), a `RowReduct` exists.

### §2. The invariant at the row

* `rootImpR_invariants` — **the complete unpacking**: from `SatClS S (sCut L R)`
  the row obtains `SatCl Q`, `SatCl R`, `NoCopyAll S Q`, `NoCopyAll S R`, the
  tail avoidance `∀ z ∈ S, z ∉ Δ₁`, and — because `SatCl` closes over the
  subformula universe — `NoCopy (x → y) Q`, `NoCopy (x → y) R` and
  `x → y ∉ Δ₁`.  The last three are what the re-firing rows consume; none of them
  mentions a premise's **left** context, and that invisibility is the exact
  obstruction of §7.

### §3. Closed conclusions solve the row outright

`scrk_discharge`, `rowReduct_of_discharge` — a `Discharge` at `Γ ⊢ Δ` is a
cut-free empty-tailed derivation (`scrk = 0`), hence a `RowReduct` at every `k`
and every component.  The row therefore only needs its not-closed instances.

### §4. The root case matrix: every root but three is closed

Each theorem takes the row's hypotheses at an `R` of the named root and *builds*
the reduct; none of them consumes the rank equation or the non-deletion
hypothesis, so the root rows are unconditional and strictly stronger than the row
at their shape:

* `rowReduct_of_mem_right` — `x → y ∈ Δ`: re-fire `→R` with the principal `a` and
  the *same* premise `Q`, the tail `Δ₁` shedding `a` by `NoCopy (x → y) L`.  This
  is the only shape in which `Δ₁' = Δ₁` can be re-used at all, and it is
  available precisely when the principal of the re-firing lies in `Δ`.
* `rowReduct_of_mem_left` — `a ∈ Γ`: context congruence on `R` (the left
  contraction row).
* `rowReduct_R_ax`, `rowReduct_R_botL` — the conclusion is closed by the leaf
  (`x → y` is neither an atom nor `⊥`, so the witness survives in `Γ`).
* `rowReduct_R_sFour`, `rowReduct_R_sMon`, `rowReduct_R_sD1`,
  `rowReduct_R_sD2` — the boxed-tail rules re-fire at `Γ ⊢ Δ` because
  `boxes (a :: Γ) = boxes Γ` (an implication is not a box).
* `rowReduct_R_sT`, `rowReduct_R_sImpL` — `T` and non-principal `→L` re-fire at
  `Γ ⊢ Δ` because `NoCopy a R` keeps `a` out of the premise tail `Γ₁`, so
  `Γ₁ ⊆ Γ`.

### §5. The escape classes (route 2, positive)

* `EscapePremise S k Γ Δ` — a premise `x' :: Γ ⊢ y' :: Δ₁'` at an **escape
  principal** `x' → y' ∈ Δ`, with `Δ₁' ⊆ Δ` avoiding `S`.
* `rowReduct_of_escapePremise` — an escape premise re-fires `→R` at `Γ ⊢ Δ`.
  This is the corrected route 1: the re-fired principal is read off the
  *conclusion* context, not pinned to the parent's (the exact analogue of
  `GbMDLImpRSplice.ImpRSpliceGen` for the root-use shape).
* `escapePremise_of_top_mem`, `escapePremise_of_selfImp_mem` — the leaf escape
  classes: if `Δ` contains `⊤ = ⊥ → ⊥` (premise `⊥L`, empty tail) or a
  reflexivity implication `p → p` with `atom p ∈ Γ` (premise `ax`, empty tail),
  the escape premise exists at every `S` and every `k`.
* `escapePremise_iff_exists_impRFold` — the escape premise is exactly "a fold at
  some principal of `Δ`": `EscapePremise S k Γ Δ ↔
  ∃ z w, z → w ∈ Δ ∧ ImpRFold S k Γ Δ z w`.  So route 1 is the fold search over
  the implications of `Δ`, and its principal is never pinned to the parent's
  `x → y` (which, being the cut formula, lies in `a :: Δ` and not necessarily in
  `Δ`).

### §6. The three open roots, the two folds, and the decomposition

* `ImpRFold S k Γ Δ z w` — the `→R`-root fold: a reduct `z :: Γ ⊢ w :: Δ₁'` of
  the trimmed premise, with `Δ₁' ⊆ Δ` (the parent premise's own tail relation is
  `Δ' ⊆ Δ`, so the fold differs from the premise *only* in the left context),
  avoiding `S`, at rank `≤ k`.  `rowReduct_of_impRFold` re-fires `→R` at
  `Γ ⊢ Δ`.
* `impRFold_self` — **the fold at the parent's principal always exists**: `Q`
  itself is the trimmed premise, its tail `Δ₁` being a sub-context of `Δ` by
  `NoCopy (x → y) L`.  The `→R` root therefore never lacks fold *data* at
  `x → y`; what it needs is an escape principal (a principal of `Δ`) at which to
  re-fire.
* `CutFold S k Γ Δ c` — the `Cut`-root fold: trimmed premises `Γ ⊢ c :: Δ` and
  `c :: Γ ⊢ Δ` carrying the invariants **including the subformula closure
  `∀ b ∈ sub c, NoCopy b U1 ∧ NoCopy b U2`** (which the new cut node needs and
  which `R`'s premises, being different derivations, cannot supply).
  `rank_le_of_scrk_sCut` supplies `rank c ≤ k` from the parent node;
  `rowReduct_of_cutFold` re-fires the cut at `Γ ⊢ Δ`.
* `rootImpRRow_of_folds` — **the exact root decomposition**: the row follows from
  the `→R`-root fold, the `Cut`-root fold, and a direct-reduct obligation at the
  `→L`-at-the-cut-formula root; every other root is §4.  The left contraction is
  dispatched first, and the `→L` root is split by whether its principal is the
  cut formula (from `List.mem_cons` on `hm'`).
* `rootImpRRow_of_residualCut` — **the row is the `ResidualCut` instance**: the
  full rank step `GbMDLFullElim.ResidualCut` at all ranks, applied at
  `hc = rfl` and the `→R` node, yields the row with exactly the row's hypotheses.

### §7. Why the fold roots do not close

* `escapeReduct_cut` — **the one-step cut at the cut formula**: from premises
  `z :: Γ ⊢ a :: Δ` and `a :: z :: Γ ⊢ Δ` (at rank `≤ k + 1`) the escape reduct
  `z :: Γ ⊢ w :: Δ` exists at rank `≤ k + 1`.
* `escapeReduct_at_succ` — **the escape re-firing exists at the parent's own
  rank, with the full tail**: weaken `L` to `z :: Γ ⊢ a :: Δ`, weaken `R`'s left
  context to `a :: z :: Γ`, and cut on `a`.  So at the `→R` root the blocker is
  *not* derivability of the escape fold: the construction lands at cut rank
  `k + 1` (it uses a cut on `a`) and at the wholesale tail `Δ` (no sub-context
  selection).  The row's demand is `≤ k` and an `S`-avoiding tail — exactly the
  two things this construction cannot pay.
* `impRFold_succ_of_escape` — consequently, if `Δ` avoids `S`, the fold at an
  escape principal holds at rank `k + 1`: `ImpRFold S (k + 1) Γ Δ z w`.  The
  fold is one rank step away, and that step is the residual.
* `no_congr_drop` — if `a ∉ Γ` and `a ≠ z`, the contexts `z :: a :: Γ` and
  `z :: Γ` do **not** have the same members, so `R`'s premise cannot be
  transported to the fold's target context by `SDer.congr`; the only monotone
  transport is `SDer.mono`, and it enlarges rather than shrinks.  The fold is a
  genuinely new derivation obligation, not a weakening of `R`'s premise.
* `mem_left_of_sImpL_principal` — a `→L` node at `Γ ⊢ Δ` whose principal is `a`
  forces `a ∈ Γ`.  At the `→L`-at-the-cut-formula root with `a ∉ Γ` (the
  contraction case being `rowReduct_of_mem_left`) no re-firing of `→L` at `a`
  exists at all: the root needs a direct reduct.
* `instΓ`, `instΔ`, `instA`, `instQ`, `instL`, `instR1`, `instR2`, `instR`,
  `instCut`, `inst_satCl`, `inst_satClS`, `inst_scrk_L`, `inst_scrk_R`,
  `inst_rank`, `inst_not_del`, `inst_no_imp`, `inst_no_escape`,
  `inst_rowReduct`, `rootImpR_instance`, `instL_shape`, `instR_shape` — an
  *inhabited* instance of the row at which `Δ` has **no implication at all**:
  `Γ = [atom 2, atom 0]`, `Δ = [atom 2]`, `a = atom 1 → atom 0`, `Q = ax`, and
  `R` is `→L` **at the cut formula** over initial sequents.  It satisfies the
  full row hypothesis list, including non-deletion (`UsesRoot a R` kills
  `DelCut`), yet `¬ EscapePremise [] 0 Γ Δ`: no reduct of this instance is rooted
  at `→R`, and the row's reduct here is the initial sequent `atom 2`.  This is
  the kernel-checked content of "route 1 is not universal": the escape principal
  may simply not exist.

## What remains, exactly

Build-ordered, and strictly narrower than `GbMDLResidual`'s sentence for the same
row.

1. **`ImpRFold` at the `→R` root is open.**  `R = →R` at `z → w ∈ Δ` has premise
   `R' : z :: a :: Γ ⊢ w :: Δ'` with `Δ' ⊆ Δ`; the fold needs a derivation of
   `z :: Γ ⊢ w :: Δ₁'` with `Δ₁' ⊆ Δ`.  The only difference from `R'` is the
   left context, and nothing in the row's hypotheses controls it: `NoCopy`
   constrains premise **tails** only (`noCopy_sImpR_iff` mentions `Δ'`, never
   `z :: a :: Γ`), `SDer.congr` is unavailable unless `a ∈ Γ` or `a = z`
   (`no_congr_drop`), and `SDer.mono` cannot shrink.  This root is not a
   derivability gap: `escapeReduct_at_succ` builds the escape reduct at the
   *parent's* rank `k + 1` with the full tail `Δ`, and
   `impRFold_succ_of_escape` turns it into `ImpRFold S (k + 1) Γ Δ z w` when `Δ`
   avoids `S`.  The deficit is exactly one rank step (the construction cuts on
   `a`, rank `k + 1`) plus the sub-context selection to a tail avoiding `S`.  The
   fold is sufficient (`rowReduct_of_impRFold`), not necessary: a reduct of
   `Γ ⊢ Δ` need not end in `→R`, so `ImpRFold` is a *sufficient residual*, not an
   equivalent form of the row, and it is not refuted here.
2. **`CutFold` at the `Cut` root is open**, for the same reason twice over: both
   premises of the inner cut carry `a` in their left contexts, and `SatCl` at the
   re-fired cut demands the subformula closure of `c`, which is why `CutFold`
   carries it as data.
3. **The `→L`-at-the-cut-formula root needs a direct reduct.**  `R = →L` at the
   principal `x → y` (which is `UsesRoot a R`, so the residual's non-deletion
   hypothesis is automatic there) has premises `R1 : Γ₁ ⊢ x :: Δ`,
   `R2 : y :: Γ₁ ⊢ Δ` with `Γ₁ ⊆ a :: Γ` and `a ∉ Γ₁` (from `NoCopy a R`), so
   `Γ₁ ⊆ Γ` and the premises weaken into `Γ`; but the shared-context cut cannot
   merge the contexts that the classic principal reduction (`cut Q with R1`, then
   with `R2`) would need — `SDer.sCut` shares both contexts and `SDer.merge`
   enlarges the conclusion — and `→L` at `Γ ⊢ Δ` needs `x → y ∈ Γ`
   (`mem_left_of_sImpL_principal`).  No re-firing exists unless `a ∈ Γ`, which
   `rowReduct_of_mem_left` closes by congruence.
4. **No counterexample and no closure.**  §7's instance is solvable (its
   conclusion is closed), so it refutes only the *universality of route 1*, not
   the row.  The row is not refuted and not proved here.  What has changed
   relative to `GbMDLResidual`: the row is a `Prop`, its invariant is unpacked
   once and for all, every root of `R` except three is a theorem, the escape
   classes are theorems, and the three roots that remain are named with their
   exact sufficient obligations.

**Frontier sentence.**  `ResidualCut`'s root-use `→R` row is open exactly at
`ImpRFold` *at rank `k`* for an escape principal of `Δ` (the `→R` root — where
the rank-`k+1` reduct and the fold are kernel-checked by
`escapeReduct_at_succ`/`impRFold_succ_of_escape`, so the gap is the one rank step
and the `S`-avoiding tail), at `CutFold` (the `Cut` root), and at a direct reduct
for the `→L`-at-`a` root; the fold at the parent's principal is always available
(`impRFold_self`), the closed-conclusion case, both contraction cases, every
other root, and the escape classes are kernel-checked theorems here, and §7's
instance shows the escape principal may not exist at all.

## Build order

1. §1's `RowReduct` / `RootImpRRow`, then §3's `scrk_discharge` and
   `rowReduct_of_discharge`.
2. §2's `rootImpR_invariants` (the single unpacking everything else consumes).
3. §4's root rows, in the order `mem_right`, `mem_left`, leaves, boxed rules,
   `sT`, non-principal `sImpL`.
4. §5's `EscapePremise`, its re-firing lemma, the two leaf escape classes, and
   its equivalence with the fold search over `Δ`.
5. §6's `ImpRFold` / `CutFold`, their re-firing lemmas,
   `rank_le_of_scrk_sCut`, `rootImpRRow_of_residualCut`, and the root
   decomposition `rootImpRRow_of_folds`.
6. §7's `escapeReduct_cut`, `escapeReduct_at_succ`, `impRFold_succ_of_escape`,
   `no_congr_drop`, `mem_left_of_sImpL_principal`, and the inhabited
   implication-free instance with `rootImpR_instance`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile
(`#print axioms`, probe concatenated and deleted): every declaration uses only a
subset of `[propext, Quot.sound]` — no `Classical.choice`, no `sorryAx`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLResidualRoot

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLStripeFour

/-! ## 1. The row, exactly -/

/-- The row's conclusion at one instance: a same-conclusion derivation of
`Γ ⊢ Δ` at cut rank at most `k`, carrying the pair `SatClS S`. -/
def RowReduct (S : List Formula) (k : Nat) (Γ Δ : List Formula) : Prop :=
  ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The root-use `→R` row.**  The cut formula is the principal of the left
`→R` node (`ha` is `UsesRoot a L` unfolded), and the right premise `R` is
arbitrary.  The hypotheses are exactly `GbMDLFullElim.ResidualCut`'s list at the
substituted instance, so a proof of this `Prop` closes the row at every
component and every rank. -/
def RootImpRRow : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R) →
    scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k → scrk R ≤ k →
    rank a = k + 1 →
    ¬ (DelCut (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R ∧
       AllDel (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ∧ AllDel R) →
    RowReduct S k Γ Δ

/-! ## 2. The invariant at the row -/

/-- **The complete unpacking of the row's invariant.**  Everything the root rows
consume, read off `SatClS S (sCut L R)` once: the premises are saturated and
component-avoiding, the `→R` tail `Δ₁` avoids the component, and the cut
formula — being a member of its own subformula universe — is avoided by both
premises and by `Δ₁`. -/
theorem rootImpR_invariants {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R)) :
    SatCl Q ∧ SatCl R ∧ NoCopyAll S Q ∧ NoCopyAll S R ∧
      (∀ z ∈ S, z ∉ Δ₁) ∧ NoCopy a Q ∧ NoCopy a R ∧ a ∉ Δ₁ := by
  obtain ⟨hSub, hclL, hclR⟩ :=
    (satCl_cut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R).mp hS.1
  obtain ⟨hnL, hnR⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R).mp hS.2
  obtain ⟨hnaL, hnaR⟩ := hSub a (self_mem_sub a)
  obtain ⟨hnaΔ, hnaQ⟩ := (noCopy_sImpR_iff).mp hnaL
  have hclQ : SatCl Q := (satCl_sImpR).mp hclL
  have hav : ∀ z ∈ S, z ∉ Δ₁ := fun z hz => ((noCopy_sImpR_iff).mp (hnL z hz)).1
  have hnQ : NoCopyAll S Q := fun z hz => ((noCopy_sImpR_iff).mp (hnL z hz)).2
  exact ⟨hclQ, hclR, hnQ, hnR, hav, hnaQ, hnaR, hnaΔ⟩

/-! ## 3. Closed conclusions solve the row -/

/-- The canonical tail-free derivation of a closed sequent is cut-free. -/
theorem scrk_discharge {Γ Δ : List Formula} (d : Discharge true Γ Δ) :
    scrk d.der = 0 := by
  cases d with
  | ax hp hq => rfl
  | botL hb => rfl
  | d1bot h => simp only [Discharge.der, scrk_sD1, scrk_botL]
  | tbot h => simp only [Discharge.der, scrk_sT, scrk_botL]
  | monbot h1 h2 =>
      simp only [Discharge.der, scrk_sMon, scrk_botL, scrk_ax]
      simp
  | d2bot h1 h2 =>
      simp only [Discharge.der, scrk_sD2, scrk_botL, scrk_ax]
      simp

/-- **A closed conclusion is a `RowReduct` at every rank and every component.**
The canonical tail-free derivation is cut-free, saturated by
`satCl_of_cutfree`, and avoids every component by `emptyTails_noCopyAll`. -/
theorem rowReduct_of_discharge {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    (d : Discharge true Γ Δ) : RowReduct S k Γ Δ := by
  refine ⟨d.der, ?_, ?_⟩
  · rw [scrk_discharge d]; omega
  · exact ⟨satCl_of_cutfree d.der (cutCount_discharge d),
      emptyTails_noCopyAll d.der (emptyTails_discharge d)⟩

/-! ## 4. The root case matrix

Every theorem below instantiates the row at a right premise `R` of the named
root and *constructs* the reduct.  None of them consumes the rank equation or the
non-deletion hypothesis: the root rows are unconditional. -/

/-- **The principal-redundancy row**: `x → y ∈ Δ`.  The `→R` node re-fires at the
cut's own conclusion with the same premise `Q`, and the tail `Δ₁` sheds the cut
formula because `NoCopy (x → y) L` keeps it out.  This is the only shape in which
the *same* tail `Δ₁` can be re-used: it is available exactly when the principal
of the re-firing lies in the conclusion context. -/
theorem rowReduct_of_mem_right {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (hmem : Formula.imp x y ∈ Δ) : RowReduct S k Γ Δ := by
  obtain ⟨hclQ, -, hnQ, -, hav, -, -, hnaΔ⟩ := rootImpR_invariants hS
  have hsub' : ∀ z ∈ Δ₁, z ∈ Δ := fun z hz => by
    rcases List.mem_cons.mp (hsub z hz) with heq | hin
    · exact absurd (heq ▸ hz) hnaΔ
    · exact hin
  refine ⟨SDer.sImpR (Γ := Γ) (Δ := Δ) (Δ₁ := Δ₁) hmem hsub' Q, hL, ?_, ?_⟩
  · exact (satCl_sImpR).mpr hclQ
  · intro z hz
    exact (noCopy_sImpR_iff).mpr ⟨hav z hz, hnQ z hz⟩

/-- **The left-contraction row**: `a ∈ Γ`.  The contexts `a :: Γ` and `Γ` have the
same members, so the right premise transports by congruence. -/
theorem rowReduct_of_mem_left {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R))
    (hR : scrk R ≤ k) (hmem : a ∈ Γ) : RowReduct S k Γ Δ := by
  obtain ⟨-, hclR, -, hnR, -, -, -, -⟩ := rootImpR_invariants hS
  have hΓ : ∀ z, z ∈ (a :: Γ) ↔ z ∈ Γ := by
    intro z
    constructor
    · intro hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hmem
      · exact hz
    · intro hz
      exact List.mem_cons_of_mem a hz
  refine ⟨SDer.congr R hΓ (fun z => Iff.rfl), ?_, ?_, ?_⟩
  · rw [scrk_congr R hΓ (fun z => Iff.rfl)]
    exact hR
  · exact (satCl_congr_iff R hΓ (fun z => Iff.rfl)).mpr hclR
  · exact (noCopyAll_congr_iff R hΓ (fun z => Iff.rfl)).mpr hnR

/-- **The initial row**: a right premise `ax` closes the conclusion.  (`x → y` is
not an atom, so the witness atom survives in `Γ`.) -/
theorem rowReduct_R_ax {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y} {p : Nat}
    {hp : Formula.atom p ∈ a :: Γ} {hq : Formula.atom p ∈ Δ} :
    RowReduct S k Γ Δ := by
  rw [ha] at hp
  have hp' : Formula.atom p ∈ Γ := by
    rcases List.mem_cons.mp hp with heq | hin
    · cases heq
    · exact hin
  refine ⟨SDer.ax hp' hq, by rw [scrk_ax]; omega, ?_, ?_⟩
  · simp only [SatCl]
  · intro z _
    simp only [NoCopy]

/-- **The explosive row**: a right premise `botL` closes the conclusion.  (`x → y`
is not `⊥`, so `⊥` survives in `Γ`.) -/
theorem rowReduct_R_botL {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y} {hb : Formula.bot ∈ a :: Γ} :
    RowReduct S k Γ Δ := by
  rw [ha] at hb
  have hb' : Formula.bot ∈ Γ := by
    rcases List.mem_cons.mp hb with heq | hin
    · cases heq
    · exact hin
  refine ⟨SDer.botL hb', by rw [scrk_botL]; omega, ?_, ?_⟩
  · simp only [SatCl]
  · intro z _
    simp only [NoCopy]

/-- **The `4` row**: rule `4` never reads the cut's left context, and an
implication is not a box, so the boxed premise tail survives the drop of `a`. -/
theorem rowReduct_R_sFour {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {b : Formula} {Γ₁ : List Formula} {hm' : Formula.box b ∈ Δ}
    {hsub' : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ)} {R' : SDer true Γ₁ [b]}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sFour (Γ := a :: Γ) (Δ := Δ) hm' hsub' R')))
    (hR : scrk (SDer.sFour (Γ := a :: Γ) (Δ := Δ) hm' hsub' R') ≤ k) :
    RowReduct S k Γ Δ := by
  obtain ⟨-, hclR, -, hnR, -, -, -, -⟩ := rootImpR_invariants hS
  subst ha
  have hsub'' : ∀ z ∈ Γ₁, z ∈ boxes Γ := fun z hz =>
    mem_boxes_cons_of_not_box (b := Formula.imp x y) (by simp [isBoxB]) (hsub' z hz)
  exact ⟨SDer.sFour (Γ := Γ) (Δ := Δ) hm' hsub'' R', hR,
    by simpa only [SatCl] using hclR,
    fun z hz => (noCopy_sFour_iff).mpr ((noCopy_sFour_iff).mp (hnR z hz))⟩

/-- **The `T` row**: `a` is not a box, so the principal `□b` survives in `Γ`; and
`NoCopy a R` keeps `a` out of the premise tail, so the tail weakens into `Γ`. -/
theorem rowReduct_R_sT {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {b : Formula} {Γ₁ : List Formula} {hm' : Formula.box b ∈ a :: Γ}
    {hsub' : ∀ z ∈ Γ₁, z ∈ a :: Γ} {R' : SDer true (b :: Γ₁) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sT (Γ := a :: Γ) (Δ := Δ) hm' hsub' R')))
    (hR : scrk (SDer.sT (Γ := a :: Γ) (Δ := Δ) hm' hsub' R') ≤ k) :
    RowReduct S k Γ Δ := by
  obtain ⟨-, hclR, -, hnR, -, -, hnaR, -⟩ := rootImpR_invariants hS
  subst ha
  have hne : Formula.box b ≠ Formula.imp x y := by intro h; cases h
  have hm'' : Formula.box b ∈ Γ := GbMDL.mem_of_mem_cons_of_ne hm' hne
  have hna : Formula.imp x y ∉ Γ₁ := ((noCopy_sT_iff).mp hnaR).1
  have hsub'' : ∀ z ∈ Γ₁, z ∈ Γ := fun z hz => by
    rcases List.mem_cons.mp (hsub' z hz) with heq | hin
    · exact absurd (heq ▸ hz) hna
    · exact hin
  exact ⟨SDer.sT (Γ := Γ) (Δ := Δ) hm'' hsub'' R', hR,
    by simpa only [SatCl] using hclR,
    fun z hz => (noCopy_sT_iff).mpr ((noCopy_sT_iff).mp (hnR z hz))⟩

/-- **The `Mon` row**: boxed-tail re-firing, as for `4`. -/
theorem rowReduct_R_sMon {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {φ ψ θ χ : Formula} {Γ₁ : List Formula}
    {h1 : Formula.ob φ ψ ∈ a :: Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub' : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ)}
    {R1 : SDer true (φ :: Γ₁) [θ]} {R2 : SDer true (ψ :: Γ₁) [χ]}
    {R3 : SDer true (χ :: Γ₁) [ψ]}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sMon (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) h1 h2 hsub' R1 R2 R3)))
    (hR : scrk (SDer.sMon (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) h1 h2 hsub' R1 R2 R3) ≤ k) :
    RowReduct S k Γ Δ := by
  obtain ⟨-, hclR, -, hnR, -, -, -, -⟩ := rootImpR_invariants hS
  subst ha
  have hne : Formula.ob φ ψ ≠ Formula.imp x y := by intro h; cases h
  have h1' : Formula.ob φ ψ ∈ Γ := GbMDL.mem_of_mem_cons_of_ne h1 hne
  have hsub'' : ∀ z ∈ Γ₁, z ∈ boxes Γ := fun z hz =>
    mem_boxes_cons_of_not_box (b := Formula.imp x y) (by simp [isBoxB]) (hsub' z hz)
  exact ⟨SDer.sMon (Γ := Γ) (Δ := Δ) (Γ₁ := Γ₁) h1' h2 hsub'' R1 R2 R3, hR,
    by simpa only [SatCl] using hclR,
    fun z hz => (noCopy_sMon_iff).mpr ((noCopy_sMon_iff).mp (hnR z hz))⟩

/-- **The `D₁` row**: boxed-tail re-firing, as for `4`. -/
theorem rowReduct_R_sD1 {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {φ ψ : Formula} {Γ₁ : List Formula} {h1 : Formula.ob φ ψ ∈ a :: Γ}
    {hsub' : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ)} {R' : SDer true (φ :: Γ₁) []}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sD1 (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) h1 hsub' R')))
    (hR : scrk (SDer.sD1 (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) h1 hsub' R') ≤ k) :
    RowReduct S k Γ Δ := by
  obtain ⟨-, hclR, -, hnR, -, -, -, -⟩ := rootImpR_invariants hS
  subst ha
  have hne : Formula.ob φ ψ ≠ Formula.imp x y := by intro h; cases h
  have h1' : Formula.ob φ ψ ∈ Γ := GbMDL.mem_of_mem_cons_of_ne h1 hne
  have hsub'' : ∀ z ∈ Γ₁, z ∈ boxes Γ := fun z hz =>
    mem_boxes_cons_of_not_box (b := Formula.imp x y) (by simp [isBoxB]) (hsub' z hz)
  exact ⟨SDer.sD1 (Γ := Γ) (Δ := Δ) (Γ₁ := Γ₁) h1' hsub'' R', hR,
    by simpa only [SatCl] using hclR,
    fun z hz => (noCopy_sD1_iff).mpr ((noCopy_sD1_iff).mp (hnR z hz))⟩

/-- **The `D₂` row**: boxed-tail re-firing, as for `4`. -/
theorem rowReduct_R_sD2 {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {φ ψ θ χ : Formula} {Γ₁ : List Formula}
    {h1 : Formula.ob φ ψ ∈ a :: Γ} {h2 : Formula.ob θ χ ∈ a :: Γ}
    {hsub' : ∀ z ∈ Γ₁, z ∈ boxes (a :: Γ)}
    {R1 : SDer true (φ :: θ :: Γ₁) []} {R2 : SDer true (ψ :: Γ₁) [χ]}
    {R3 : SDer true (χ :: Γ₁) [ψ]}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sD2 (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) h1 h2 hsub' R1 R2 R3)))
    (hR : scrk (SDer.sD2 (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) h1 h2 hsub' R1 R2 R3) ≤ k) :
    RowReduct S k Γ Δ := by
  obtain ⟨-, hclR, -, hnR, -, -, -, -⟩ := rootImpR_invariants hS
  subst ha
  have hne1 : Formula.ob φ ψ ≠ Formula.imp x y := by intro h; cases h
  have hne2 : Formula.ob θ χ ≠ Formula.imp x y := by intro h; cases h
  have h1' : Formula.ob φ ψ ∈ Γ := GbMDL.mem_of_mem_cons_of_ne h1 hne1
  have h2' : Formula.ob θ χ ∈ Γ := GbMDL.mem_of_mem_cons_of_ne h2 hne2
  have hsub'' : ∀ z ∈ Γ₁, z ∈ boxes Γ := fun z hz =>
    mem_boxes_cons_of_not_box (b := Formula.imp x y) (by simp [isBoxB]) (hsub' z hz)
  exact ⟨SDer.sD2 (Γ := Γ) (Δ := Δ) (Γ₁ := Γ₁) h1' h2' hsub'' R1 R2 R3, hR,
    by simpa only [SatCl] using hclR,
    fun z hz => (noCopy_sD2_iff).mpr ((noCopy_sD2_iff).mp (hnR z hz))⟩

/-- **The non-principal `→L` row**: the principal `z → w` is not the cut formula,
so it survives in `Γ`; `NoCopy a R` keeps `a` out of the premise tail `Γ₁`, so
the premises weaken into the cut's own context. -/
theorem rowReduct_R_sImpL {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {ha : a = Formula.imp x y}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {z w : Formula} {Γ₁ : List Formula} {hm' : Formula.imp z w ∈ a :: Γ}
    {hsub' : ∀ v ∈ Γ₁, v ∈ a :: Γ}
    {R1 : SDer true Γ₁ (z :: Δ)} {R2 : SDer true (w :: Γ₁) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2)))
    (hR : scrk (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2) ≤ k)
    (hne : Formula.imp z w ≠ a) : RowReduct S k Γ Δ := by
  obtain ⟨-, hclR, -, hnR, -, -, hnaR, -⟩ := rootImpR_invariants hS
  subst ha
  have hm'' : Formula.imp z w ∈ Γ := GbMDL.mem_of_mem_cons_of_ne hm' hne
  have hna : Formula.imp x y ∉ Γ₁ := ((noCopy_sImpL_iff).mp hnaR).1
  have hsub'' : ∀ v ∈ Γ₁, v ∈ Γ := fun v hv => by
    rcases List.mem_cons.mp (hsub' v hv) with heq | hin
    · exact absurd (heq ▸ hv) hna
    · exact hin
  exact ⟨SDer.sImpL (Γ := Γ) (Δ := Δ) (Γ₁ := Γ₁) hm'' hsub'' R1 R2, hR,
    by simpa only [SatCl] using hclR,
    fun z hz => (noCopy_sImpL_iff).mpr ((noCopy_sImpL_iff).mp (hnR z hz))⟩

/-! ## 5. The escape classes (route 2, positive) -/

/-- A same-conclusion reduct obtained by re-firing `→R` at an **escape principal**
of the conclusion context: some `x' → y' ∈ Δ` with a premise at a sub-context
`Δ₁' ⊆ Δ` avoiding the component.  This is the corrected form of route 1 — the
re-fired principal is read off `Δ`, not pinned to the parent's `x → y`. -/
def EscapePremise (S : List Formula) (k : Nat) (Γ Δ : List Formula) : Prop :=
  ∃ (Δ₁' : List Formula) (x' y' : Formula) (U' : SDer true (x' :: Γ) (y' :: Δ₁')),
    Formula.imp x' y' ∈ Δ ∧ (∀ v ∈ Δ₁', v ∈ Δ) ∧ (∀ v ∈ S, v ∉ Δ₁') ∧
      scrk U' ≤ k ∧ SatCl U' ∧ NoCopyAll S U'

/-- **An escape premise discharges the row**: re-fire `→R` at the escape
principal.  The tail law is the avoidance clause; the invariant is the
premise's. -/
theorem rowReduct_of_escapePremise {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    (H : EscapePremise S k Γ Δ) : RowReduct S k Γ Δ := by
  obtain ⟨Δ₁', x', y', U', hm', hsub, hav, hcrk, hcl, hn⟩ := H
  refine ⟨SDer.sImpR (Γ := Γ) (Δ := Δ) (Δ₁ := Δ₁') hm' hsub U', ?_, ?_, ?_⟩
  · rw [scrk_sImpR]
    exact hcrk
  · exact (satCl_sImpR).mpr hcl
  · intro z hz
    exact (noCopy_sImpR_iff).mpr ⟨hav z hz, hn z hz⟩

/-- The leaf escape class `⊤ = ⊥ → ⊥`: the escape premise is `⊥L` at the empty
tail, at every component and every rank. -/
theorem escapePremise_of_top_mem {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    (hm : Formula.top ∈ Δ) : EscapePremise S k Γ Δ := by
  refine ⟨[], Formula.bot, Formula.bot, SDer.botL (by simp), ?_, by simp, by simp,
    by simp, ?_, ?_⟩
  · show Formula.imp Formula.bot Formula.bot ∈ Δ
    simpa only [Formula.top, Formula.neg] using hm
  · simp only [SatCl]
  · intro z _
    simp only [NoCopy]

/-- The leaf escape class `p → p`: if `atom p` occurs in `Γ`, the initial sequent
is an escape premise at the empty tail. -/
theorem escapePremise_of_selfImp_mem {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {p : Nat} (hm : Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ)
    (hp : Formula.atom p ∈ Γ) : EscapePremise S k Γ Δ := by
  refine ⟨[], Formula.atom p, Formula.atom p,
    SDer.ax (p := p) (Γ := Formula.atom p :: Γ) (Δ := [Formula.atom p])
      (by simp) (by simp),
    hm, by simp, by simp, by simp, ?_, ?_⟩
  · simp only [SatCl]
  · intro z _
    simp only [NoCopy]

/-! ## 6. The three open roots and the two folds -/

/-- The `→R`-root fold: a reduct of the **trimmed** premise at an arbitrary
principal `z → w ∈ Δ`.  The parent's premise is `z :: a :: Γ ⊢ w :: Δ'`; the fold
demands `z :: Γ ⊢ w :: Δ₁'` with `Δ₁' ⊆ Δ`, avoiding `S`, at rank `≤ k`. -/
def ImpRFold (S : List Formula) (k : Nat) (Γ Δ : List Formula) (z w : Formula) : Prop :=
  ∃ (Δ₁' : List Formula) (U' : SDer true (z :: Γ) (w :: Δ₁')),
    (∀ v ∈ Δ₁', v ∈ Δ) ∧ (∀ v ∈ S, v ∉ Δ₁') ∧ scrk U' ≤ k ∧ SatCl U' ∧ NoCopyAll S U'

/-- **The fold at the parent's principal is always available.**  `Q` itself is
the trimmed premise: its tail `Δ₁` is a sub-context of `Δ` because `NoCopy
(x → y) L` keeps the cut formula out of it.  So at the root-use shape the fold
*data* at `x → y` never has to be found — what the `→R` root needs is a
principal of `Δ` at which to re-fire, and that is `rowReduct_of_mem_right` for
`x → y` itself and an *escape* principal otherwise. -/
theorem impRFold_self {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k) :
    ImpRFold S k Γ Δ x y := by
  obtain ⟨hclQ, -, hnQ, -, hav, -, -, hnaΔ⟩ := rootImpR_invariants hS
  have hsub' : ∀ z ∈ Δ₁, z ∈ Δ := fun z hz => by
    rcases List.mem_cons.mp (hsub z hz) with heq | hin
    · exact absurd (heq ▸ hz) hnaΔ
    · exact hin
  exact ⟨Δ₁, Q, hsub', hav, hL, hclQ, hnQ⟩

/-- **The `→R` root closes from its fold**: re-fire `→R` at `Γ ⊢ Δ`. -/
theorem rowReduct_of_impRFold {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {z w : Formula} {hm' : Formula.imp z w ∈ Δ} (H : ImpRFold S k Γ Δ z w) :
    RowReduct S k Γ Δ := by
  obtain ⟨Δ₁', U', hsub, hav, hcrk, hcl, hn⟩ := H
  refine ⟨SDer.sImpR (Γ := Γ) (Δ := Δ) (Δ₁ := Δ₁') hm' hsub U', ?_, ?_, ?_⟩
  · rw [scrk_sImpR]
    exact hcrk
  · exact (satCl_sImpR).mpr hcl
  · intro z hz
    exact (noCopy_sImpR_iff).mpr ⟨hav z hz, hn z hz⟩

/-- The fold at a principal of `Δ` and the escape premise are the same datum. -/
theorem escapePremise_iff_exists_impRFold {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} :
    EscapePremise S k Γ Δ ↔ ∃ (z w : Formula), Formula.imp z w ∈ Δ ∧ ImpRFold S k Γ Δ z w := by
  constructor
  · rintro ⟨Δ₁', x', y', U', hm', hsub, hav, hcrk, hcl, hn⟩
    exact ⟨x', y', hm', Δ₁', U', hsub, hav, hcrk, hcl, hn⟩
  · rintro ⟨z, w, hm', Δ₁', U', hsub, hav, hcrk, hcl, hn⟩
    exact ⟨Δ₁', z, w, U', hm', hsub, hav, hcrk, hcl, hn⟩

/-- The `Cut`-root fold: trimmed premises `Γ ⊢ c :: Δ` and `c :: Γ ⊢ Δ` carrying
the whole invariant, **including the subformula closure of the re-fired cut**
(which is what `SatCl` at the new cut demands and what the fold cannot inherit
from `R`'s premises, since they are different derivations). -/
def CutFold (S : List Formula) (k : Nat) (Γ Δ : List Formula) (c : Formula) : Prop :=
  ∃ (U1 : SDer true Γ (c :: Δ)) (U2 : SDer true (c :: Γ) Δ),
    scrk U1 ≤ k ∧ scrk U2 ≤ k ∧ SatCl U1 ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U1 ∧ NoCopy b U2) ∧ NoCopyAll S U1 ∧ NoCopyAll S U2

/-- **The `Cut` root closes from its fold**: re-fire the cut at `Γ ⊢ Δ`.  The rank
bound `rank c ≤ k` comes from the parent node's `scrk`, which carries the inner
cut's formula. -/
theorem rowReduct_of_cutFold {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {c : Formula} (hrk : rank c ≤ k) (H : CutFold S k Γ Δ c) :
    RowReduct S k Γ Δ := by
  obtain ⟨U1, U2, h1, h2, hc1, hc2, hclos, hn1, hn2⟩ := H
  refine ⟨SDer.sCut rfl U1 U2, ?_, ?_, ?_⟩
  · rw [scrk_sCut]
    omega
  · exact (satCl_cut rfl U1 U2).mpr ⟨hclos, hc1, hc2⟩
  · exact (noCopyAll_cut_iff rfl U1 U2).mpr ⟨hn1, hn2⟩

/-- The formula of a cut node has rank at most the node's cut rank. -/
theorem rank_le_of_scrk_sCut {k : Nat} {Γ Δ : List Formula} {c : Formula}
    {R1 : SDer true Γ (c :: Δ)} {R2 : SDer true (c :: Γ) Δ}
    (h : scrk (SDer.sCut rfl R1 R2) ≤ k) : rank c ≤ k := by
  rw [scrk_sCut] at h
  omega

/-- **The row is the `ResidualCut` instance at the root-use shape.**  The full
rank step at these instances *is* `RootImpRRow`: `GbMDLFullElim.ResidualCut` for
all ranks, applied at `hc = rfl` and the `→R` node, yields the row's conclusion
with exactly the row's hypotheses. -/
theorem rootImpRRow_of_residualCut (H : ∀ k, ResidualCut k) : RootImpRRow := by
  intro S k Γ Δ Δ₁ a x y ha hm hsub Q R hS hL hR hrank hnd
  exact H k S rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q) R hS hL hR hrank hnd

/-- **The one-step cut at the cut formula.**  From premises `z :: Γ ⊢ a :: Δ` and
`a :: z :: Γ ⊢ Δ` (each of cut rank `≤ k + 1`) the escape reduct
`z :: Γ ⊢ w :: Δ` exists, at cut rank `≤ k + 1`. -/
theorem escapeReduct_cut {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a z w : Formula} (u : SDer true (z :: Γ) (a :: Δ)) (v : SDer true (a :: z :: Γ) Δ)
    (hrank : rank a ≤ k + 1) (hu : scrk u ≤ k + 1) (hv : scrk v ≤ k + 1)
    (husat : SatCl u) (hvsat : SatCl v)
    (hclos : ∀ b ∈ sub a, NoCopy b u ∧ NoCopy b v)
    (hun : NoCopyAll S u) (hvn : NoCopyAll S v) :
    ∃ U' : SDer true (z :: Γ) (w :: Δ), scrk U' ≤ k + 1 ∧ SatCl U' ∧ NoCopyAll S U' := by
  refine ⟨SDer.mono (SDer.sCut rfl u v) (fun x hx => hx)
    (fun x hx => List.mem_cons_of_mem w hx), ?_, ?_, ?_⟩
  · rw [scrk_mono, scrk_sCut]
    omega
  · refine (satCl_mono_iff _ (fun x hx => hx) (fun x hx => List.mem_cons_of_mem w hx)).mpr ?_
    exact (satCl_cut rfl u v).mpr ⟨hclos, husat, hvsat⟩
  · refine (noCopyAll_mono_iff _ (fun x hx => hx)
      (fun x hx => List.mem_cons_of_mem w hx)).mpr ?_
    exact (noCopyAll_cut_iff rfl u v).mpr ⟨hun, hvn⟩

/-- **The escape re-firing exists at the parent's own rank, with the full tail.**
At the `→R` root there *is* a reduct of the fold premise at an escape principal
`z → w ∈ Δ`: weaken `L` to `z :: Γ ⊢ a :: Δ`, weaken `R`'s left context to
`a :: z :: Γ`, and cut on `a`.  The construction uses a cut on `a`, so its cut
rank is `k + 1`, and its right context is the full `Δ`.  Both lie one step
outside the row's discipline (`scrk ≤ k`, tail avoiding `S`): the rank excess and
the wholesale tail are exactly what route 1 cannot pay. -/
theorem escapeReduct_at_succ {S : List Formula} {k : Nat} {Γ Δ Δ₁ Δ' : List Formula}
    {a x y z w : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k)
    (hrank : rank a = k + 1) :
    ∃ U' : SDer true (z :: Γ) (w :: Δ), scrk U' ≤ k + 1 ∧ SatCl U' ∧ NoCopyAll S U' := by
  obtain ⟨hSub, hclL, hclR⟩ :=
    (satCl_cut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')).mp hS.1
  obtain ⟨hnL, hnR⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')).mp hS.2
  have hΓu : ∀ v ∈ Γ, v ∈ z :: Γ := fun v hv => List.mem_cons_of_mem z hv
  have hΓv : ∀ v ∈ a :: Γ, v ∈ a :: z :: Γ := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem z hv)
  exact escapeReduct_cut
    (SDer.mono (SDer.sImpR (Δ := a :: Δ) hm hsub Q) hΓu (fun v hv => hv))
    (SDer.mono (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')
      hΓv (fun v hv => hv))
    (by omega) (by rw [scrk_mono]; omega) (by rw [scrk_mono]; omega)
    (by exact (satCl_mono_iff _ hΓu (fun v hv => hv)).mpr hclL)
    (by exact (satCl_mono_iff _ hΓv (fun v hv => hv)).mpr hclR)
    (by
      intro b hb
      exact ⟨(noCopy_mono_iff (a := b) _ hΓu (fun v hv => hv)).mpr (hSub b hb).1,
        (noCopy_mono_iff (a := b) _ hΓv (fun v hv => hv)).mpr (hSub b hb).2⟩)
    ((noCopyAll_mono_iff _ hΓu (fun v hv => hv)).mpr hnL)
    ((noCopyAll_mono_iff _ hΓv (fun v hv => hv)).mpr hnR)

/-- **The escape fold at the parent's rank.**  If in addition `Δ` avoids the
component `S`, the construction of `escapeReduct_at_succ` is exactly
`ImpRFold S (k + 1) Γ Δ z w` (with the wholesale tail `Δ₁' = Δ`).  So the fold at
an escape principal is available at rank `k + 1`; the row demands `k`. -/
theorem impRFold_succ_of_escape {S : List Formula} {k : Nat} {Γ Δ Δ₁ Δ' : List Formula}
    {a x y z w : Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ} {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hm' : Formula.imp z w ∈ Δ} {hsub' : ∀ v ∈ Δ', v ∈ Δ}
    {R' : SDer true (z :: a :: Γ) (w :: Δ')}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (hR : scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k)
    (hrank : rank a = k + 1) (havΔ : ∀ v ∈ S, v ∉ Δ) :
    ImpRFold S (k + 1) Γ Δ z w := by
  obtain ⟨U', h1, h2, h3⟩ := escapeReduct_at_succ hS hL hR hrank
  exact ⟨Δ, U', fun v hv => hv, havΔ, h1, h2, h3⟩

/-- **The exact root decomposition of the row.**  The row follows from three
shape obligations:

* the `→R` root, from its fold (`HimpR`);
* the `Cut` root, from its fold (`Hcut`);
* the `→L`-rooted-at-the-cut-formula root, which no re-firing reaches and which
  is therefore stated as a direct-reduct obligation (`HimpL`).

Every other root is a theorem of §4, and the left contraction is dispatched
first. -/
theorem rootImpRRow_of_folds
    (HimpR : ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ Δ' : List Formula}
      {a x y z w : Formula} (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
      (R' : SDer true (z :: a :: Γ) (w :: Δ')),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
      scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
      ImpRFold S k Γ Δ z w)
    (Hcut : ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
      (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sCut rfl R1 R2)) →
      scrk (SDer.sCut rfl R1 R2) ≤ k →
      CutFold S k Γ Δ c)
    (HimpL : ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula}
      {a x y z w : Formula} (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (hEq : Formula.imp z w = a) (Γ₁ : List Formula)
      (hm' : Formula.imp z w ∈ a :: Γ) (hsub' : ∀ v ∈ Γ₁, v ∈ a :: Γ)
      (R1 : SDer true Γ₁ (z :: Δ)) (R2 : SDer true (w :: Γ₁) Δ),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2)) →
      scrk (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2) ≤ k →
      RowReduct S k Γ Δ) :
    RootImpRRow := by
  intro S k Γ Δ Δ₁ a x y ha hm hsub Q R hS hL hR hrank hnd
  by_cases hmemΓ : a ∈ Γ
  · exact rowReduct_of_mem_left hS hR hmemΓ
  · cases R with
    | ax hp hq =>
        exact rowReduct_R_ax (S := S) (k := k) (ha := ha) (hp := hp) (hq := hq)
    | botL hb =>
        exact rowReduct_R_botL (S := S) (k := k) (ha := ha) (hb := hb)
    | sImpL hm' hsub' R1 R2 =>
        rcases List.mem_cons.mp hm' with heq | hin
        · exact HimpL S k ha hm hsub Q heq _ hm' hsub' R1 R2 hS hR
        · exact rowReduct_R_sImpL (ha := ha) hS hR (fun h => hmemΓ (h ▸ hin))
    | sImpR hm' hsub' R' =>
        exact rowReduct_of_impRFold (hm' := hm')
          (HimpR S k ha hm hsub Q hm' hsub' R' hS hR)
    | sFour hm' hsub' R' => exact rowReduct_R_sFour (ha := ha) hS hR
    | sT hm' hsub' R' => exact rowReduct_R_sT (ha := ha) hS hR
    | sMon h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sMon (ha := ha) hS hR
    | sD1 h1 hsub' R' => exact rowReduct_R_sD1 (ha := ha) hS hR
    | sD2 h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sD2 (ha := ha) hS hR
    | sCut hc' R1 R2 =>
        exact rowReduct_of_cutFold (rank_le_of_scrk_sCut hR)
          (Hcut S k ha hm hsub Q R1 R2 hS hR)

/-! ## 7. Why the fold roots do not close -/

/-- **The fold's target context is not a congruence of the premise's context.**
If `a ∉ Γ` and `a ≠ z`, the contexts `z :: a :: Γ` and `z :: Γ` have different
members, so `SDer.congr` cannot transport `R'` to the fold's target; the only
monotone transport (`SDer.mono`) enlarges, and it too cannot shrink.  The fold is
therefore a genuinely new derivation obligation. -/
theorem no_congr_drop {a z : Formula} {Γ : List Formula} (hz : a ≠ z) (hΓ : a ∉ Γ) :
    ¬ (∀ x, x ∈ (z :: a :: Γ) ↔ x ∈ (z :: Γ)) := by
  intro h
  have hmem : a ∈ (z :: a :: Γ) := List.mem_cons_of_mem _ List.mem_cons_self
  have hcon : a ∈ (z :: Γ) := (h a).mp hmem
  rcases List.mem_cons.mp hcon with heq | hin
  · exact hz heq
  · exact hΓ hin

/-- A `→L` node at `Γ ⊢ Δ` whose principal is `a` forces `a ∈ Γ`.  Hence at the
`→L`-at-the-cut-formula root with `a ∉ Γ` (the contraction case being
`rowReduct_of_mem_left`) the re-firing of `→L` at `a` does not exist at all: the
root's reduct must be rooted elsewhere. -/
theorem mem_left_of_sImpL_principal {a x y : Formula} {Γ Δ : List Formula}
    (hm : Formula.imp x y ∈ Γ) (hEq : Formula.imp x y = a) : a ∈ Γ := by
  rw [← hEq]
  exact hm

/-! ### The implication-free instance

`Γ = [atom 2, atom 0]`, `Δ = [atom 2]`, `a = atom 1 → atom 0`: the left premise is
`→R` at `a` over the initial sequent `atom 0`, and the right premise is `→L` *at
`a`* over two initial sequents.  Every row hypothesis holds, including the
non-deletion condition (`UsesRoot a R` kills `DelCut`), the cut's conclusion is
closed, and `Δ` contains no implication — so no escape premise exists. -/

/-- The instance's left context. -/
abbrev instΓ : List Formula := [Formula.atom 2, Formula.atom 0]

/-- The instance's right context: a single atom, hence implication-free. -/
abbrev instΔ : List Formula := [Formula.atom 2]

/-- The instance's cut formula: `atom 1 → atom 0`. -/
abbrev instA : Formula := Formula.imp (Formula.atom 1) (Formula.atom 0)

/-- The left `→R` premise at the empty tail: `atom 1 :: Γ ⊢ atom 0`, initial. -/
abbrev instQ : SDer true (Formula.atom 1 :: instΓ) (Formula.atom 0 :: []) :=
  SDer.ax (p := 0) (Γ := Formula.atom 1 :: instΓ) (Δ := [Formula.atom 0])
    (by simp [instΓ]) (by simp)

/-- The left premise: `→R` at the cut formula `atom 1 → atom 0`. -/
abbrev instL : SDer true instΓ (instA :: instΔ) :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 0)
    (Γ := instΓ) (Δ := instA :: instΔ) (Δ₁ := ([] : List Formula))
    (by simp [instA, instΔ]) (by simp) instQ

/-- The `→L` premise over the tail `[atom 2]`: `atom 2 ⊢ atom 1, atom 2`. -/
abbrev instR1 : SDer true [Formula.atom 2] (Formula.atom 1 :: instΔ) :=
  SDer.ax (p := 2) (Γ := [Formula.atom 2]) (Δ := Formula.atom 1 :: instΔ)
    (by simp) (by simp [instΔ])

/-- The second `→L` premise: `atom 0, atom 2 ⊢ atom 2`. -/
abbrev instR2 : SDer true (Formula.atom 0 :: [Formula.atom 2]) instΔ :=
  SDer.ax (p := 2) (Γ := Formula.atom 0 :: [Formula.atom 2]) (Δ := instΔ)
    (by simp) (by simp [instΔ])

/-- The right premise: `→L` **at the cut formula** over initial sequents.  This is
the `UsesRoot a R` shape, which kills `DelCut`. -/
abbrev instR : SDer true (instA :: instΓ) instΔ :=
  SDer.sImpL (x := Formula.atom 1) (y := Formula.atom 0)
    (Γ := instA :: instΓ) (Δ := instΔ) (Γ₁ := [Formula.atom 2])
    (by simp [instA]) (by simp [instΓ]) instR1 instR2

/-- The cut node of the implication-free instance. -/
abbrev instCut : SDer true instΓ instΔ := SDer.sCut rfl instL instR

theorem inst_satCl : SatCl instCut := by
  rw [instCut, satCl_cut]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hb' : b = Formula.imp (Formula.atom 1) (Formula.atom 0) ∨
        b = Formula.atom 1 ∨ b = Formula.atom 0 := by
      simpa only [instA, sub, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] using hb
    rcases hb' with rfl | rfl | rfl
    · exact ⟨by simp [instL, instQ, NoCopy], by simp [instR, instR1, instR2, NoCopy]⟩
    · exact ⟨by simp [instL, instQ, NoCopy], by simp [instR, instR1, instR2, NoCopy]⟩
    · exact ⟨by simp [instL, instQ, NoCopy], by simp [instR, instR1, instR2, NoCopy]⟩
  · simp only [instL, SatCl]
  · simp only [instR, SatCl]
    exact ⟨by simp only [instR1, SatCl], by simp only [instR2, SatCl]⟩

theorem inst_satClS : SatClS [] instCut :=
  ⟨inst_satCl, fun z hz => by simp at hz⟩

theorem inst_scrk_L : scrk instL ≤ 0 := by
  have h : scrk instL = 0 := by simp only [instL, scrk_sImpR, instQ, scrk_ax]
  omega

theorem inst_scrk_R : scrk instR ≤ 0 := by
  have h : scrk instR = 0 := by
    simp only [instR, scrk_sImpL, instR1, instR2, scrk_ax]
    simp
  omega

theorem inst_rank : rank instA = 0 + 1 := by
  simp [instA]

theorem inst_not_del : ¬ (DelCut instL instR ∧ AllDel instL ∧ AllDel instR) := by
  rintro ⟨hdel, -, -⟩
  rcases hdel with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1 (by simp [UsesRoot, instL, instA])
  · exact h1 (by simp [UsesRoot, instR, instA])

theorem inst_no_imp : ∀ z ∈ instΔ, ∀ x' y', z ≠ Formula.imp x' y' := by
  intro z hz x' y' h
  have hz' : z = Formula.atom 2 := by simpa [instΔ] using hz
  subst hz'
  cases h

/-- **No escape premise exists at the instance**: `Δ` has no implication at all,
so no `→R` node can conclude `Γ ⊢ Δ` — the reduct must be rooted elsewhere. -/
theorem inst_no_escape : ¬ EscapePremise [] 0 instΓ instΔ := by
  rintro ⟨Δ₁', x', y', U', hm', -, -, -, -, -⟩
  exact inst_no_imp (Formula.imp x' y') hm' x' y' rfl

/-- The instance's conclusion is closed: the initial sequent `atom 2`. -/
theorem inst_rowReduct : RowReduct [] 0 instΓ instΔ := by
  refine ⟨SDer.ax (p := 2) (Γ := instΓ) (Δ := instΔ) (by simp [instΓ]) (by simp [instΔ]),
    ?_, ?_, ?_⟩
  · rw [scrk_ax]
    omega
  · simp only [SatCl]
  · intro z _
    simp only [NoCopy]

/-- **The implication-free instance, assembled and kernel-checked.**  The full row
hypothesis list holds (`SatClS`, the two rank bounds, the rank equation, the
non-deletion condition), the row's reduct exists (the conclusion is closed), and
no escape premise — hence no re-firing of `→R` at any principal of `Δ` — exists.
This is the exact sense in which route 1 is not universal: the escape principal
may be absent. -/
theorem rootImpR_instance :
    SatClS [] instCut ∧ scrk instL ≤ 0 ∧ scrk instR ≤ 0 ∧ rank instA = 0 + 1 ∧
      ¬ (DelCut instL instR ∧ AllDel instL ∧ AllDel instR) ∧
      ¬ EscapePremise [] 0 instΓ instΔ ∧ RowReduct [] 0 instΓ instΔ :=
  ⟨inst_satClS, inst_scrk_L, inst_scrk_R, inst_rank, inst_not_del, inst_no_escape,
    inst_rowReduct⟩

/-- The instance's left premise has the row's `→R` shape, explicitly. -/
theorem instL_shape :
    instL = SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 0)
      (Γ := instΓ) (Δ := instA :: instΔ) (Δ₁ := ([] : List Formula))
      (by simp [instA, instΔ]) (by simp) instQ := rfl

/-- The instance's right premise is `→L` at the cut formula, explicitly. -/
theorem instR_shape :
    instR = SDer.sImpL (x := Formula.atom 1) (y := Formula.atom 0)
      (Γ := instA :: instΓ) (Δ := instΔ) (Γ₁ := [Formula.atom 2])
      (by simp [instA]) (by simp [instΓ]) instR1 instR2 := rfl

end Scripture.Vedic.GbMDLResidualRoot
