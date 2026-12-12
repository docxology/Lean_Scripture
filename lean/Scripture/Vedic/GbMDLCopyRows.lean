import Scripture.Vedic.GbMDLEndgame
import Scripture.Vedic.GbMDLDeepBranch
import Scripture.Vedic.GbMDLBranchGeneral
import Scripture.Vedic.GbMDLEssentialRoot

/-!
# Layer 3 — GbMDL: the live-use copying rows of the frontier cut

`GbMDLEndgame` reduced the component-carrying rank step `SatClSStep` to the
frontier `FrontierCut` and named its remaining content: the live-use copying
rows (left `→L` / `T` / `Cut`, right `→R` / `Cut`), the obligation-root pairs,
and the deletable cuts outside `AllDel`.  This module attacks the copying rows —
the rank-uniform core of the frontier — and pins each of the five to its exact
content.

## The five rows, exactly

A row is read at the last rule of the premise that holds the cut formula in the
cut formula's *position* (`GbMDLDeepUse` §2–§3).  `RectLeft` / `RectRight`
delete every row at which that rule does not copy the position into a premise
conclusion, and every row at which it does but the copying premise is passive;
the live-use copying rows are exactly the complement at the copying rules (§2
below), and they are the five rows.  In each, `L : Γ ⊢ a :: Δ` is the left
premise and `R : a :: Γ ⊢ Δ` the right premise of a cut on `a`.

* **Left `→L`**: `L = sImpL hm hsub P1 P2` with `P1 : T ⊢ x :: a :: Δ`,
  `P2 : y :: T ⊢ a :: Δ`, `Uses a P1 ∨ Uses a P2`.  The position `a :: Δ` is
  copied into both premises.  The commuting reduct `leftImpLComm` cuts both
  premises against `R` (the merges `leftImpLCut₁`, `leftImpLCut₂`, cuts on `a`)
  and re-fires `→L` at the merged tail `T ++ Γ`.
* **Left `T`**: `L = sT hm hsub B` with `B : b :: T ⊢ a :: Δ`, `Uses a B`.  The
  position is copied verbatim; the reduct `leftTComm` cuts `B` against `R` (the
  merge `leftTCut`) and re-fires `T`.
* **Left `Cut`**: `L = sCut hcL u v` with `u : Γ ⊢ b :: a :: Δ`,
  `v : b :: Γ ⊢ a :: Δ`, `Uses a u ∨ Uses a v`; the reduct `leftCutComm` is the
  nested reduct (two `a`-merges `leftCutCut₁`, `leftCutCut₂`, a re-fired cut on
  `b`).
* **Right `→R`**: `R = sImpR hm hsub Q` with `Q : x :: a :: Γ ⊢ y :: Δ₁`,
  `Uses a Q`.  The position `a :: Γ` is copied verbatim; the reduct
  `rightImpRComm` merges `L` into `Q` (the cut `rightImpRCut` on `a`) and
  re-fires `→R` at the merged tail `Δ ++ Δ₁`.
* **Right `Cut`**: `R = sCut hcR u v` with `u : a :: Γ ⊢ b :: Δ`,
  `v : b :: a :: Γ ⊢ Δ`, `Uses a u ∨ Uses a v`; the reduct `rightCutComm` is the
  mirror nested reduct (`rightCutCut₁`, `rightCutCut₂`, a cut on `b`).

## What is proved

### §1. Vocabulary

* `RowReduct` — the exact obligation of a row: `∃ t' : SDer true Γ Δ,
  scrk t' ≤ k ∧ SatClS S t'`.  `RowReductSucc` is the one-step relaxation.
* `MergeStepUpTo` / `CutStepUpTo` — the residual at a single cut node, at a
  bound on the node's `ssize`; `mergeStepUpTo_of_cutStepUpTo` shows that the
  merged form the rows consume is implied by the residual.

### §2. The matrix complement is exactly the live-use copying rows

* `not_rectLeft_sImpL_iff`, `not_rectLeft_sT_iff`, `not_rectLeft_sCut_iff` and
  the right duals: at a copying rule the matrix fails **iff** the copied
  position is used in a premise.
* `leftCopyRow_census` / `rightCopyRow_census` — the exact census: a premise
  that fails the matrix is one of the three (resp. two) named live-use copying
  shapes, and nothing else fails it.
* `not_usesRoot_sImpL`, `not_usesRoot_sT`, `not_usesRoot_sCut` and the right
  duals: under `a ∉ Γ` (resp. `a ∉ Δ`) none of the five rows root-uses the cut
  formula, so `copyRow_not_principalPair` keeps them outside
  `PrincipalPairImpBox`.  The deep-branch dual
  `GbMDLDeepBranch.impRFold_of_usesRoot` consumes `UsesRoot` and therefore does
  not reach them either: the copying rows are exactly the *strictly deep*
  (non-root) surface there.

### §3. Left `→L`

* `leftImpL_row_at_succ_of_tail` — the commuting reduct exists at rank `k + 1`
  carrying `SatClS S` under the tail discipline `∀ z ∈ S, z ∉ T ++ Γ` (the
  re-fired `→L`'s explicit tail is `T ++ Γ`); `scrk_leftImpLComm` states that
  its cut rank is *exactly* `k + 1`.
* `leftImpL_row_of_inner_of_tail` — **the rank-`k` closure**: the two inner
  `a`-cuts replaced by rank-`k` reducts (`MergeStepUpTo k n`), plus the tail
  discipline.
* `leftImpL_row_of_avoid_univ` — unconditional on the disjoint-universe fragment.
* `leftImpL_commutation_obstructed` — the tail discipline is not implied.

### §4. Left `T` — one inner cut, the same two ingredients.

### §5. Left `Cut` — component-transparent, but a new cut on `b`

The re-fired node is a cut and has **no explicit tail**, so the tail discipline
never arises; what is needed instead is the *sibling closure*
`NoCopyAll (sub b) R` (the new cut on `b` must be saturated).

* `nestedL_scrk` — the nested reduct's rank is `k + 1` from the two `a`-cuts;
  the re-fired cut on `b` contributes `rank b ≤ k`.
* `leftCut_row_at_succ_of_subB`, `leftCut_row_of_inner_of_subB` (inner reducts
  at the grown component `S ++ sub b`), `leftCut_row_of_avoid_univ`.
* `leftCut_sibling_needed` — an inhabited row instance
  (`GbMDLNestedCut.nestedU/V/R`) that is a live-use copying row (`Uses a v`),
  with all ranks within budget at `k = 0`, on which the sibling closure **fails**
  and the canonical nested reduct is **not saturated**: the deficit of the
  canonical route at this row is a component, not a rank (whether some other
  reduct exists is not decided here).

### §6. Right `→R` — one inner cut, the same two ingredients as left `→L`.

### §7. Right `Cut` — the mirror of §5

* `nestedR_scrk`, `rightCut_row_at_succ_of_subB`,
  `rightCut_row_of_inner_of_subB`, `rightCut_row_of_avoid_univ`.
* `rightCut_sibling_necessary` — **the exact conditional**: saturation of the
  canonical nested reduct *forces* the sibling closure `NoCopyAll (sub b) L`
  (`GbMDLNestedCut.nestedRReduct_satCl_imp_sibling` at the row's reduct), so no
  rank step substitutes for it on the canonical route.  The non-implication of
  the sibling closure is exhibited on the left row (`leftCut_sibling_needed`);
  the right shape is its exact mirror.

### §8. The deep-use census

`leftImpL_deepUse`, `leftT_deepUse`, `leftCut_deepUse`, `rightImpR_deepUse`,
`rightCut_deepUse`: each of the five rows is a `GbMDLDeepUse.DeepUse` instance of
the copying premise.  This is the precise sense in which the rows are the
strictly-deep surface that `UsesRoot` / `PrincipalPairImpBox` /
`GbMDLDeepBranch.impRFold_of_usesRoot` do not reach.

## What remains, exactly

1. **Per-row status.**  Left `→L`, left `T`, right `→R`: *conditional* — the
   rank-`k` reduct is the corresponding `..._row_of_inner_of_tail`, consuming
   the residual at the row's (one or two) strictly smaller inner cuts and the
   tail discipline (`S ∩ (T ++ Γ) = ∅`, resp. `S ∩ (Δ ++ Δ₁) = ∅`), which is not
   implied from the row data (`..._commutation_obstructed`).  Left `Cut`, right
   `Cut`: *conditional*, and not by a rank step on the canonical route — the
   content is the sibling closure `NoCopyAll (sub b) R` (resp. `L`), exhibited
   non-implied on the left (`leftCut_sibling_needed`) and necessary on the right
   (`rightCut_sibling_necessary`).  All five are *closed* on the
   disjoint-universe fragment at every rank (`..._row_of_avoid_univ`).
2. **The descent.**  Every rank-`k` closure above consumes `MergeStepUpTo k n`
   at nodes strictly smaller in `ssize`, on the *same* cut formula `a` at the
   *same* rank equation `rank a = k + 1`.  The copying rows therefore introduce
   no new rank axis and no new cut formula: they are self-similar descent steps,
   and a well-founded induction on `ssize` disposing of the obligation-root
   pairs and the `¬ AllDel` rows of `GbMDLEndgame` would close the frontier.
3. **The two disciplines are the exact residual** at the copying rows: the tail
   disciplines and the two sibling closures, with the kernel-checked
   obstructions above as the honest partials.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLCopyRows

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

/-! ## 1. Vocabulary: the obligation and the residual the rows consume -/

/-- **The exact reduct obligation of a row**: a derivation of the cut's own
conclusion, of cut rank at most `k`, carrying the pair `SatClS S` (saturation
plus the premise-side component). -/
def RowReduct (S : List Formula) (k : Nat) (Γ Δ : List Formula) : Prop :=
  ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- The one-rank-step relaxation of `RowReduct`: a reduct at rank `k + 1`. -/
def RowReductSucc (S : List Formula) (k : Nat) (Γ Δ : List Formula) : Prop :=
  ∃ t' : SDer true Γ Δ, scrk t' ≤ k + 1 ∧ SatClS S t'

/-- **The residual at one merged cut node**, with a bound on the node's size.
Every copying row's reduct is built by replacing the `a`-cuts of its commuting
reduct by rank-`k` reducts; each replaced node is a `merge` on the *same* cut
formula `a` at the *same* rank equation.  This is the exact hypothesis consumed. -/
def MergeStepUpTo (k n : Nat) : Prop :=
  ∀ (S : List Formula) {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a : Formula}
    (s1 : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: Γ₂) Δ₂),
    ssize (SDer.merge s1 s2) ≤ n → SatClS S (SDer.merge s1 s2) →
    scrk s1 ≤ k → scrk s2 ≤ k → rank a = k + 1 →
      ∃ t' : SDer true (Γ₁ ++ Γ₂) (Δ₁ ++ Δ₂), scrk t' ≤ k ∧ SatClS S t'

/-- **The residual at one cut node**, at a bound on the node's `ssize`. -/
def CutStepUpTo (k n : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    ssize (SDer.sCut rfl L R) ≤ n → SatClS S (SDer.sCut rfl L R) →
    scrk L ≤ k → scrk R ≤ k → rank a = k + 1 → RowReduct S k Γ Δ

/-- The merged form is implied by the cut form: `merge` is the shared-context
cut with both premises transported into the merged contexts. -/
theorem mergeStepUpTo_of_cutStepUpTo {k n : Nat} (H : CutStepUpTo k n) :
    MergeStepUpTo k n := by
  intro S Γ₁ Δ₁ Γ₂ Δ₂ a s1 s2 hsz hS h1 h2 hrank
  have hΓ : ∀ x ∈ Γ₁, x ∈ Γ₁ ++ Γ₂ := fun x hx => List.mem_append_left _ hx
  have hΔ₁ : ∀ x ∈ a :: Δ₁, x ∈ a :: (Δ₁ ++ Δ₂) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ hx)
  have hΓ₂ : ∀ x ∈ a :: Γ₂, x ∈ a :: (Γ₁ ++ Γ₂) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ hx)
  have hΔ₂ : ∀ x ∈ Δ₂, x ∈ Δ₁ ++ Δ₂ := fun x hx => List.mem_append_right _ hx
  have hSz : ssize (SDer.sCut rfl (SDer.mono s1 hΓ hΔ₁) (SDer.mono s2 hΓ₂ hΔ₂)) ≤ n := by
    simpa only [SDer.merge, ssize_sCut, ssize_mono] using hsz
  have hSat : SatClS S (SDer.sCut rfl (SDer.mono s1 hΓ hΔ₁) (SDer.mono s2 hΓ₂ hΔ₂)) := by
    simpa only [SDer.merge] using hS
  exact H S (SDer.mono s1 hΓ hΔ₁) (SDer.mono s2 hΓ₂ hΔ₂) hSz hSat
    (by rw [scrk_mono]; exact h1) (by rw [scrk_mono]; exact h2) hrank

/-! ## 2. The matrix complement is exactly the live-use copying rows -/

/-- At a `→L` root the left matrix is the passivity of both premises. -/
theorem not_rectLeft_sImpL_iff {a : Formula} {Γ Δ T : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ T, z ∈ Γ}
    {P1 : SDer true T (x :: a :: Δ)} {P2 : SDer true (y :: T) (a :: Δ)} :
    (¬ RectLeft a (SDer.sImpL hm hsub P1 P2)) ↔ (Uses a P1 ∨ Uses a P2) := by
  simp only [RectLeft]
  constructor
  · intro h
    by_cases h1 : Uses a P1
    · exact Or.inl h1
    · by_cases h2 : Uses a P2
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ h
  · rintro (h1 | h2) ⟨h1', h2'⟩
    · exact h1' h1
    · exact h2' h2

/-- At a `T` root the left matrix is the premise's passivity. -/
theorem not_rectLeft_sT_iff {a b : Formula} {Γ Δ T : List Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ T, z ∈ Γ}
    {B : SDer true (b :: T) (a :: Δ)} :
    (¬ RectLeft a (SDer.sT hm hsub B)) ↔ Uses a B := by
  simp only [RectLeft]
  constructor
  · intro h
    by_cases hB : Uses a B
    · exact hB
    · exact absurd hB h
  · intro h hn
    exact hn h

/-- At a left `Cut` root the left matrix is the passivity of both premises. -/
theorem not_rectLeft_sCut_iff {a b : Formula} {Γ Δ : List Formula}
    (hc : (true : Bool) = true)
    {u : SDer true Γ (b :: a :: Δ)} {v : SDer true (b :: Γ) (a :: Δ)} :
    (¬ RectLeft a (SDer.sCut hc u v)) ↔ (Uses a u ∨ Uses a v) := by
  simp only [RectLeft]
  constructor
  · intro h
    by_cases h1 : Uses a u
    · exact Or.inl h1
    · by_cases h2 : Uses a v
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ h
  · rintro (h1 | h2) ⟨h1', h2'⟩
    · exact h1' h1
    · exact h2' h2

/-- At a `→R` root the right matrix is the premise's passivity. -/
theorem not_rectRight_sImpR_iff {a x y : Formula} {Γ Δ Δ₁ : List Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {Q : SDer true (x :: a :: Γ) (y :: Δ₁)} :
    (¬ RectRight a (SDer.sImpR hm hsub Q)) ↔ Uses a Q := by
  simp only [RectRight]
  constructor
  · intro h
    by_cases hQ : Uses a Q
    · exact hQ
    · exact absurd hQ h
  · intro h hn
    exact hn h

/-- At a right `Cut` root the right matrix is the passivity of both premises. -/
theorem not_rectRight_sCut_iff {a b : Formula} {Γ Δ : List Formula}
    (hc : (true : Bool) = true)
    {u : SDer true (a :: Γ) (b :: Δ)} {v : SDer true (b :: a :: Γ) Δ} :
    (¬ RectRight a (SDer.sCut hc u v)) ↔ (Uses a u ∨ Uses a v) := by
  simp only [RectRight]
  constructor
  · intro h
    by_cases h1 : Uses a u
    · exact Or.inl h1
    · by_cases h2 : Uses a v
      · exact Or.inr h2
      · exact absurd ⟨h1, h2⟩ h
  · rintro (h1 | h2) ⟨h1', h2'⟩
    · exact h1' h1
    · exact h2' h2

/-- The left `→L` row never root-uses the cut formula under `a ∉ Γ`. -/
theorem not_usesRoot_sImpL {a x y : Formula} {Γ Δ T : List Formula}
    (hm : Formula.imp x y ∈ Γ) (haΓ : a ∉ Γ) :
    ∀ {hsub : ∀ z ∈ T, z ∈ Γ} {P1 : SDer true T (x :: a :: Δ)}
      {P2 : SDer true (y :: T) (a :: Δ)},
      ¬ UsesRoot a (SDer.sImpL hm hsub P1 P2) := by
  intro hsub P1 P2 h
  simp only [UsesRoot] at h
  exact haΓ (by rw [h]; exact hm)

/-- The left `T` row never root-uses the cut formula under `a ∉ Γ`. -/
theorem not_usesRoot_sT {a b : Formula} {Γ Δ T : List Formula}
    (hm : Formula.box b ∈ Γ) (haΓ : a ∉ Γ) :
    ∀ {hsub : ∀ z ∈ T, z ∈ Γ} {B : SDer true (b :: T) (a :: Δ)},
      ¬ UsesRoot a (SDer.sT hm hsub B) := by
  intro hsub B h
  simp only [UsesRoot] at h
  exact haΓ (by rw [h]; exact hm)

/-- The left `Cut` row never root-uses the cut formula: a cut root has no use. -/
theorem not_usesRoot_sCut {a b : Formula} {Γ Δ : List Formula}
    (hc : (true : Bool) = true)
    {u : SDer true Γ (b :: a :: Δ)} {v : SDer true (b :: Γ) (a :: Δ)} :
    ¬ UsesRoot a (SDer.sCut hc u v) := by
  simp only [UsesRoot]
  exact fun h => h

/-- The right `→R` row never root-uses the cut formula under `a ∉ Δ`. -/
theorem not_usesRoot_right_sImpR {a x y : Formula} {Γ Δ Δ₁ : List Formula}
    (hm : Formula.imp x y ∈ Δ) (haΔ : a ∉ Δ) :
    ∀ {hsub : ∀ z ∈ Δ₁, z ∈ Δ} {Q : SDer true (x :: a :: Γ) (y :: Δ₁)},
      ¬ UsesRoot a (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ₁) hm hsub Q) := by
  intro hsub Q h
  simp only [UsesRoot] at h
  exact haΔ (by rw [h]; exact hm)

/-- The right `Cut` row never root-uses the cut formula. -/
theorem not_usesRoot_right_sCut {a b : Formula} {Γ Δ : List Formula}
    (hc : (true : Bool) = true)
    {u : SDer true (a :: Γ) (b :: Δ)} {v : SDer true (b :: a :: Γ) Δ} :
    ¬ UsesRoot a (SDer.sCut hc u v) := by
  simp only [UsesRoot]
  exact fun h => h

/-- **No copying row is a `PrincipalPairImpBox` instance**: the implication/box
principal theorem `GbMDLEndgame.principalPair_reduct` therefore never covers
them. -/
theorem copyRow_not_principalPair {a : Formula} {Γ Δ : List Formula}
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hL : ¬ UsesRoot a L) : ¬ PrincipalPairImpBox a L R :=
  fun h => hL h.1

/-! ## 3. Context trim helpers -/

/-- `T ++ Γ` has the members of `Γ` when `T ⊆ Γ`. -/
theorem mem_append_of_sub {T Γ : List Formula} (hsub : ∀ z ∈ T, z ∈ Γ) :
    ∀ z, z ∈ T ++ Γ ↔ z ∈ Γ := by
  intro z
  constructor
  · intro hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hsub z hz
    · exact hz
  · intro hz
    exact List.mem_append_right _ hz

/-- `Δ ++ Δ` has the members of `Δ`. -/
theorem mem_append_self {Δ : List Formula} : ∀ z, z ∈ Δ ++ Δ ↔ z ∈ Δ := by
  intro z
  constructor
  · intro hz
    rcases List.mem_append.mp hz with hz | hz <;> exact hz
  · intro hz
    exact List.mem_append_left _ hz

/-- `Δ ++ Δ₁` has the members of `Δ` when `Δ₁ ⊆ Δ`. -/
theorem mem_append_of_sub_right {Δ Δ₁ : List Formula} (hsub : ∀ z ∈ Δ₁, z ∈ Δ) :
    ∀ z, z ∈ Δ ++ Δ₁ ↔ z ∈ Δ := by
  intro z
  constructor
  · intro hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hz
    · exact hsub z hz
  · intro hz
    exact List.mem_append_left _ hz

/-! ## 4. The left `→L` copying row -/

/-- The left `→L` row's first inner cut: `P1` swapped so the cut formula sits at
the head of its right context, cut against the right premise. -/
def leftImpLCut₁ {T Γ Δ : List Formula} {a x : Formula}
    (P1 : SDer true T (x :: a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    SDer true (T ++ Γ) (x :: (Δ ++ Δ)) :=
  SDer.merge (SDer.congr P1 (fun _ => Iff.rfl) (fun z => mem_cons_swap x a Δ z)) R

/-- The left `→L` row's second inner cut. -/
def leftImpLCut₂ {T Γ Δ : List Formula} {a y : Formula}
    (P2 : SDer true (y :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    SDer true (y :: (T ++ Γ)) (Δ ++ Δ) :=
  SDer.merge P2 R

/-- **The left `→L` row's commuting reduct**: both premises cut against `R` and
`→L` re-fired at the merged tail `T ++ Γ`. -/
def leftImpLComm {T Γ Δ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) : SDer true (T ++ Γ) (Δ ++ Δ) :=
  SDer.sImpL (Γ := T ++ Γ) (Δ := Δ ++ Δ) (Γ₁ := T ++ Γ)
    (List.mem_append_right _ hm) (fun z hz => hz)
    (leftImpLCut₁ P1 R) (leftImpLCut₂ P2 R)

/-- The two inner cuts of the row are `a`-cuts of cut rank exactly `k + 1`. -/
theorem scrk_leftImpLCut₁ {T Γ Δ : List Formula} {a x : Formula} {k : Nat}
    (P1 : SDer true T (x :: a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (h1 : scrk P1 ≤ k) (hR : scrk R ≤ k) (hrank : rank a = k + 1) :
    scrk (leftImpLCut₁ P1 R) = k + 1 := by
  rw [leftImpLCut₁, scrk_merge, scrk_congr]
  omega

/-- The second inner cut has the same cut rank. -/
theorem scrk_leftImpLCut₂ {T Γ Δ : List Formula} {a y : Formula} {k : Nat}
    (P2 : SDer true (y :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (h2 : scrk P2 ≤ k) (hR : scrk R ≤ k) (hrank : rank a = k + 1) :
    scrk (leftImpLCut₂ P2 R) = k + 1 := by
  rw [leftImpLCut₂, scrk_merge]
  omega

/-- **The re-firing's exact rank**: the left `→L` commutant has cut rank exactly
`k + 1` — the rank step is the two `a`-merges, not the re-fired rule. -/
theorem scrk_leftImpLComm {T Γ Δ : List Formula} {a x y : Formula} {k : Nat}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hL : scrk (SDer.sImpL hm hsub P1 P2) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) :
    scrk (leftImpLComm hm hsub P1 P2 R) = k + 1 := by
  have h1 : scrk P1 ≤ k := by rw [scrk_sImpL] at hL; omega
  have h2 : scrk P2 ≤ k := by rw [scrk_sImpL] at hL; omega
  rw [leftImpLComm, scrk_sImpL, scrk_leftImpLCut₁ P1 R h1 hR hrank,
    scrk_leftImpLCut₂ P2 R h2 hR hrank]
  omega

/-- The first inner cut carries the pair whenever the parent cut does. -/
theorem satClS_leftImpLCut₁ {S : List Formula} {T Γ Δ : List Formula}
    {a x y : Formula} {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ T, z ∈ Γ}
    {P1 : SDer true T (x :: a :: Δ)} {P2 : SDer true (y :: T) (a :: Δ)}
    {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R)) :
    SatClS S (leftImpLCut₁ P1 R) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl (SDer.sImpL hm hsub P1 P2) R).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl (SDer.sImpL hm hsub P1 P2) R).mp hnc
  obtain ⟨-, hcs1, _⟩ := (satClS_sImpL_iff (s1 := P1) (s2 := P2)).mp ⟨hclL, hnL⟩
  refine (satClS_merge_iff _ R).mpr ⟨fun b hb => ⟨?_, (hclos b hb).2⟩, ?_,
    ⟨hclR, hnR⟩⟩
  · exact (noCopy_congr_iff P1 (fun _ => Iff.rfl)
      (fun z => mem_cons_swap x a Δ z)).mpr
      (((noCopy_sImpL_iff (a := b)).mp ((hclos b hb).1)).2.1)
  · exact (satClS_congr_iff P1 (fun _ => Iff.rfl)
      (fun z => mem_cons_swap x a Δ z)).mpr hcs1

/-- The second inner cut carries the pair whenever the parent cut does. -/
theorem satClS_leftImpLCut₂ {S : List Formula} {T Γ Δ : List Formula}
    {a x y : Formula} {hm : Formula.imp x y ∈ Γ} {hsub : ∀ z ∈ T, z ∈ Γ}
    {P1 : SDer true T (x :: a :: Δ)} {P2 : SDer true (y :: T) (a :: Δ)}
    {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R)) :
    SatClS S (leftImpLCut₂ P2 R) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl (SDer.sImpL hm hsub P1 P2) R).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl (SDer.sImpL hm hsub P1 P2) R).mp hnc
  obtain ⟨-, _, hcs2⟩ := (satClS_sImpL_iff (s1 := P1) (s2 := P2)).mp ⟨hclL, hnL⟩
  exact (satClS_merge_iff P2 R).mpr
    ⟨fun b hb => ⟨((noCopy_sImpL_iff (a := b)).mp ((hclos b hb).1)).2.2,
      (hclos b hb).2⟩, hcs2, ⟨hclR, hnR⟩⟩

/-- **The left `→L` row at one rank step.**  Under the tail discipline
`∀ z ∈ S, z ∉ T ++ Γ` the commuting reduct is a rank-`k + 1` reduct carrying the
pair.  The discipline is exactly what `satClS_sImpL_iff` demands at the re-fired
`→L` node. -/
theorem leftImpL_row_at_succ_of_tail {S : List Formula} {k : Nat}
    {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (hL : scrk (SDer.sImpL hm hsub P1 P2) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a P1 ∨ Uses a P2)
    (htail : ∀ z ∈ S, z ∉ T ++ Γ) :
    RowReductSucc S k Γ Δ := by
  have hC1 := satClS_leftImpLCut₁ hS
  have hC2 := satClS_leftImpLCut₂ hS
  have hComm : SatClS S (leftImpLComm hm hsub P1 P2 R) :=
    (satClS_sImpL_iff (s1 := leftImpLCut₁ P1 R)
      (s2 := leftImpLCut₂ P2 R)).mpr ⟨htail, hC1, hC2⟩
  exact ⟨SDer.congr (leftImpLComm hm hsub P1 P2 R)
      (mem_append_of_sub hsub) mem_append_self,
    by simp only [scrk_congr, scrk_leftImpLComm hm hsub P1 P2 R hL hR hrank]; omega,
    (satClS_congr_iff _ (mem_append_of_sub hsub) mem_append_self).mpr hComm⟩

/-- **The left `→L` row at rank `k`.**  The two inner `a`-cuts are replaced by
rank-`k` reducts (`MergeStepUpTo k n` at the two inner nodes); with the tail
discipline this yields a rank-`k` reduct of the row. -/
theorem leftImpL_row_of_inner_of_tail {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (hL : scrk (SDer.sImpL hm hsub P1 P2) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a P1 ∨ Uses a P2)
    (htail : ∀ z ∈ S, z ∉ T ++ Γ)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (leftImpLCut₁ P1 R) ≤ n)
    (hs2 : ssize (leftImpLCut₂ P2 R) ≤ n) :
    RowReduct S k Γ Δ := by
  have h1 : scrk P1 ≤ k := by rw [scrk_sImpL] at hL; omega
  have h2 : scrk P2 ≤ k := by rw [scrk_sImpL] at hL; omega
  obtain ⟨t1, ht1, hS1⟩ := H S (SDer.congr P1 (fun _ => Iff.rfl)
      (fun z => mem_cons_swap x a Δ z)) R (by simpa only [leftImpLCut₁] using hs1)
    (by simpa only [leftImpLCut₁] using satClS_leftImpLCut₁ hS)
    (by rw [scrk_congr]; exact h1) hR hrank
  obtain ⟨t2, ht2, hS2⟩ := H S P2 R (by simpa only [leftImpLCut₂] using hs2)
    (by simpa only [leftImpLCut₂] using satClS_leftImpLCut₂ hS) h2 hR hrank
  have hnode : SatClS S (SDer.sImpL (Γ := T ++ Γ) (Δ := Δ ++ Δ) (Γ₁ := T ++ Γ)
      (List.mem_append_right _ hm) (fun z hz => hz) t1 t2) :=
    (satClS_sImpL_iff (s1 := t1) (s2 := t2)).mpr ⟨htail, hS1, hS2⟩
  exact ⟨SDer.congr _ (mem_append_of_sub hsub) mem_append_self,
    by simp only [scrk_congr, scrk_sImpL]; omega,
    (satClS_congr_iff _ (mem_append_of_sub hsub) mem_append_self).mpr hnode⟩

/-- **The left `→L` row is closed on the disjoint-universe fragment**, at every
rank, with no shape or discipline hypothesis. -/
theorem leftImpL_row_of_avoid_univ {S : List Formula} {k : Nat}
    {Γ Δ T : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpL hm hsub P1 P2) R))
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    RowReduct S k Γ Δ :=
  residualCut_of_avoid_univ rfl (SDer.sImpL hm hsub P1 P2) R hS havoid

/-- **The tail discipline is not implied**: at any component formula occurring in
`Γ`, the row's own commuting reduct loses the component. -/
theorem leftImpL_commutation_obstructed {Γ Δ T : List Formula} {a x y : Formula}
    {S : List Formula} (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (P1 : SDer true T (x :: a :: Δ)) (P2 : SDer true (y :: T) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) {z : Formula} (hzS : z ∈ S) (hzΓ : z ∈ Γ) :
    ¬ NoCopyAll S (leftImpLComm hm hsub P1 P2 R) := by
  have h := deep_left_sImpL_commutation_obstructed (T := T) (a := a) (x := x) (y := y)
    (S := S) hm hsub P1 P2 R hzS hzΓ
  simpa only [leftImpLComm, leftImpLCut₁, leftImpLCut₂] using h

/-! ## 5. The left `T` copying row -/

/-- The left `T` row's inner cut: the premise cut against the right premise. -/
def leftTCut {T Γ Δ : List Formula} {a b : Formula}
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    SDer true (b :: (T ++ Γ)) (Δ ++ Δ) :=
  SDer.merge B R

/-- **The left `T` row's commuting reduct**: the premise cut against `R`, `T`
re-fired at the merged tail `T ++ Γ`. -/
def leftTComm {T Γ Δ : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    SDer true (T ++ Γ) (Δ ++ Δ) :=
  SDer.sT (Γ := T ++ Γ) (Δ := Δ ++ Δ) (Γ₁ := T ++ Γ)
    (List.mem_append_right _ hm) (fun z hz => hz) (leftTCut B R)

/-- The inner cut of the left `T` row has cut rank exactly `k + 1`. -/
theorem scrk_leftTCut {T Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hB : scrk B ≤ k) (hR : scrk R ≤ k) (hrank : rank a = k + 1) :
    scrk (leftTCut B R) = k + 1 := by
  rw [leftTCut, scrk_merge]
  omega

/-- **The re-firing's exact rank**: the left `T` commutant has cut rank exactly
`k + 1`; the re-fired `T` adds nothing. -/
theorem scrk_leftTComm {T Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hL : scrk (SDer.sT hm hsub B) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) :
    scrk (leftTComm hm hsub B R) = k + 1 := by
  have hB : scrk B ≤ k := by rw [scrk_sT] at hL; omega
  rw [leftTComm, scrk_sT, scrk_leftTCut B R hB hR hrank]

/-- The inner cut of the left `T` row carries the pair whenever the parent does. -/
theorem satClS_leftTCut {S : List Formula} {T Γ Δ : List Formula}
    {a b : Formula} {hm : Formula.box b ∈ Γ} {hsub : ∀ z ∈ T, z ∈ Γ}
    {B : SDer true (b :: T) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R)) :
    SatClS S (leftTCut B R) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl (SDer.sT hm hsub B) R).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl (SDer.sT hm hsub B) R).mp hnc
  obtain ⟨-, hcsB⟩ := (satClS_sT_iff (s := B)).mp ⟨hclL, hnL⟩
  exact (satClS_merge_iff B R).mpr
    ⟨fun c hc => ⟨((noCopy_sT_iff (a := c)).mp ((hclos c hc).1)).2, (hclos c hc).2⟩,
      hcsB, ⟨hclR, hnR⟩⟩

/-- **The left `T` row at one rank step**, under the tail discipline
`∀ z ∈ S, z ∉ T ++ Γ`. -/
theorem leftT_row_at_succ_of_tail {S : List Formula} {k : Nat}
    {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (hL : scrk (SDer.sT hm hsub B) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a B)
    (htail : ∀ z ∈ S, z ∉ T ++ Γ) :
    RowReductSucc S k Γ Δ := by
  have hC := satClS_leftTCut hS
  have hComm : SatClS S (leftTComm hm hsub B R) :=
    (satClS_sT_iff (s := leftTCut B R)).mpr ⟨htail, hC⟩
  exact ⟨SDer.congr (leftTComm hm hsub B R) (mem_append_of_sub hsub) mem_append_self,
    by simp only [scrk_congr, scrk_leftTComm hm hsub B R hL hR hrank]; omega,
    (satClS_congr_iff _ (mem_append_of_sub hsub) mem_append_self).mpr hComm⟩

/-- **The left `T` row at rank `k`**: the inner cut replaced by its rank-`k`
reduct, plus the tail discipline. -/
theorem leftT_row_of_inner_of_tail {S : List Formula} {k n : Nat}
    {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (hL : scrk (SDer.sT hm hsub B) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a B)
    (htail : ∀ z ∈ S, z ∉ T ++ Γ)
    (H : MergeStepUpTo k n) (hs : ssize (leftTCut B R) ≤ n) :
    RowReduct S k Γ Δ := by
  have hB : scrk B ≤ k := by rw [scrk_sT] at hL; omega
  obtain ⟨t, ht, hSt⟩ := H S B R (by simpa only [leftTCut] using hs)
    (by simpa only [leftTCut] using satClS_leftTCut hS) hB hR hrank
  have hnode : SatClS S (SDer.sT (Γ := T ++ Γ) (Δ := Δ ++ Δ) (Γ₁ := T ++ Γ)
      (List.mem_append_right _ hm) (fun z hz => hz) t) :=
    (satClS_sT_iff (s := t)).mpr ⟨htail, hSt⟩
  exact ⟨SDer.congr _ (mem_append_of_sub hsub) mem_append_self,
    by simp only [scrk_congr, scrk_sT]; exact ht,
    (satClS_congr_iff _ (mem_append_of_sub hsub) mem_append_self).mpr hnode⟩

/-- **The left `T` row is closed on the disjoint-universe fragment.** -/
theorem leftT_row_of_avoid_univ {S : List Formula} {k : Nat}
    {Γ Δ T : List Formula} {a b : Formula}
    (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sT hm hsub B) R))
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    RowReduct S k Γ Δ :=
  residualCut_of_avoid_univ rfl (SDer.sT hm hsub B) R hS havoid

/-- **The left `T` tail discipline is not implied.** -/
theorem leftT_commutation_obstructed {Γ Δ T : List Formula} {a b : Formula}
    {S : List Formula} (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ T, z ∈ Γ)
    (B : SDer true (b :: T) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    {z : Formula} (hzS : z ∈ S) (hzΓ : z ∈ Γ) :
    ¬ NoCopyAll S (leftTComm hm hsub B R) := by
  have h := deep_left_sT_commutation_obstructed (T := T) (a := a) (b := b) (S := S)
    hm hsub B R hzS hzΓ
  simpa only [leftTComm, leftTCut] using h

/-! ## 6. The left `Cut` copying row -/

/-- The left `Cut` row's first inner cut (`u` swapped, cut against `R`). -/
def leftCutCut₁ {Γ Δ : List Formula} {a b : Formula}
    (u : SDer true Γ (b :: a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    SDer true (Γ ++ Γ) (b :: (Δ ++ Δ)) :=
  SDer.merge (SDer.congr u (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ z)) R

/-- The left `Cut` row's second inner cut. -/
def leftCutCut₂ {Γ Δ : List Formula} {a b : Formula}
    (v : SDer true (b :: Γ) (a :: Δ)) (R : SDer true (a :: Γ) Δ) :
    SDer true (b :: (Γ ++ Γ)) (Δ ++ Δ) :=
  SDer.merge v R

/-- **The left `Cut` row's commuting reduct**: the nested reduct — two `a`-merges
and a re-fired cut on `b`. -/
def leftCutComm {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ) : SDer true (Γ ++ Γ) (Δ ++ Δ) :=
  SDer.sCut hc (leftCutCut₁ u R) (leftCutCut₂ v R)

/-- The two inner cuts are `a`-cuts of cut rank `k + 1`. -/
theorem scrk_leftCutCut₁ {Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (u : SDer true Γ (b :: a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hu : scrk u ≤ k) (hR : scrk R ≤ k) (hrank : rank a = k + 1) :
    scrk (leftCutCut₁ u R) = k + 1 := by
  rw [leftCutCut₁, scrk_merge, scrk_congr]
  omega

theorem scrk_leftCutCut₂ {Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (v : SDer true (b :: Γ) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hv : scrk v ≤ k) (hR : scrk R ≤ k) (hrank : rank a = k + 1) :
    scrk (leftCutCut₂ v R) = k + 1 := by
  rw [leftCutCut₂, scrk_merge]
  omega

/-- **The nested reduct's rank**: `k + 1` from the two `a`-cuts; the re-fired
cut on `b` contributes only `rank b ≤ k`, so the rank step is carried by `a`. -/
theorem nestedL_scrk {Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (hc : (true : Bool) = true) (u : SDer true Γ (b :: a :: Δ))
    (v : SDer true (b :: Γ) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hu : scrk u ≤ k) (hv : scrk v ≤ k) (hR : scrk R ≤ k)
    (hb : rank b ≤ k) (hrank : rank a = k + 1) :
    scrk (leftCutComm hc u v R) = k + 1 := by
  rw [leftCutComm, scrk_sCut, scrk_leftCutCut₁ u R hu hR hrank,
    scrk_leftCutCut₂ v R hv hR hrank]
  omega

/-- With the sibling closure `NoCopyAll (sub b) R`, the first inner cut carries
the grown component `S ++ sub b` whenever the parent carries `S`. -/
theorem satClS_leftCutCut₁ {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hB : NoCopyAll (sub b) R) :
    SatClS (S ++ sub b) (leftCutCut₁ u R) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl (SDer.sCut hc u v) R).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl (SDer.sCut hc u v) R).mp hnc
  obtain ⟨hclUV, hclU, hclV⟩ := (satCl_cut hc u v).mp hclL
  obtain ⟨hnoU, hnoV⟩ := (noCopyAll_cut_iff hc u v).mp hnL
  have hsu : ∀ c, NoCopy c (SDer.sCut hc u v) → NoCopy c u :=
    fun c h => (noCopy_sCut_iff hc u v).mp h |>.1
  refine (satClS_merge_iff (SDer.congr u (fun _ => Iff.rfl)
      (fun z => mem_cons_swap b a Δ z)) R).mpr
    ⟨fun c hc' => ⟨(noCopy_congr_iff u (fun _ => Iff.rfl)
        (fun z => mem_cons_swap b a Δ z)).mpr (hsu c ((hclos c hc').1)),
        (hclos c hc').2⟩,
      ⟨(satCl_congr_iff u (fun _ => Iff.rfl)
          (fun z => mem_cons_swap b a Δ z)).mpr hclU,
        (noCopyAll_append_iff _).mpr
          ⟨(noCopyAll_congr_iff u (fun _ => Iff.rfl)
              (fun z => mem_cons_swap b a Δ z)).mpr hnoU,
            fun c hc' => (noCopy_congr_iff u (fun _ => Iff.rfl)
              (fun z => mem_cons_swap b a Δ z)).mpr ((hclUV c hc').1)⟩⟩,
      ⟨hclR, (noCopyAll_append_iff R).mpr ⟨hnR, hB⟩⟩⟩

/-- With the sibling closure, the second inner cut carries `S ++ sub b`. -/
theorem satClS_leftCutCut₂ {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hB : NoCopyAll (sub b) R) :
    SatClS (S ++ sub b) (leftCutCut₂ v R) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl (SDer.sCut hc u v) R).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl (SDer.sCut hc u v) R).mp hnc
  obtain ⟨hclUV, hclU, hclV⟩ := (satCl_cut hc u v).mp hclL
  obtain ⟨hnoU, hnoV⟩ := (noCopyAll_cut_iff hc u v).mp hnL
  have hsv : ∀ c, NoCopy c (SDer.sCut hc u v) → NoCopy c v :=
    fun c h => (noCopy_sCut_iff hc u v).mp h |>.2
  refine (satClS_merge_iff v R).mpr
    ⟨fun c hc' => ⟨hsv c ((hclos c hc').1), (hclos c hc').2⟩,
      ⟨hclV, (noCopyAll_append_iff v).mpr ⟨hnoV, fun c hc' => (hclUV c hc').2⟩⟩,
      ⟨hclR, (noCopyAll_append_iff R).mpr ⟨hnR, hB⟩⟩⟩

/-- **The left `Cut` row at one rank step**, under the sibling closure
`NoCopyAll (sub b) R`.  There is no tail discipline: the re-fired node is a cut
and has no explicit tail. -/
theorem leftCut_row_at_succ_of_subB {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (hB : NoCopyAll (sub b) R) :
    RowReductSucc S k Γ Δ := by
  have hu' : scrk u ≤ k := by rw [scrk_sCut] at hL; omega
  have hv' : scrk v ≤ k := by rw [scrk_sCut] at hL; omega
  have hb : rank b ≤ k := by rw [scrk_sCut] at hL; omega
  have hC1 := satClS_leftCutCut₁ hS hB
  have hC2 := satClS_leftCutCut₂ hS hB
  have hsplit1 := (noCopyAll_append_iff (leftCutCut₁ u R)).mp hC1.2
  have hsplit2 := (noCopyAll_append_iff (leftCutCut₂ v R)).mp hC2.2
  have hnode : SatClS S (leftCutComm hc u v R) :=
    (satClS_cut_iff hc (leftCutCut₁ u R) (leftCutCut₂ v R)).mpr
      ⟨fun c hc' => ⟨hsplit1.2 c hc', hsplit2.2 c hc'⟩,
        ⟨hC1.1, hsplit1.1⟩, ⟨hC2.1, hsplit2.1⟩⟩
  exact ⟨SDer.congr (leftCutComm hc u v R) mem_append_self mem_append_self,
    by simp only [scrk_congr, nestedL_scrk hc u v R hu' hv' hR hb hrank]; omega,
    (satClS_congr_iff _ mem_append_self mem_append_self).mpr hnode⟩

/-- **The left `Cut` row at rank `k`**: the two inner cuts replaced by their
rank-`k` reducts at the grown component `S ++ sub b`, plus the sibling closure.
The new cut on `b` is saturated from the grown component and `rank b ≤ k`. -/
theorem leftCut_row_of_inner_of_subB {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (hB : NoCopyAll (sub b) R)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (leftCutCut₁ u R) ≤ n)
    (hs2 : ssize (leftCutCut₂ v R) ≤ n) :
    RowReduct S k Γ Δ := by
  have hu' : scrk u ≤ k := by rw [scrk_sCut] at hL; omega
  have hv' : scrk v ≤ k := by rw [scrk_sCut] at hL; omega
  have hb : rank b ≤ k := by rw [scrk_sCut] at hL; omega
  obtain ⟨t1, ht1, hS1⟩ := H (S ++ sub b) (SDer.congr u (fun _ => Iff.rfl)
      (fun z => mem_cons_swap b a Δ z)) R (by simpa only [leftCutCut₁] using hs1)
    (by simpa only [leftCutCut₁] using satClS_leftCutCut₁ hS hB)
    (by rw [scrk_congr]; exact hu') hR hrank
  obtain ⟨t2, ht2, hS2⟩ := H (S ++ sub b) v R (by simpa only [leftCutCut₂] using hs2)
    (by simpa only [leftCutCut₂] using satClS_leftCutCut₂ hS hB) hv' hR hrank
  have hsplit1 := (noCopyAll_append_iff t1).mp hS1.2
  have hsplit2 := (noCopyAll_append_iff t2).mp hS2.2
  have hnode : SatClS S (SDer.sCut hc t1 t2) :=
    (satClS_cut_iff hc t1 t2).mpr
      ⟨fun c hc' => ⟨hsplit1.2 c hc', hsplit2.2 c hc'⟩,
        ⟨hS1.1, hsplit1.1⟩, ⟨hS2.1, hsplit2.1⟩⟩
  exact ⟨SDer.congr (SDer.sCut hc t1 t2) mem_append_self mem_append_self,
    by simp only [scrk_congr, scrk_sCut]; omega,
    (satClS_congr_iff _ mem_append_self mem_append_self).mpr hnode⟩

/-- **The left `Cut` row is closed on the disjoint-universe fragment.** -/
theorem leftCut_row_of_avoid_univ {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    RowReduct S k Γ Δ :=
  residualCut_of_avoid_univ rfl (SDer.sCut hc u v) R hS havoid

/-- **The sibling closure is not implied** — an inhabited left `Cut` row instance
(`GbMDLNestedCut`'s `nestedU`/`nestedV`/`nestedR`).  The row is a live-use
copying row (`Uses a v`, rooted at `→R` at the cut formula), all ranks are within
budget at `k = 0`, and both the sibling closure fails and the canonical nested
reduct is not saturated.  So the deficit of the canonical route at this row is a
*component*, not a rank; whether some other reduct exists is not decided here. -/
theorem leftCut_sibling_needed :
    ∃ (a b : Formula) (Γ Δ : List Formula)
      (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
      (R : SDer true (a :: Γ) Δ),
      rank a = 0 + 1 ∧ rank b ≤ 0 ∧ scrk u ≤ 0 ∧ scrk v ≤ 0 ∧ scrk R ≤ 0 ∧
      SatCl (SDer.sCut rfl u v) ∧ SatCl R ∧ (Uses a u ∨ Uses a v) ∧
      ¬ NoCopyAll (sub b) R ∧ ¬ SatCl (leftCutComm rfl u v R) := by
  refine ⟨Formula.imp (Formula.atom 1) (Formula.atom 2), Formula.atom 0,
    [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)], [Formula.atom 0],
    nestedU, nestedV, nestedR, nested_a_rank, nested_b_rank, nestedU_scrk,
    nestedV_scrk, nestedR_scrk, ?_, nestedR_satCl, Or.inr ?_,
    nestedR_not_noCopyAll_zero, ?_⟩
  · exact ((satCl_cut rfl (SDer.sCut rfl nestedU nestedV) nestedR).mp
      nested_parent_satCl).2.1
  · -- `nestedV` roots at `→R` at the cut formula `atom 1 → atom 2`
    simp only [nestedV, Uses]
    exact Or.inl trivial
  · have h := nested_canonical_reduct_not_satCl
    simpa only [leftCutComm, leftCutCut₁, leftCutCut₂, nestedLReduct] using h

/-! ## 7. The right `→R` copying row -/

/-- The right `→R` row's inner cut: `L` merged into the swapped `→R` premise. -/
def rightImpRCut {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (L : SDer true Γ (a :: Δ)) (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) :
    SDer true (Γ ++ (x :: Γ)) (Δ ++ (y :: Δ₁)) :=
  SDer.merge L (SDer.congr Q (fun z => mem_cons_swap x a Γ z) (fun _ => Iff.rfl))

/-- **The right `→R` row's commuting reduct**: the merge into `Q`, re-congruenced
to the re-fired `→R` sequent, and `→R` re-fired at the merged tail `Δ ++ Δ₁`. -/
def rightImpRComm {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ)) :
    SDer true (Γ ++ Γ) (Δ ++ Δ₁) :=
  SDer.sImpR (Γ := Γ ++ Γ) (Δ := Δ ++ Δ₁) (Δ₁ := Δ ++ Δ₁)
    (List.mem_append_left _ hm) (fun z hz => hz)
    (SDer.congr (rightImpRCut L Q)
      (fun w => mem_append_cons (A := Γ) (B := Γ) (c := x))
      (fun w => mem_append_cons (A := Δ) (B := Δ₁) (c := y)))

/-- The inner cut of the right `→R` row has cut rank exactly `k + 1`. -/
theorem scrk_rightImpRCut {Γ Δ Δ₁ : List Formula} {a x y : Formula} {k : Nat}
    (L : SDer true Γ (a :: Δ)) (Q : SDer true (x :: a :: Γ) (y :: Δ₁))
    (hL : scrk L ≤ k) (hQ : scrk Q ≤ k) (hrank : rank a = k + 1) :
    scrk (rightImpRCut L Q) = k + 1 := by
  rw [rightImpRCut, scrk_merge, scrk_congr]
  omega

/-- **The re-firing's exact rank**: the right `→R` commutant has cut rank exactly
`k + 1`, from its single `a`-cut. -/
theorem scrk_rightImpRComm {Γ Δ Δ₁ : List Formula} {a x y : Formula} {k : Nat}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hrank : rank a = k + 1) :
    scrk (rightImpRComm hm hsub Q L) = k + 1 := by
  have hQ : scrk Q ≤ k := by rw [scrk_sImpR] at hR; omega
  rw [rightImpRComm, scrk_sImpR, scrk_congr, scrk_rightImpRCut L Q hL hQ hrank]

/-- The inner cut of the right `→R` row carries the pair whenever the parent
does. -/
theorem satClS_rightImpRCut {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y : Formula} {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {Q : SDer true (x :: a :: Γ) (y :: Δ₁)} {L : SDer true Γ (a :: Δ)}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q))) :
    SatClS S (rightImpRCut L Q) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl L (SDer.sImpR hm hsub Q)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sImpR hm hsub Q)).mp hnc
  obtain ⟨-, hcsQ⟩ := (satClS_sImpR_iff (s := Q)).mp ⟨hclR, hnR⟩
  refine (satClS_merge_iff L _).mpr
    ⟨fun c hc => ⟨(hclos c hc).1, (noCopy_congr_iff Q
        (fun z => mem_cons_swap x a Γ z) (fun _ => Iff.rfl)).mpr
        (((noCopy_sImpR_iff (a := c)).mp ((hclos c hc).2)).2)⟩,
      ⟨hclL, hnL⟩,
      (satClS_congr_iff Q (fun z => mem_cons_swap x a Γ z) (fun _ => Iff.rfl)).mpr hcsQ⟩

/-- **The right `→R` row at one rank step**, under the tail discipline
`∀ z ∈ S, z ∉ Δ ++ Δ₁`. -/
theorem rightImpR_row_at_succ_of_tail {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a Q)
    (htail : ∀ z ∈ S, z ∉ Δ ++ Δ₁) :
    RowReductSucc S k Γ Δ := by
  have hC := satClS_rightImpRCut hS
  have hnode : SatClS S (SDer.congr (rightImpRCut L Q)
      (fun w => mem_append_cons (A := Γ) (B := Γ) (c := x))
      (fun w => mem_append_cons (A := Δ) (B := Δ₁) (c := y))) :=
    (satClS_congr_iff _ _ _).mpr hC
  have hComm : SatClS S (rightImpRComm hm hsub Q L) :=
    (satClS_sImpR_iff (s := _)).mpr ⟨htail, hnode⟩
  exact ⟨SDer.congr (rightImpRComm hm hsub Q L) mem_append_self
      (mem_append_of_sub_right hsub),
    by simp only [scrk_congr, scrk_rightImpRComm hm hsub Q L hL hR hrank]; omega,
    (satClS_congr_iff _ mem_append_self (mem_append_of_sub_right hsub)).mpr hComm⟩

/-- **The right `→R` row at rank `k`**: the inner cut replaced by its rank-`k`
reduct, plus the tail discipline. -/
theorem rightImpR_row_of_inner_of_tail {S : List Formula} {k n : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a Q)
    (htail : ∀ z ∈ S, z ∉ Δ ++ Δ₁)
    (H : MergeStepUpTo k n) (hs : ssize (rightImpRCut L Q) ≤ n) :
    RowReduct S k Γ Δ := by
  have hQ : scrk Q ≤ k := by rw [scrk_sImpR] at hR; omega
  obtain ⟨t, ht, hSt⟩ := H S L (SDer.congr Q (fun z => mem_cons_swap x a Γ z)
      (fun _ => Iff.rfl)) (by simpa only [rightImpRCut] using hs)
    (by simpa only [rightImpRCut] using satClS_rightImpRCut hS) hL
    (by rw [scrk_congr]; exact hQ) hrank
  have hnode : SatClS S (SDer.congr t
      (fun w => mem_append_cons (A := Γ) (B := Γ) (c := x))
      (fun w => mem_append_cons (A := Δ) (B := Δ₁) (c := y))) :=
    (satClS_congr_iff _ _ _).mpr hSt
  have hfired : SatClS S (SDer.sImpR (Γ := Γ ++ Γ) (Δ := Δ ++ Δ₁) (Δ₁ := Δ ++ Δ₁)
      (List.mem_append_left _ hm) (fun z hz => hz) _) :=
    (satClS_sImpR_iff (s := _)).mpr ⟨htail, hnode⟩
  exact ⟨SDer.congr _ mem_append_self (mem_append_of_sub_right hsub),
    by simp only [scrk_congr, scrk_sImpR]; exact ht,
    (satClS_congr_iff _ mem_append_self (mem_append_of_sub_right hsub)).mpr hfired⟩

/-- **The right `→R` row is closed on the disjoint-universe fragment.** -/
theorem rightImpR_row_of_avoid_univ {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sImpR hm hsub Q)))
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    RowReduct S k Γ Δ :=
  residualCut_of_avoid_univ rfl L (SDer.sImpR hm hsub Q) hS havoid

/-- **The right `→R` tail discipline is not implied.** -/
theorem rightImpR_commutation_obstructed {Γ Δ Δ₁ : List Formula} {a x y : Formula}
    {S : List Formula} (hm : Formula.imp x y ∈ Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Δ)
    (Q : SDer true (x :: a :: Γ) (y :: Δ₁)) (L : SDer true Γ (a :: Δ))
    {z : Formula} (hzS : z ∈ S) (hzΔ : z ∈ Δ) :
    ¬ NoCopyAll S (rightImpRComm hm hsub Q L) := by
  have h := deep_right_sImpR_commutation_obstructed (Δ₁ := Δ₁) (a := a) (x := x)
    (y := y) (S := S) hm hsub Q L hzS hzΔ
  simpa only [rightImpRComm, rightImpRCut] using h

/-! ## 8. The right `Cut` copying row -/

/-- The right `Cut` row's first inner cut: `L` merged into `u`, congruenced to
put the inner cut formula `b` at the head of the right context. -/
def rightCutCut₁ {Γ Δ : List Formula} {a b : Formula}
    (L : SDer true Γ (a :: Δ)) (u : SDer true (a :: Γ) (b :: Δ)) :
    SDer true (Γ ++ Γ) (b :: (Δ ++ Δ)) :=
  SDer.congr (SDer.merge L u) (fun _ => Iff.rfl)
    (fun z => mem_append_cons (A := Δ) (B := Δ) (c := b))

/-- The right `Cut` row's second inner cut. -/
def rightCutCut₂ {Γ Δ : List Formula} {a b : Formula}
    (L : SDer true Γ (a :: Δ)) (v : SDer true (b :: a :: Γ) Δ) :
    SDer true (b :: (Γ ++ Γ)) (Δ ++ Δ) :=
  SDer.congr (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ z)
      (fun _ => Iff.rfl)))
    (fun z => mem_append_cons (A := Γ) (B := Γ) (c := b)) (fun _ => Iff.rfl)

/-- **The right `Cut` row's commuting reduct**: two `a`-merges and a re-fired cut
on `b`. -/
def rightCutComm {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ)) : SDer true (Γ ++ Γ) (Δ ++ Δ) :=
  SDer.sCut hc (rightCutCut₁ L u) (rightCutCut₂ L v)

theorem scrk_rightCutCut₁ {Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (L : SDer true Γ (a :: Δ)) (u : SDer true (a :: Γ) (b :: Δ))
    (hL : scrk L ≤ k) (hu : scrk u ≤ k) (hrank : rank a = k + 1) :
    scrk (rightCutCut₁ L u) = k + 1 := by
  rw [rightCutCut₁, scrk_congr, scrk_merge]
  omega

theorem scrk_rightCutCut₂ {Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (L : SDer true Γ (a :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (hL : scrk L ≤ k) (hv : scrk v ≤ k) (hrank : rank a = k + 1) :
    scrk (rightCutCut₂ L v) = k + 1 := by
  rw [rightCutCut₂, scrk_congr, scrk_merge, scrk_congr]
  omega

/-- **The nested reduct's rank** on the right: `k + 1` from the two `a`-cuts. -/
theorem nestedR_scrk {Γ Δ : List Formula} {a b : Formula} {k : Nat}
    (hc : (true : Bool) = true) (u : SDer true (a :: Γ) (b :: Δ))
    (v : SDer true (b :: a :: Γ) Δ) (L : SDer true Γ (a :: Δ))
    (hu : scrk u ≤ k) (hv : scrk v ≤ k) (hL : scrk L ≤ k)
    (hb : rank b ≤ k) (hrank : rank a = k + 1) :
    scrk (rightCutComm hc u v L) = k + 1 := by
  rw [rightCutComm, scrk_sCut, scrk_rightCutCut₁ L u hL hu hrank,
    scrk_rightCutCut₂ L v hL hv hrank]
  omega

/-- With the sibling closure `NoCopyAll (sub b) L`, the first inner cut carries
`S ++ sub b`. -/
theorem satClS_rightCutCut₁ {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} {L : SDer true Γ (a :: Δ)}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hB : NoCopyAll (sub b) L) :
    SatClS (S ++ sub b) (rightCutCut₁ L u) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl L (SDer.sCut hc u v)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sCut hc u v)).mp hnc
  obtain ⟨hclUV, hclU, hclV⟩ := (satCl_cut hc u v).mp hclR
  obtain ⟨hnoU, hnoV⟩ := (noCopyAll_cut_iff hc u v).mp hnR
  have hsu : ∀ c, NoCopy c (SDer.sCut hc u v) → NoCopy c u :=
    fun c h => (noCopy_sCut_iff hc u v).mp h |>.1
  refine (satClS_congr_iff (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ) (B := Δ) (c := b))).mpr ?_
  exact (satClS_merge_iff L u).mpr
    ⟨fun c hc' => ⟨(hclos c hc').1, hsu c ((hclos c hc').2)⟩,
      ⟨hclL, (noCopyAll_append_iff L).mpr ⟨hnL, hB⟩⟩,
      ⟨hclU, (noCopyAll_append_iff u).mpr ⟨hnoU, fun c hc' => (hclUV c hc').1⟩⟩⟩

/-- With the sibling closure, the second inner cut carries `S ++ sub b`. -/
theorem satClS_rightCutCut₂ {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} {L : SDer true Γ (a :: Δ)}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hB : NoCopyAll (sub b) L) :
    SatClS (S ++ sub b) (rightCutCut₂ L v) := by
  obtain ⟨hcl, hnc⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl L (SDer.sCut hc u v)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sCut hc u v)).mp hnc
  obtain ⟨hclUV, hclU, hclV⟩ := (satCl_cut hc u v).mp hclR
  obtain ⟨hnoU, hnoV⟩ := (noCopyAll_cut_iff hc u v).mp hnR
  have hsv : ∀ c, NoCopy c (SDer.sCut hc u v) → NoCopy c v :=
    fun c h => (noCopy_sCut_iff hc u v).mp h |>.2
  refine (satClS_congr_iff
      (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ z) (fun _ => Iff.rfl)))
      (fun z => mem_append_cons (A := Γ) (B := Γ) (c := b))
      (fun _ => Iff.rfl)).mpr ?_
  refine (satClS_merge_iff L _).mpr
    ⟨fun c hc' => ⟨(hclos c hc').1,
        (noCopy_congr_iff v (fun z => mem_cons_swap b a Γ z) (fun _ => Iff.rfl)).mpr
          (hsv c ((hclos c hc').2))⟩,
      ⟨hclL, (noCopyAll_append_iff L).mpr ⟨hnL, hB⟩⟩,
      ⟨(satCl_congr_iff v (fun z => mem_cons_swap b a Γ z) (fun _ => Iff.rfl)).mpr hclV,
       (noCopyAll_append_iff _).mpr
        ⟨(noCopyAll_congr_iff v (fun z => mem_cons_swap b a Γ z) (fun _ => Iff.rfl)).mpr hnoV,
          fun c hc' => (noCopy_congr_iff v (fun z => mem_cons_swap b a Γ z)
            (fun _ => Iff.rfl)).mpr ((hclUV c hc').2)⟩⟩⟩

/-- **The right `Cut` row at one rank step**, under the sibling closure
`NoCopyAll (sub b) L`. -/
theorem rightCut_row_at_succ_of_subB {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (hB : NoCopyAll (sub b) L) :
    RowReductSucc S k Γ Δ := by
  have hu : scrk u ≤ k := by rw [scrk_sCut] at hR; omega
  have hv : scrk v ≤ k := by rw [scrk_sCut] at hR; omega
  have hb : rank b ≤ k := by rw [scrk_sCut] at hR; omega
  have hC1 := satClS_rightCutCut₁ hS hB
  have hC2 := satClS_rightCutCut₂ hS hB
  have hsplit1 := (noCopyAll_append_iff (rightCutCut₁ L u)).mp hC1.2
  have hsplit2 := (noCopyAll_append_iff (rightCutCut₂ L v)).mp hC2.2
  have hnode : SatClS S (rightCutComm hc u v L) :=
    (satClS_cut_iff hc (rightCutCut₁ L u) (rightCutCut₂ L v)).mpr
      ⟨fun c hc' => ⟨hsplit1.2 c hc', hsplit2.2 c hc'⟩,
        ⟨hC1.1, hsplit1.1⟩, ⟨hC2.1, hsplit2.1⟩⟩
  exact ⟨SDer.congr (rightCutComm hc u v L) mem_append_self mem_append_self,
    by simp only [scrk_congr, nestedR_scrk hc u v L hu hv hL hb hrank]; omega,
    (satClS_congr_iff _ mem_append_self mem_append_self).mpr hnode⟩

/-- **The right `Cut` row at rank `k`**: the two inner cuts replaced by their
rank-`k` reducts at the grown component, plus the sibling closure. -/
theorem rightCut_row_of_inner_of_subB {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (hB : NoCopyAll (sub b) L)
    (H : MergeStepUpTo k n)
    (hs1 : ssize (rightCutCut₁ L u) ≤ n)
    (hs2 : ssize (rightCutCut₂ L v) ≤ n) :
    RowReduct S k Γ Δ := by
  have hu : scrk u ≤ k := by rw [scrk_sCut] at hR; omega
  have hv : scrk v ≤ k := by rw [scrk_sCut] at hR; omega
  have hb : rank b ≤ k := by rw [scrk_sCut] at hR; omega
  have hcon1 : SatClS (S ++ sub b) (SDer.merge L u) :=
    (satClS_congr_iff (SDer.merge L u) (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ) (B := Δ) (c := b))).mp
      (satClS_rightCutCut₁ hS hB)
  have hcon2 : SatClS (S ++ sub b) (SDer.merge L (SDer.congr v
      (fun z => mem_cons_swap b a Γ z) (fun _ => Iff.rfl))) :=
    (satClS_congr_iff _ (fun z => mem_append_cons (A := Γ) (B := Γ) (c := b))
      (fun _ => Iff.rfl)).mp (satClS_rightCutCut₂ hS hB)
  obtain ⟨t1, ht1, hS1⟩ := H (S ++ sub b) L u
    (by simpa only [rightCutCut₁, ssize_congr] using hs1) hcon1 hL hu hrank
  obtain ⟨t2, ht2, hS2⟩ := H (S ++ sub b) L (SDer.congr v (fun z => mem_cons_swap b a Γ z)
      (fun _ => Iff.rfl)) (by simpa only [rightCutCut₂, ssize_congr] using hs2) hcon2
    hL (by rw [scrk_congr]; exact hv) hrank
  have hS1' : SatClS (S ++ sub b) (SDer.congr t1 (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ) (B := Δ) (c := b))) :=
    (satClS_congr_iff t1 (fun _ => Iff.rfl)
      (fun z => mem_append_cons (A := Δ) (B := Δ) (c := b))).mpr hS1
  have hS2' : SatClS (S ++ sub b) (SDer.congr t2
      (fun z => mem_append_cons (A := Γ) (B := Γ) (c := b)) (fun _ => Iff.rfl)) :=
    (satClS_congr_iff t2 (fun z => mem_append_cons (A := Γ) (B := Γ) (c := b))
      (fun _ => Iff.rfl)).mpr hS2
  have hsplit1 := (noCopyAll_append_iff _).mp hS1'.2
  have hsplit2 := (noCopyAll_append_iff _).mp hS2'.2
  have hnode : SatClS S (SDer.sCut hc _ _) :=
    (satClS_cut_iff hc _ _).mpr
      ⟨fun c hc' => ⟨hsplit1.2 c hc', hsplit2.2 c hc'⟩,
        ⟨hS1'.1, hsplit1.1⟩, ⟨hS2'.1, hsplit2.1⟩⟩
  exact ⟨SDer.congr _ mem_append_self mem_append_self,
    by simp only [scrk_congr, scrk_sCut]; omega,
    (satClS_congr_iff _ mem_append_self mem_append_self).mpr hnode⟩

/-- **The right `Cut` row is closed on the disjoint-universe fragment.** -/
theorem rightCut_row_of_avoid_univ {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (havoid : ∀ c ∈ S, c ∉ univ Γ Δ) :
    RowReduct S k Γ Δ :=
  residualCut_of_avoid_univ rfl L (SDer.sCut hc u v) hS havoid

/-- **The right `Cut` row's exact conditional**: saturation of the canonical
nested reduct *forces* the sibling closure `NoCopyAll (sub b) L`.  Hence no rank
step, no choice of re-firing, and no tail discipline makes the canonical nested
reduct saturated without it: the deficit of the canonical route at this row is a
component. -/
theorem rightCut_sibling_necessary {Γ Δ : List Formula} {a b : Formula}
    (hc : (true : Bool) = true) (u : SDer true (a :: Γ) (b :: Δ))
    (v : SDer true (b :: a :: Γ) Δ) (L : SDer true Γ (a :: Δ))
    (h : SatCl (rightCutComm hc u v L)) :
    NoCopyAll (sub b) L := by
  have hc' : hc = rfl := Subsingleton.elim hc rfl
  subst hc'
  have h' : SatCl (SDer.sCut rfl
      (SDer.congr (SDer.merge L u) (fun _ => Iff.rfl)
        (fun z => mem_append_cons (A := Δ) (B := Δ) (c := b) (x := z)))
      (SDer.congr
        (SDer.merge L (SDer.congr v (fun z => mem_cons_swap b a Γ z) (fun _ => Iff.rfl)))
        (fun z => mem_append_cons (A := Γ) (B := Γ) (c := b) (x := z)) (fun _ => Iff.rfl))) := by
    simpa only [rightCutComm, rightCutCut₁, rightCutCut₂, nestedRReduct] using h
  exact nestedRReduct_satCl_imp_sibling u v L h'

/-! ## 9. The rows are exactly the deep-use surface of the matrices

At each of the five rows the copying rule's own root is not a use of the cut
formula, while the copied position is used in a premise: the row is a
`GbMDLDeepUse.DeepUse` instance.  This is the precise sense in which the rows are
the strictly-deep surface that the root-use machinery (`UsesRoot`,
`PrincipalPairImpBox`, `GbMDLDeepBranch.impRFold_of_usesRoot`) does not reach. -/

/-- The left `→L` row is a deep-use row. -/
theorem leftImpL_deepUse {a x y : Formula} {Γ Δ T : List Formula}
    {hm : Formula.imp x y ∈ Γ} (haΓ : a ∉ Γ)
    {hsub : ∀ z ∈ T, z ∈ Γ} {P1 : SDer true T (x :: a :: Δ)}
    {P2 : SDer true (y :: T) (a :: Δ)} (huse : Uses a P1 ∨ Uses a P2) :
    DeepUse a (SDer.sImpL hm hsub P1 P2) := by
  refine ⟨?_, not_usesRoot_sImpL hm haΓ⟩
  simp only [Uses]
  rcases huse with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- The left `T` row is a deep-use row. -/
theorem leftT_deepUse {a b : Formula} {Γ Δ T : List Formula}
    {hm : Formula.box b ∈ Γ} (haΓ : a ∉ Γ)
    {hsub : ∀ z ∈ T, z ∈ Γ} {B : SDer true (b :: T) (a :: Δ)}
    (huse : Uses a B) :
    DeepUse a (SDer.sT hm hsub B) := by
  refine ⟨?_, not_usesRoot_sT hm haΓ⟩
  simp only [Uses]
  exact Or.inr huse

/-- The left `Cut` row is a deep-use row. -/
theorem leftCut_deepUse {a b : Formula} {Γ Δ : List Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} (huse : Uses a u ∨ Uses a v) :
    DeepUse a (SDer.sCut hc u v) := by
  refine ⟨?_, not_usesRoot_sCut hc⟩
  simp only [Uses]
  exact huse

/-- The right `→R` row is a deep-use row. -/
theorem rightImpR_deepUse {a x y : Formula} {Γ Δ Δ₁ : List Formula}
    {hm : Formula.imp x y ∈ Δ} (haΔ : a ∉ Δ)
    {hsub : ∀ z ∈ Δ₁, z ∈ Δ} {Q : SDer true (x :: a :: Γ) (y :: Δ₁)}
    (huse : Uses a Q) :
    DeepUse a (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ₁) hm hsub Q) := by
  refine ⟨?_, not_usesRoot_right_sImpR hm haΔ⟩
  simp only [Uses]
  exact Or.inr huse

/-- The right `Cut` row is a deep-use row. -/
theorem rightCut_deepUse {a b : Formula} {Γ Δ : List Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} (huse : Uses a u ∨ Uses a v) :
    DeepUse a (SDer.sCut hc u v) := by
  refine ⟨?_, not_usesRoot_right_sCut hc⟩
  simp only [Uses]
  exact huse

/-! ## 10. The exact census: the matrix complement at each copying rule -/

/-- **The left copy-row census**: a left premise that fails the case matrix is
one of the three left live-use copying rows.  No other rule shape can fail it. -/
theorem leftCopyRow_census {a : Formula} :
    ∀ {Γ Δ : List Formula} (L : SDer true Γ (a :: Δ)), ¬ RectLeft a L →
      (∃ (T : List Formula) (x y : Formula) (hm : Formula.imp x y ∈ Γ)
        (hsub : ∀ z ∈ T, z ∈ Γ) (P1 : SDer true T (x :: a :: Δ))
        (P2 : SDer true (y :: T) (a :: Δ)),
        L = SDer.sImpL hm hsub P1 P2 ∧ (Uses a P1 ∨ Uses a P2))
      ∨ (∃ (T : List Formula) (b : Formula) (hm : Formula.box b ∈ Γ)
        (hsub : ∀ z ∈ T, z ∈ Γ) (B : SDer true (b :: T) (a :: Δ)),
        L = SDer.sT hm hsub B ∧ Uses a B)
      ∨ (∃ (b : Formula) (hc : (true : Bool) = true)
        (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ)),
        L = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v)) := by
  intro Γ Δ L h
  cases L with
  | ax hp hq => simp only [RectLeft] at h; exact absurd trivial h
  | botL hb => simp only [RectLeft] at h; exact absurd trivial h
  | sImpL hm hsub P1 P2 =>
      exact Or.inl ⟨_, _, _, hm, hsub, P1, P2, rfl,
        (not_rectLeft_sImpL_iff (hm := hm) (hsub := hsub) (P1 := P1)
          (P2 := P2)).mp h⟩
  | sImpR hm hsub P => simp only [RectLeft] at h; exact absurd trivial h
  | sFour hm hsub A => simp only [RectLeft] at h; exact absurd trivial h
  | sT hm hsub B =>
      exact Or.inr (Or.inl ⟨_, _, hm, hsub, B, rfl,
        (not_rectLeft_sT_iff (hm := hm) (hsub := hsub) (B := B)).mp h⟩)
  | sMon h1 h2 hsub P1 P2 P3 => simp only [RectLeft] at h; exact absurd trivial h
  | sD1 h1 hsub P => simp only [RectLeft] at h; exact absurd trivial h
  | sD2 h1 h2 hsub P1 P2 P3 => simp only [RectLeft] at h; exact absurd trivial h
  | sCut hc u v =>
      exact Or.inr (Or.inr ⟨_, hc, u, v, rfl,
        (not_rectLeft_sCut_iff hc (u := u) (v := v)).mp h⟩)

/-- **The right copy-row census**: a right premise that fails the case matrix is
one of the two right live-use copying rows. -/
theorem rightCopyRow_census {a : Formula} :
    ∀ {Γ Δ : List Formula} (R : SDer true (a :: Γ) Δ), ¬ RectRight a R →
      (∃ (Δ₁ : List Formula) (x y : Formula) (hm : Formula.imp x y ∈ Δ)
        (hsub : ∀ z ∈ Δ₁, z ∈ Δ) (Q : SDer true (x :: a :: Γ) (y :: Δ₁)),
        R = SDer.sImpR hm hsub Q ∧ Uses a Q)
      ∨ (∃ (b : Formula) (hc : (true : Bool) = true)
        (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ),
        R = SDer.sCut hc u v ∧ (Uses a u ∨ Uses a v)) := by
  intro Γ Δ R h
  cases R with
  | ax hp hq => simp only [RectRight] at h; exact absurd trivial h
  | botL hb => simp only [RectRight] at h; exact absurd trivial h
  | sImpL hm hsub Q1 Q2 => simp only [RectRight] at h; exact absurd trivial h
  | sImpR hm hsub Q =>
      exact Or.inl ⟨_, _, _, hm, hsub, Q, rfl,
        (not_rectRight_sImpR_iff (hm := hm) (hsub := hsub) (Q := Q)).mp h⟩
  | sFour hm hsub A => simp only [RectRight] at h; exact absurd trivial h
  | sT hm hsub B => simp only [RectRight] at h; exact absurd trivial h
  | sMon h1 h2 hsub P1 P2 P3 => simp only [RectRight] at h; exact absurd trivial h
  | sD1 h1 hsub P => simp only [RectRight] at h; exact absurd trivial h
  | sD2 h1 h2 hsub P1 P2 P3 => simp only [RectRight] at h; exact absurd trivial h
  | sCut hc u v =>
      exact Or.inr ⟨_, hc, u, v, rfl,
        (not_rectRight_sCut_iff hc (u := u) (v := v)).mp h⟩
