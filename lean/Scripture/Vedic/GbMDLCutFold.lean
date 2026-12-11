import Scripture.Vedic.GbMDLResidualRoot

/-!
# Layer 3 — GbMDL: the cut-root fold and the `→L`-at-the-cut-formula direct reduct

`GbMDLResidualRoot` reduced the root-use `→R` row of the syntactic cut-elimination
residual (`RootImpRRow`) to three shape obligations: the `→R`-root fold
(`ImpRFold`), the `Cut`-root fold (`CutFold`), and a direct reduct at the
`→L`-at-the-cut-formula root (`rootImpRRow_of_folds`'s `HimpL`).  This module
attacks the second and third of them, and states exactly what is left.

## What is proved

### §1. Rank arithmetic at the root

* `rank_left_le_of_rank_imp_succ`, `rank_right_le_of_rank_imp_succ` — at
  `a = x → y` with `rank a = k + 1` both arguments have rank `≤ k`
  (`rank (x → y) = 1 + max (rank x) (rank y)`).

### §2. The `→L`-at-the-cut-formula root closes at rank `k` — a theorem

* `rowReduct_R_sImpL_root` — **the third root obligation of
  `rootImpRRow_of_folds` is discharged**, with *more* hypotheses available than
  its `HimpL` slot carries (`hL`, `hrank`).  The reduct is Gentzen's principal
  reduction, and it stays inside the row's rank discipline because `scrk` counts
  cut *formulas* (`scrk (sCut …) = max (scrk u) (scrk v) (rank c)`), not
  `rank c + 1`:

  1. `R1 : Γ₁ ⊢ x :: Δ` and `R2 : y :: Γ₁ ⊢ Δ` with `Γ₁ ⊆ a :: Γ` and
     `a ∉ Γ₁` (`NoCopy a R`, the `→L` tail) give `Γ₁ ⊆ Γ`; `Q`'s tail `Δ₁`
     satisfies `a ∉ Δ₁` (`NoCopy a L`), so `Δ₁ ⊆ Δ`;
  2. `Q' : x :: Γ ⊢ y :: Δ` (`SDer.mono` on the right),
     `R2' : y :: x :: Γ ⊢ Δ` (`SDer.mono` on the left),
     `V1 : Γ ⊢ x :: Δ` (`SDer.mono` on the left);
  3. cut on `x` then on `y` (in that order): `sCut rfl V1 (sCut rfl Q' R2')`.
     Every cut formula has rank `≤ k` (`x`, `y` from `hrank`; `Q`, `R1`, `R2`
     from `hL`, `hR`), so `scrk ≤ k`;
  4. the invariants transport: `SatCl` and `NoCopyAll` are `SDer.mono`-stable,
     the two new cuts take their subformula closure from the outer cut's
     closure over `sub a` (`x`, `y` are subformulas of `a`).

  So the conclusion `Γ ⊢ Δ` at cut rank `≤ k` exists, and with it every
  `SatClS S` invariant the row demands.

### §3. The `Cut`-root fold: its exact content, its two obstructions, and the one
ingredient the row's data do not supply

* `cutFold_iff_premises` — `CutFold S k Γ Δ c` is *exactly* the conjunction of
  two independent **premise obligations**: a derivation of `Γ ⊢ c :: Δ` and one
  of `c :: Γ ⊢ Δ`, each at cut rank `≤ k`, saturated, avoiding the subformula
  closure of `c`, and `S`-avoiding.  The fold has no other content.
* `no_congr_drop_cons`, `no_mono_drop_cons` — the left premise of the inner cut
  is `R1 : a :: Γ ⊢ c :: Δ`; the fold's first premise lives at `Γ`.  The two
  contexts have different members (`a ∉ Γ`), so `SDer.congr` cannot transport
  `R1`, and `SDer.mono` cannot shrink: the fold's premises are **new
  derivations**, not transports of the inner cut's premises.
* `no_congr_drop_cons_right` — the same for the second premise
  (`c :: a :: Γ` vs `c :: Γ`, needing `a ∉ Γ` and `a ≠ c`).
* `scrk_sCut_of_rank_succ` — a cut on `a` between premises of cut rank `≤ k`
  has cut rank **exactly** `k + 1`, so neither premise of the fold can be
  produced by the cut on `a` — the one route to `Γ ⊢ c :: Δ` that the row's own
  derivation exhibits (§5's `cf_cut_rank` is the instance of this fact there).
* `cutFold_succ_of_left_closure` — at rank `k + 1` the fold follows from the
  inner cut's data **plus one ingredient**: the outer left premise must avoid the
  subformula closure of `c` (`∀ b ∈ sub c, NoCopy b L`).  This is the ingredient
  the row's `SatClS` does **not** supply: its subformula closure is taken over
  `sub a`, not over `sub c`.
* §5's inhabited instance names that failure kernel-checked: all row hypotheses
  hold at a `Cut` root (`cf_instance`), the reduct exists, and
  `¬ ∀ b ∈ sub c, NoCopy b cfL` (`cf_no_left_closure`) — while the fold itself
  holds there for a different, closed reason (`cf_cutFold`), exactly as it must
  since the row is not refuted here.  So the ingredient is **independent of the
  row's data**: it is neither a consequence nor a refutation of `SatClS`.

### §4. The residual set, exactly

* `ResidualFolds` — the two fold obligations at rank `k`, and nothing else.
* `rootImpRRow_of_residualFolds` — `RootImpRRow` follows from `ResidualFolds`:
  the root case matrix of `GbMDLResidualRoot` re-run with its `HimpL` slot filled
  by `rowReduct_R_sImpL_root`.  The matrix is re-run rather than delegated to
  `rootImpRRow_of_folds` because that theorem's `HimpL` slot does not carry the
  `hL`/`hrank` data the root needs; the row no longer rests on the
  `→L`-at-`a` root, only on the two folds.

### §5. The inhabited `Cut`-root instance

`cf_instance` — `Γ = [atom 0]`, `Δ = [atom 0, atom 5]`, `a = atom 1 → atom 0`,
`c = atom 5`, `k = 0`: the row's full hypothesis list, the reduct
(`cf_rowReduct`), the fold (`cf_cutFold`), the failure of the closure ingredient
(`cf_no_left_closure`) and the exact rank `k + 1` of the route through the cut on
`a` (`cf_cut_rank`), all in one statement.

### §6. The root theorem is not vacuous

* `inst_rowReduct_via_root` — `rowReduct_R_sImpL_root` applied at
  `GbMDLResidualRoot`'s implication-free instance (whose right premise is `→L`
  *at the cut formula*, `instR_shape`), for every component `S`;
  `inst_rowReduct_via_root_nil` at `S = []`, using the instance's own
  `inst_satClS`, `inst_scrk_L`, `inst_scrk_R`, `inst_rank`.

## What remains, exactly

Build-ordered.  Strictly narrower than `GbMDLResidualRoot`'s list: item 3 there
is now a theorem, and item 2's obstruction is pinned to one named ingredient.

1. **`ImpRFold` at the `→R` root is open** — unchanged by this round (the
   `→R`-root fold at rank `k`, over an escape principal of `Δ`; the rank-`k+1`
   version and the absence of any escape principal are theorems of
   `GbMDLResidualRoot`).
2. **`CutFold` at the `Cut` root is open at rank `k`.**  By
   `cutFold_iff_premises` it needs both premises `Γ ⊢ c :: Δ` and `c :: Γ ⊢ Δ`
   with the closure of `sub c`; `no_congr_drop_cons`/`no_congr_drop_cons_right`
   show neither is a transport of `R1`/`R2`, and `scrk_sCut_of_rank_succ` shows
   the route through the cut on `a` lands at exactly `k + 1`.  Even at `k + 1`
   the fold needs the extra ingredient `∀ b ∈ sub c, NoCopy b L`
   (`cutFold_succ_of_left_closure`), which `SatClS` does not determine —
   §5's instance has the row's full hypothesis list and refutes that ingredient
   (`cf_no_left_closure`) while satisfying the fold by a closed reduct
   (`cf_cutFold`).  So the fold is sufficient but not implied by the row's data,
   and not refuted either.
3. **The `→L`-at-the-cut-formula root: closed**, `rowReduct_R_sImpL_root`
   (applied to the known instance in §6).

Nothing here refutes the row: §5's instance satisfies both the row's hypotheses
and the fold, and the two open folds remain sufficient (not necessary) forms of
the row.

**Frontier sentence.**  The root-use `→R` row of `ResidualCut` is now open
exactly at the `→R`-root fold `ImpRFold S k` (an escape principal of `Δ` at rank
`k`) and at the `Cut`-root fold `CutFold S k` (the two shrunk premises
`Γ ⊢ c :: Δ`, `c :: Γ ⊢ Δ`, whose left contexts cannot be dropped by `congr` or
`mono` and whose route through the cut on `a` costs exactly `k + 1`); the
`→L`-at-`a` root, both contraction cases, the closed-conclusion case, the leaf
and boxed rules, and the non-principal `→L` root are kernel-checked theorems
here and in `GbMDLResidualRoot`.

## Build order

1. §1's rank lemmas.
2. §2's `rowReduct_R_sImpL_root` (the reduct `sCut rfl V1 (sCut rfl Q' R2')` and
   its three invariant components).
3. §3's `cutFold_iff_premises`, the two transport obstructions,
   `scrk_sCut_of_rank_succ`, then `cutFold_succ_of_left_closure`.
4. §4's `ResidualFolds` and `rootImpRRow_of_residualFolds`.
5. §5's inhabited `Cut`-root instance and its refusal of the closure ingredient.
6. §6's `inst_rowReduct_via_root`, then `inst_rowReduct_via_root_nil`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile
(`#print axioms`, probe concatenated and deleted): every declaration uses only a
subset of `[propext, Quot.sound, Classical.choice]`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLCutFold

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLResidualRoot

/-! ## 1. Rank arithmetic at the root -/

/-- At `a = x → y` of rank `k + 1`, the left argument has rank at most `k`. -/
theorem rank_left_le_of_rank_imp_succ {a x y : Formula} {k : Nat}
    (ha : a = Formula.imp x y) (hr : rank a = k + 1) : rank x ≤ k := by
  subst ha
  simp only [rank_imp] at hr
  omega

/-- At `a = x → y` of rank `k + 1`, the right argument has rank at most `k`. -/
theorem rank_right_le_of_rank_imp_succ {a x y : Formula} {k : Nat}
    (ha : a = Formula.imp x y) (hr : rank a = k + 1) : rank y ≤ k := by
  subst ha
  simp only [rank_imp] at hr
  omega

/-! ## 2. The `→L`-at-the-cut-formula root -/

/-- **The `→L`-at-the-cut-formula root closes at rank `k`.**  The `→L` node's
principal *is* the cut formula, so no re-firing of `→L` at `Γ ⊢ Δ` exists; but
the principal reduction does: weaken `R1`, `R2` and `Q` into `Γ`, and cut on `x`
and then on `y`.  Both cut formulas have rank `≤ k` (`x`, `y` from
`rank a = k + 1`; the premises' own cuts from `hL`, `hR`), and `scrk` counts cut
formulas — not `rank c + 1` — so the composition satisfies the row's discipline.
The invariants transport because `SatCl`/`NoCopyAll` are `mono`-stable and the
new cuts' subformula closure is read off the outer cut's closure over `sub a`. -/
theorem rowReduct_R_sImpL_root {S : List Formula} {k : Nat} {Γ Δ Δ₁ : List Formula}
    {a x y z w : Formula} {ha : a = Formula.imp x y}
    {hm : Formula.imp x y ∈ a :: Δ} {hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ}
    {Q : SDer true (x :: Γ) (y :: Δ₁)}
    {hEq : Formula.imp z w = a} {Γ₁ : List Formula}
    {hm' : Formula.imp z w ∈ a :: Γ} {hsub' : ∀ v ∈ Γ₁, v ∈ a :: Γ}
    {R1 : SDer true Γ₁ (z :: Δ)} {R2 : SDer true (w :: Γ₁) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2)))
    (hL : scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k)
    (hR : scrk (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2) ≤ k)
    (hrank : rank a = k + 1) : RowReduct S k Γ Δ := by
  obtain ⟨hclQ, hclR, hnQ, hnR, -, -, hnaR, hnaΔ⟩ := rootImpR_invariants hS
  obtain ⟨hclos, -, -⟩ :=
    (satCl_cut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2)).mp hS.1
  obtain ⟨hnL, -⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpL (Γ := a :: Γ) (Δ := Δ) (Γ₁ := Γ₁) hm' hsub' R1 R2)).mp hS.2
  subst ha
  obtain ⟨hz, hw⟩ := Formula.imp.inj hEq
  subst z
  subst w
  obtain ⟨hclR1, hclR2⟩ := (satCl_sImpL).mp hclR
  have hnaΓ₁ : Formula.imp x y ∉ Γ₁ := ((noCopy_sImpL_iff).mp hnaR).1
  have hΔ₁Δ : ∀ v ∈ Δ₁, v ∈ Δ := mem_of_sub_cons_of_not_mem hsub hnaΔ
  have hΓ₁Γ : ∀ v ∈ Γ₁, v ∈ Γ := mem_of_sub_cons_of_not_mem hsub' hnaΓ₁
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ rfl hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ rfl hrank
  have hQk : scrk Q ≤ k := by simpa using hL
  have hR1k : scrk R1 ≤ k := by
    have h := hR; rw [scrk_sImpL] at h; omega
  have hR2k : scrk R2 ≤ k := by
    have h := hR; rw [scrk_sImpL] at h; omega
  have hΔy' : ∀ v ∈ y :: Δ₁, v ∈ y :: Δ := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact sub_cons_self (a := y) v (hΔ₁Δ v hv)
  have hΓy : ∀ v ∈ y :: Γ₁, v ∈ y :: x :: Γ := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_cons_of_mem x (hΓ₁Γ v hv))
  let hQ' : SDer true (x :: Γ) (y :: Δ) := SDer.mono Q (fun v hv => hv) hΔy'
  let hR1' : SDer true Γ (x :: Δ) := SDer.mono R1 hΓ₁Γ (fun v hv => hv)
  let hR2' : SDer true (y :: x :: Γ) Δ := SDer.mono R2 hΓy (fun v hv => hv)
  let hG : SDer true (x :: Γ) Δ := SDer.sCut rfl hQ' hR2'
  let hH : SDer true Γ Δ := SDer.sCut rfl hR1' hG
  refine ⟨hH, ?_, ?_, ?_⟩
  · rw [scrk_sCut, scrk_sCut, scrk_mono, scrk_mono, scrk_mono]
    omega
  · refine (satCl_cut rfl hR1' hG).mpr ⟨?_, ?_, ?_⟩
    · intro b hb
      exact ⟨(noCopy_mono_iff (a := b) R1 hΓ₁Γ (fun v hv => hv)).mpr
          (((noCopy_sImpL_iff).mp (hclos b (sub_imp_left hb)).2).2.1),
        (noCopy_sCut_iff rfl hQ' hR2').mpr
          ⟨(noCopy_mono_iff (a := b) Q (fun v hv => hv) hΔy').mpr
            (((noCopy_sImpR_iff).mp (hclos b (sub_imp_left hb)).1).2),
          (noCopy_mono_iff (a := b) R2 hΓy (fun v hv => hv)).mpr
            (((noCopy_sImpL_iff).mp (hclos b (sub_imp_left hb)).2).2.2)⟩⟩
    · exact (satCl_mono_iff R1 hΓ₁Γ (fun v hv => hv)).mpr hclR1
    · refine (satCl_cut rfl hQ' hR2').mpr ⟨?_, ?_, ?_⟩
      · intro b hb
        exact ⟨(noCopy_mono_iff (a := b) Q (fun v hv => hv) hΔy').mpr
            (((noCopy_sImpR_iff).mp (hclos b (sub_imp_right hb)).1).2),
          (noCopy_mono_iff (a := b) R2 hΓy (fun v hv => hv)).mpr
            (((noCopy_sImpL_iff).mp (hclos b (sub_imp_right hb)).2).2.2)⟩
      · exact (satCl_mono_iff Q (fun v hv => hv) hΔy').mpr hclQ
      · exact (satCl_mono_iff R2 hΓy (fun v hv => hv)).mpr hclR2
  · refine (noCopyAll_cut_iff rfl hR1' hG).mpr ⟨?_, ?_⟩
    · intro b hb
      exact (noCopy_mono_iff (a := b) R1 hΓ₁Γ (fun v hv => hv)).mpr
        (((noCopy_sImpL_iff).mp (hnR b hb)).2.1)
    · refine (noCopyAll_cut_iff rfl hQ' hR2').mpr ⟨?_, ?_⟩
      · intro b hb
        exact (noCopy_mono_iff (a := b) Q (fun v hv => hv) hΔy').mpr
          (((noCopy_sImpR_iff).mp (hnL b hb)).2)
      · intro b hb
        exact (noCopy_mono_iff (a := b) R2 hΓy (fun v hv => hv)).mpr
          (((noCopy_sImpL_iff).mp (hnR b hb)).2.2)

/-! ## 3. The `Cut`-root fold: exact content, obstructions, and the missing
ingredient -/

/-- **The exact content of the `Cut`-root fold.**  `CutFold S k Γ Δ c` is a pair
of independent premise obligations: derivations of `Γ ⊢ c :: Δ` and `c :: Γ ⊢ Δ`
at cut rank `≤ k`, saturated, avoiding the subformula closure of `c`, and
`S`-avoiding.  Nothing else — in particular no transport of the inner cut's own
premises, whose left contexts carry the cut formula `a`. -/
theorem cutFold_iff_premises {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {c : Formula} :
    CutFold S k Γ Δ c ↔
      (∃ U1 : SDer true Γ (c :: Δ),
          scrk U1 ≤ k ∧ SatCl U1 ∧ (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1) ∧
        (∃ U2 : SDer true (c :: Γ) Δ,
          scrk U2 ≤ k ∧ SatCl U2 ∧ (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2) := by
  constructor
  · rintro ⟨U1, U2, h1, h2, hc1, hc2, hcl, hn1, hn2⟩
    exact ⟨⟨U1, h1, hc1, fun b hb => (hcl b hb).1, hn1⟩,
      ⟨U2, h2, hc2, fun b hb => (hcl b hb).2, hn2⟩⟩
  · rintro ⟨⟨U1, h1, hc1, hcl1, hn1⟩, ⟨U2, h2, hc2, hcl2, hn2⟩⟩
    exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hcl1 b hb, hcl2 b hb⟩, hn1, hn2⟩

/-- **The first premise of the fold is not a congruence of the inner cut's left
premise.**  `R1 : a :: Γ ⊢ c :: Δ` and the fold needs `Γ ⊢ c :: Δ`; when
`a ∉ Γ` the two left contexts do not have the same members, so `SDer.congr`
cannot transport `R1`. -/
theorem no_congr_drop_cons {a : Formula} {Γ : List Formula} (h : a ∉ Γ) :
    ¬ (∀ x, x ∈ a :: Γ ↔ x ∈ Γ) := by
  intro hc
  exact h ((hc a).mp List.mem_cons_self)

/-- **Monotonicity cannot shrink either**: `SDer.mono` asks for an inclusion of
the *source* context into the target, so `R1 : a :: Γ ⊢ c :: Δ` yields
derivations at supersets of `a :: Γ`, and at `a ∉ Γ` not at `Γ`. -/
theorem no_mono_drop_cons {a : Formula} {Γ : List Formula} (h : a ∉ Γ) :
    ¬ (∀ x ∈ a :: Γ, x ∈ Γ) := by
  intro hm
  exact h (hm a List.mem_cons_self)

/-- **The second premise of the fold is not a congruence of the inner cut's right
premise either.**  `R2 : c :: a :: Γ ⊢ Δ` and the fold needs `c :: Γ ⊢ Δ`; when
`a ∉ Γ` and `a ≠ c` the two left contexts differ (`a` is a member of the first
and not of the second). -/
theorem no_congr_drop_cons_right {a c : Formula} {Γ : List Formula}
    (h : a ∉ Γ) (hne : a ≠ c) :
    ¬ (∀ x, x ∈ c :: a :: Γ ↔ x ∈ c :: Γ) := by
  intro hc
  have hmem : a ∈ c :: a :: Γ := List.mem_cons_of_mem c List.mem_cons_self
  rcases List.mem_cons.mp ((hc a).mp hmem) with heq | hin
  · exact hne heq
  · exact h hin

/-- **The route through the cut formula costs exactly `k + 1`.**  Any cut on `a`
of rank `k + 1` whose premises have cut rank `≤ k` has cut rank exactly `k + 1`,
so it cannot feed either premise of `CutFold` at rank `k`. -/
theorem scrk_sCut_of_rank_succ {k : Nat} {Γ Δ : List Formula} {a : Formula}
    {U : SDer true Γ (a :: Δ)} {V : SDer true (a :: Γ) Δ}
    (hU : scrk U ≤ k) (hV : scrk V ≤ k) (hr : rank a = k + 1) :
    scrk (SDer.sCut rfl U V) = k + 1 := by
  rw [scrk_sCut]
  omega

/-- **The `Cut`-root fold at rank `k + 1`, modulo one named ingredient.**  With
the inner cut's invariants (`hS`, `hL`, `hR`) and the rank equation, the fold at
`k + 1` follows from a single extra fact: the outer left premise `L` avoids the
whole subformula closure of the inner cut formula `c`
(`∀ b ∈ sub c, NoCopy b L`).  Both premises are cuts on `a` — of the widened `L`
with `R1`, and of `L` with the exchanged `R2` — so both have cut rank exactly
`k + 1` (`scrk_sCut_of_rank_succ`), which is why the fold lands at `k + 1`.
`SatClS` supplies this closure over `sub a`, never over `sub c`: the ingredient
is independent of the row's data (§5). -/
theorem cutFold_succ_of_left_closure {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)}
    {R1 : SDer true (a :: Γ) (c :: Δ)} {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut rfl R1 R2) ≤ k)
    (hrank : rank a = k + 1)
    (hnoL : ∀ b ∈ sub c, NoCopy b L) :
    CutFold S (k + 1) Γ Δ c := by
  obtain ⟨hclcut, hncut⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ := (satCl_cut rfl L (SDer.sCut rfl R1 R2)).mp hclcut
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sCut rfl R1 R2)).mp hncut
  obtain ⟨hclosC, hclR1, hclR2⟩ := (satCl_cut rfl R1 R2).mp hclR
  obtain ⟨hnR1, hnR2⟩ := (noCopyAll_cut_iff rfl R1 R2).mp hnR
  have hR1k : scrk R1 ≤ k := by
    have h := hR; rw [scrk_sCut] at h; omega
  have hR2k : scrk R2 ≤ k := by
    have h := hR; rw [scrk_sCut] at h; omega
  have hL1sub : ∀ v ∈ a :: Δ, v ∈ a :: c :: Δ := fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (List.mem_cons_of_mem c hv)
  have hLΓ : ∀ v ∈ Γ, v ∈ c :: Γ := fun v hv => List.mem_cons_of_mem c hv
  have hswap : ∀ v, v ∈ c :: a :: Γ ↔ v ∈ a :: c :: Γ := by
    intro v
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | rfl | hv)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hv)
    · rintro (rfl | rfl | hv)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hv)
  let L1 : SDer true Γ (a :: c :: Δ) := SDer.mono L (fun v hv => hv) hL1sub
  let L2 : SDer true (c :: Γ) (a :: Δ) := SDer.mono L hLΓ (fun v hv => hv)
  let R2' : SDer true (a :: c :: Γ) Δ :=
    SDer.congr R2 (fun v => hswap v) (fun v => Iff.rfl)
  let U1 : SDer true Γ (c :: Δ) := SDer.sCut rfl L1 R1
  let U2 : SDer true (c :: Γ) Δ := SDer.sCut rfl L2 R2'
  have hL1sat : SatCl L1 := (satCl_mono_iff L (fun v hv => hv) hL1sub).mpr hclL
  have hL2sat : SatCl L2 := (satCl_mono_iff L hLΓ (fun v hv => hv)).mpr hclL
  have hR2'sat : SatCl R2' :=
    (satCl_congr_iff R2 (fun v => hswap v) (fun v => Iff.rfl)).mpr hclR2
  have hL1nc : ∀ b ∈ sub c, NoCopy b L1 := fun b hb =>
    (noCopy_mono_iff (a := b) L (fun v hv => hv) hL1sub).mpr (hnoL b hb)
  have hL2nc : ∀ b ∈ sub c, NoCopy b L2 := fun b hb =>
    (noCopy_mono_iff (a := b) L hLΓ (fun v hv => hv)).mpr (hnoL b hb)
  have hR2'nc : ∀ b ∈ sub c, NoCopy b R2' := fun b hb =>
    (noCopy_congr_iff R2 (fun v => hswap v) (fun v => Iff.rfl)).mpr
      ((hclosC b hb).2)
  refine ⟨U1, U2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [U1, L1, scrk_sCut, scrk_mono]
    omega
  · simp only [U2, L2, R2', scrk_sCut, scrk_mono, scrk_congr]
    omega
  · refine (satCl_cut rfl L1 R1).mpr ⟨?_, hL1sat, hclR1⟩
    intro b hb
    exact ⟨(noCopy_mono_iff (a := b) L (fun v hv => hv) hL1sub).mpr
        (hclos b hb).1,
      ((noCopy_sCut_iff rfl R1 R2).mp (hclos b hb).2).1⟩
  · refine (satCl_cut rfl L2 R2').mpr ⟨?_, hL2sat, hR2'sat⟩
    intro b hb
    exact ⟨(noCopy_mono_iff (a := b) L hLΓ (fun v hv => hv)).mpr (hclos b hb).1,
      (noCopy_congr_iff R2 (fun v => hswap v) (fun v => Iff.rfl)).mpr
        ((noCopy_sCut_iff rfl R1 R2).mp (hclos b hb).2).2⟩
  · intro b hb
    exact ⟨(noCopy_sCut_iff rfl L1 R1).mpr
        ⟨hL1nc b hb, (hclosC b hb).1⟩,
      (noCopy_sCut_iff rfl L2 R2').mpr ⟨hL2nc b hb, hR2'nc b hb⟩⟩
  · refine (noCopyAll_cut_iff rfl L1 R1).mpr ⟨?_, hnR1⟩
    intro b hb
    exact (noCopy_mono_iff (a := b) L (fun v hv => hv) hL1sub).mpr (hnL b hb)
  · refine (noCopyAll_cut_iff rfl L2 R2').mpr ⟨?_, ?_⟩
    · intro b hb
      exact (noCopy_mono_iff (a := b) L hLΓ (fun v hv => hv)).mpr (hnL b hb)
    · intro b hb
      exact (noCopy_congr_iff R2 (fun v => hswap v) (fun v => Iff.rfl)).mpr
        (hnR2 b hb)

/-! ## 4. The residual set, exactly -/

/-- **The residual set of the root-use `→R` row.**  The two folds at rank `k`:
the `→R`-root fold at an escape principal of `Δ`, and the `Cut`-root fold.  Every
other root of the row is a theorem of `GbMDLResidualRoot`; the
`→L`-at-the-cut-formula root is `rowReduct_R_sImpL_root`. -/
def ResidualFolds : Prop :=
  (∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ Δ' : List Formula}
      {a x y z w : Formula} (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
      (R' : SDer true (z :: a :: Γ) (w :: Δ')),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) →
      scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k →
      ImpRFold S k Γ Δ z w) ∧
    (∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
      (ha : a = Formula.imp x y)
      (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
      (Q : SDer true (x :: Γ) (y :: Δ₁))
      (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ),
      SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
        (SDer.sCut rfl R1 R2)) →
      scrk (SDer.sCut rfl R1 R2) ≤ k →
      CutFold S k Γ Δ c)

/-- **The row follows from the residual set.**  The root case matrix of
`GbMDLResidualRoot` with its `→L`-at-`a` slot filled by
`rowReduct_R_sImpL_root`: every root of the right premise except `→R` and `Cut`
is a theorem there, the left contraction is dispatched first, and the two folds
are the hypothesis `H`. -/
theorem rootImpRRow_of_residualFolds (H : ResidualFolds) : RootImpRRow := by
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
        · exact rowReduct_R_sImpL_root (ha := ha) (hEq := heq) hS hL hR hrank
        · exact rowReduct_R_sImpL (ha := ha) hS hR (fun h => hmemΓ (h ▸ hin))
    | sImpR hm' hsub' R' =>
        exact rowReduct_of_impRFold (hm' := hm')
          (H.1 S k ha hm hsub Q hm' hsub' R' hS hR)
    | sFour hm' hsub' R' => exact rowReduct_R_sFour (ha := ha) hS hR
    | sT hm' hsub' R' => exact rowReduct_R_sT (ha := ha) hS hR
    | sMon h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sMon (ha := ha) hS hR
    | sD1 h1 hsub' R' => exact rowReduct_R_sD1 (ha := ha) hS hR
    | sD2 h1 h2 hsub' R1 R2 R3 => exact rowReduct_R_sD2 (ha := ha) hS hR
    | sCut hc' R1 R2 =>
        exact rowReduct_of_cutFold (rank_le_of_scrk_sCut hR)
          (H.2 S k ha hm hsub Q R1 R2 hS hR)

/-! ## 5. The inhabited `Cut`-root instance

`Γ = [atom 0]`, `Δ = [atom 0, atom 5]`, `a = atom 1 → atom 0`, `c = atom 5`:
the left premise is `→R` at `a` with the explicit tail `atom 5`, and the right
premise is a cut on the atom `atom 5` over two initial sequents.  Every row
hypothesis holds — the non-deletion condition is met because the inner cut's
premises are initial sequents at their own cut formula, which is not deletable —
and the conclusion `atom 0` is an initial sequent.  The instance therefore names
the one ingredient `cutFold_succ_of_left_closure` needs and `SatClS` does not
supply: the outer left premise does **not** avoid `sub c = [atom 5]`. -/

/-- The instance's left context. -/
abbrev cfΓ : List Formula := [Formula.atom 0]

/-- The instance's right context. -/
abbrev cfΔ : List Formula := [Formula.atom 0, Formula.atom 5]

/-- The instance's cut formula: `atom 1 → atom 0`, of rank one. -/
abbrev cfA : Formula := Formula.imp (Formula.atom 1) (Formula.atom 0)

/-- The instance's inner cut formula: the atom `atom 5`, of rank zero. -/
abbrev cfC : Formula := Formula.atom 5

/-- The `→R` premise's explicit tail, which carries the inner cut formula. -/
abbrev cfΔ₁ : List Formula := [Formula.atom 5]

/-- The left premise of the inner cut, over the `→R` tail. -/
abbrev cfQ1 : SDer true (Formula.atom 1 :: cfΓ)
    (Formula.atom 0 :: Formula.atom 0 :: cfΔ₁) :=
  SDer.ax (p := 0) (by simp [cfΓ]) (by simp [cfΔ₁])

/-- The right premise of the inner cut. -/
abbrev cfQ2 : SDer true (Formula.atom 0 :: Formula.atom 1 :: cfΓ)
    (Formula.atom 0 :: cfΔ₁) :=
  SDer.ax (p := 0) (by simp [cfΓ]) (by simp [cfΔ₁])

/-- The `→R` premise `atom 1 :: Γ ⊢ atom 0 :: Δ₁`: a cut on the atom `atom 0`
between the two initial sequents above. -/
abbrev cfQ : SDer true (Formula.atom 1 :: cfΓ) (Formula.atom 0 :: cfΔ₁) :=
  SDer.sCut rfl cfQ1 cfQ2

/-- The row's left premise: `→R` at `cfA`, over the leaky tail `cfΔ₁`. -/
abbrev cfL : SDer true cfΓ (cfA :: cfΔ) :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 0)
    (Γ := cfΓ) (Δ := cfA :: cfΔ) (Δ₁ := cfΔ₁)
    (by simp [cfA, cfΔ]) (by simp [cfA, cfΔ, cfΔ₁]) cfQ

/-- The widened left premise, at the right context the cut on `cfA` needs. -/
abbrev cfL1 : SDer true cfΓ (cfA :: cfC :: cfΔ) :=
  SDer.mono cfL (fun v hv => hv) (fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem cfA (List.mem_cons_of_mem cfC hv))

/-- The inner cut's left premise. -/
abbrev cfR1 : SDer true (cfA :: cfΓ) (cfC :: cfΔ) :=
  SDer.ax (p := 0) (by simp [cfA, cfΓ]) (by simp [cfC, cfΔ])

/-- The inner cut's right premise. -/
abbrev cfR2 : SDer true (cfC :: cfA :: cfΓ) cfΔ :=
  SDer.ax (p := 0) (by simp [cfA, cfC, cfΓ]) (by simp [cfΔ])

/-- The row's right premise: a cut on `cfC` over two initial sequents. -/
abbrev cfR : SDer true (cfA :: cfΓ) cfΔ :=
  SDer.sCut rfl cfR1 cfR2

/-- The row's cut node. -/
abbrev cfCut : SDer true cfΓ cfΔ := SDer.sCut rfl cfL cfR

theorem cf_satCl : SatCl cfCut := by
  rw [cfCut, satCl_cut]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    have hb' : b = cfA ∨ b = Formula.atom 1 ∨ b = Formula.atom 0 := by
      simpa only [cfA, sub, List.mem_cons, List.mem_append, List.mem_singleton,
        List.not_mem_nil, or_false] using hb
    rcases hb' with rfl | rfl | rfl
    · exact ⟨by simp [cfL, cfQ, cfQ1, cfQ2, cfΔ₁, NoCopy],
        by simp [cfR, cfR1, cfR2, NoCopy]⟩
    · exact ⟨by simp [cfL, cfQ, cfQ1, cfQ2, cfΔ₁, NoCopy],
        by simp [cfR, cfR1, cfR2, NoCopy]⟩
    · exact ⟨by simp [cfL, cfQ, cfQ1, cfQ2, cfΔ₁, NoCopy],
        by simp [cfR, cfR1, cfR2, NoCopy]⟩
  · simp only [cfL, SatCl]
    refine ⟨?_, trivial, trivial⟩
    intro b hb
    have hb' : b = Formula.atom 0 := by simpa [sub, List.mem_singleton] using hb
    subst hb'
    exact ⟨by simp only [cfQ1, NoCopy], by simp only [cfQ2, NoCopy]⟩
  · simp only [cfR, SatCl]
    refine ⟨?_, trivial, trivial⟩
    intro b hb
    have hb' : b = Formula.atom 5 := by
      simpa [cfC, sub, List.mem_singleton] using hb
    subst hb'
    exact ⟨by simp only [cfR1, NoCopy], by simp only [cfR2, NoCopy]⟩

theorem cf_satClS : SatClS [] cfCut :=
  ⟨cf_satCl, fun z hz => by simp at hz⟩

theorem cf_scrk_L : scrk cfL ≤ 0 := by
  have h : scrk cfL = 0 := by simp [cfL, cfQ, cfQ1, cfQ2]
  omega

theorem cf_scrk_R : scrk cfR ≤ 0 := by
  have h : scrk cfR = 0 := by simp [cfR, cfR1, cfR2]
  omega

theorem cf_rank : rank cfA = 0 + 1 := by simp [cfA]

theorem cf_not_del : ¬ (DelCut cfL cfR ∧ AllDel cfL ∧ AllDel cfR) := by
  rintro ⟨-, hL, -⟩
  have hQ : AllDel cfQ := (allDel_sImpR).mp hL
  have hdel : DelCut cfQ1 cfQ2 := ((allDel_sCut_iff rfl cfQ1 cfQ2).mp hQ).1
  rcases hdel with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h1 (by simp [UsesRoot, cfQ1])
  · exact h1 (by simp [UsesRoot, cfQ2])

/-- **The ingredient fails at the instance**: the outer left premise does not
avoid `atom 5 = sub cfC`, because `atom 5` is exactly its explicit `→R` tail. -/
theorem cf_no_left_closure : ¬ (∀ b ∈ sub cfC, NoCopy b cfL) := by
  intro h
  have h5 : (Formula.atom 5) ∈ sub cfC := by
    simpa only [cfC] using self_mem_sub (Formula.atom 5)
  have hnc := h (Formula.atom 5) h5
  simp only [cfL, cfΔ₁, NoCopy] at hnc
  exact hnc.1 List.mem_cons_self

/-- **The canonical trimmed premise costs exactly `k + 1`**: the route through
the cut on `a` is one rank step above the row's discipline. -/
theorem cf_cut_rank : scrk (SDer.sCut rfl cfL1 cfR1) = 0 + 1 := by
  simp only [cfL1, cfR1, scrk_sCut, scrk_mono, scrk_sImpR, scrk_ax, cfL, cfQ,
    cfQ1, cfQ2, rank_imp, rank_atom]
  omega

/-- The instance's conclusion is closed: the initial sequent `atom 0`. -/
theorem cf_rowReduct : RowReduct [] 0 cfΓ cfΔ := by
  refine ⟨SDer.ax (p := 0) (by simp [cfΓ]) (by simp [cfΔ]),
    ?_, ?_, ?_⟩
  · rw [scrk_ax]; omega
  · simp only [SatCl]
  · intro z _
    simp only [NoCopy]

/-- **The fold holds at the instance**, by a closed reduct rather than by the
construction of `cutFold_succ_of_left_closure`: no refutation of the fold is
claimed here. -/
theorem cf_cutFold : CutFold [] 0 cfΓ cfΔ cfC := by
  refine ⟨SDer.ax (p := 0) (by simp [cfΓ]) (by simp [cfC, cfΔ]),
    SDer.ax (p := 0) (by simp [cfC, cfΓ]) (by simp [cfΔ]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_ax]; omega
  · rw [scrk_ax]; omega
  · simp only [SatCl]
  · simp only [SatCl]
  · intro b hb
    exact ⟨by simp only [NoCopy], by simp only [NoCopy]⟩
  · intro z _
    simp only [NoCopy]
  · intro z _
    simp only [NoCopy]

/-- **The inhabited `Cut`-root instance, assembled and kernel-checked.**  The
row's full hypothesis list holds at the `Cut` root (`SatClS`, the two rank
bounds, the rank equation, non-deletion), the row's reduct exists, the fold holds
for a closed reason — and the one ingredient `cutFold_succ_of_left_closure`
needs beyond the row's data fails, while the canonical route through the cut on
`a` costs exactly `k + 1`. -/
theorem cf_instance :
    SatClS [] cfCut ∧ scrk cfL ≤ 0 ∧ scrk cfR ≤ 0 ∧ rank cfA = 0 + 1 ∧
      ¬ (DelCut cfL cfR ∧ AllDel cfL ∧ AllDel cfR) ∧
      ¬ (∀ b ∈ sub cfC, NoCopy b cfL) ∧
      scrk (SDer.sCut rfl cfL1 cfR1) = 0 + 1 ∧
      CutFold [] 0 cfΓ cfΔ cfC ∧ RowReduct [] 0 cfΓ cfΔ :=
  ⟨cf_satClS, cf_scrk_L, cf_scrk_R, cf_rank, cf_not_del, cf_no_left_closure,
    cf_cut_rank, cf_cutFold, cf_rowReduct⟩

/-! ## 6. The root theorem applies to `GbMDLResidualRoot`'s instance -/

/-- **The `→L`-at-`a` closure is not vacuous.**  `GbMDLResidualRoot`'s
implication-free instance has its right premise `→L` *at the cut formula*
(`instR_shape`), so the hypothesis list of `rowReduct_R_sImpL_root` holds there —
`SatClS`, both rank bounds, the rank equation — and the theorem yields a reduct
of `instΓ ⊢ instΔ` (a cut, not the instance's initial sequent: the root theorem
constructs a new derivation, which is exactly what the root needs). -/
theorem inst_rowReduct_via_root {S : List Formula} (hS : SatClS S instCut) :
    RowReduct S 0 instΓ instΔ :=
  rowReduct_R_sImpL_root (S := S) (k := 0) (Γ := instΓ) (Δ := instΔ) (Δ₁ := [])
    (a := instA) (x := Formula.atom 1) (y := Formula.atom 0)
    (z := Formula.atom 1) (w := Formula.atom 0)
    (ha := rfl) (hm := by simp [instA, instΔ]) (hsub := by simp)
    (Q := instQ) (hEq := rfl) (Γ₁ := [Formula.atom 2])
    (hm' := by simp [instA]) (hsub' := by simp [instA, instΓ])
    (R1 := instR1) (R2 := instR2)
    hS inst_scrk_L inst_scrk_R inst_rank

/-- The instance's reduct through the root theorem at the empty component, with
no hypothesis left: the instance's own `SatClS`, rank bounds and rank equation
supply the root theorem's hypothesis list. -/
theorem inst_rowReduct_via_root_nil : RowReduct [] 0 instΓ instΔ :=
  inst_rowReduct_via_root inst_satClS

end Scripture.Vedic.GbMDLCutFold
