import Scripture.Vedic.GbMDLCutRoot

/-!
# Layer 3 — GbMDL: the essential shape of the `Cut` root

`GbMDLCutRoot` decided the `Cut`-root fold `CutFold S k Γ Δ c` whenever the inner
cut is passive in the cut formula `a` (`cutFold_of_passive`), whenever `c = a`
(`cutFold_of_inner_eq`), and at rank `k + 1` whenever `c ∈ sub a`
(`cutFold_succ_of_sub`).  It left the **essential shape** — `Uses a R1 ∨ Uses a R2`
with `c ∉ sub a` — undecided at rank `k`.  This module settles what can be
settled about that shape, in the exact form the row consumes.

## What is proved

### §0. The contraction sub-shape

* `cutFold_of_mem_left` — if `a ∈ Γ`, the contexts `a :: Γ` and `Γ` (and
  `c :: a :: Γ` and `c :: Γ`) have the same members, so both fold premises are
  congruences of `R1`/`R2` **at the row's own rank `k`**.  This closes the
  essential shape on the contraction side with no essentiality hypothesis.

### §1. The rank-`k+1` route, and why essentiality does not pay for it

* `scrk_cut_route_eq_of_rank_succ` — every weakening of a cut on `a` of rank
  `k + 1` between premises of cut rank `≤ k` has cut rank **exactly** `k + 1`
  (the `escapeCut_scrk_eq` pattern): the canonical route through the cut on `a`
  can never be a rank-`k` fold premise.  This is the general lower bound on the
  construction route.
* §3's inhabited instance `es_…` has the full row data at the `Cut` root, the
  essential shape `Uses a R1` with `c ∉ sub a`, and refutes the extra ingredient
  `∀ b ∈ sub c, NoCopy b L` that `cutFold_succ_of_left_closure` needs.  So the
  essential use does **not** make the left-closure ingredient derivable:
  `cutFold_succ_of_essential` cannot exist on the row data alone.  At the same
  instance the fold nevertheless holds at rank `k` (`es_cutFold`), by a closed
  reduct — the essential shape is not refuted, only the closure route is.

### §2. The rank-`k` principal reduction in the `→L`-root shape

The decisive observation: when the outer left premise is `→R` at `a = x → y`
(the row's shape) and the inner premise's root is `→L` at the same `a`
(`R1 = sImpL` at the principal `a`), the cut on `a` can be pushed to rank `k`
by a *pair of cuts on the subformulas* `x` and `y`, whose ranks are `≤ k`:

* `foldLeft_of_sImpL_root` — the fold's first premise `Γ ⊢ c :: Δ` at cut rank
  `≤ k`, saturated, avoiding `sub c` and `S`, from the `→R` premise
  `Q : x :: Γ ⊢ y :: Δ₁` and the two `→L` premises `A : Γ₁ ⊢ x :: c :: Δ`,
  `B : y :: Γ₁ ⊢ c :: Δ`.  The construction is
  `cut A (cut (widen Q) (widen B))` on `x` then `y`; the extra hypothesis it
  consumes is exactly the **tail closure of `Q` for `sub c`**
  (`∀ b ∈ sub c, NoCopy b Q`), not the full left closure of `L`.
* `foldRight_of_sImpL_root` — the dual second premise `c :: Γ ⊢ Δ` at rank `≤ k`
  when `R2 = sImpL` at `a`.
* `cutFold_of_both_sImpL_roots` — both inner premises rooted at `→L` at `a`:
  the fold at rank `k`.
* `cutFold_of_left_sImpL_root_of_notUses_right`,
  `cutFold_of_right_sImpL_root_of_notUses_left` — one rooted at `→L` at `a`, the
  other passive: the other premise is `GbMDLCutRoot.foldRight_of_passive` /
  `foldLeft_of_passive` at the same rank `k`.
* `q_closure_of_mem_sub` — when `c ∈ sub a` the row's own closure already
  supplies the `Q`-tail closure (`NoCopy b L` unfolds to `b ∉ Δ₁ ∧ NoCopy b Q`),
  so `cutFold_of_both_sImpL_roots_of_mem_sub`,
  `cutFold_of_left_sImpL_root_of_mem_sub_of_notUses_right` and
  `cutFold_of_right_sImpL_root_of_mem_sub_of_notUses_left` give the fold at
  **rank `k`** with no extra hypothesis in the `→L`-root shape — strictly
  stronger than `GbMDLCutRoot.cutFold_succ_of_sub`, which reaches only `k + 1`
  (and from any shape).
* `es_no_q_closure` — the tail closure of `Q` is **not** determined by
  the row data: the instance of §3 has the row data and the `→L`-root shape but
  `¬ (∀ b ∈ sub c, NoCopy b Q)`, while its fold still holds.

### §2b. The `Cut`-root obligation is exactly its essential restriction

* `CutFoldObligation`, `EssentialCutFold` — the `Cut`-root obligation of
  `GbMDLCutFold.ResidualFolds` as a named `Prop`, and its restriction to the
  essential shape.
* `cutFoldObligation_iff_essential` — the two are equivalent: the passive
  complement is `GbMDLCutRoot.cutFold_of_passive` at the same rank, so the
  essential shape is the *exact* residual of the `Cut`-root fold, with no rank
  step left on the passive side.

### §3. The inhabited essential instance

* `es_…` — the row data (`SatClS`, both rank bounds, the rank equation), the
  essential root use (`UsesRoot a R1`), `c ∉ sub a`, the failure of both the left
  closure and the `Q`-tail closure, the exact `k + 1` rank of the canonical cut
  route, and the fold at the row's rank `k = 1` (`es_instance`).

So in the `→L`-root shape the *rank* obstruction disappears completely — the
principal cut on `a` is replaced by cuts on `x` and `y` at rank `≤ k` — and the
only surviving obstruction is tail closure.  This is the exact sense in which the
essential shape is a tail phenomenon, not a rank phenomenon.

## What remains, exactly

1. **Q-tail closure is not derivable from the row.**  §3's instance has the
   full row data, essential use, `c ∉ sub a`, `R1` rooted at `→L` at `a`, and
   `¬ (∀ b ∈ sub c, NoCopy b Q)` (and `¬ (∀ b ∈ sub c, NoCopy b L)`).  Whether
   the fold at rank `k` holds in an instance whose `→L`-root shape is real and
   whose `Q`-tail closure fails *and* whose other premise is essential — i.e.
   whether some *different* derivation can satisfy the tail discipline — is not
   decided; no counterexample and no construction is known.
2. **The remaining root shapes of the essential case.**  If the essential use is
   not at an `→L` root (the only root shape for which the rank-`k` principal
   reduction is constructed here), the fold at rank `k` is not decided.  In
   particular `UsesRoot a R1` at `sImpR` forces `a ∈ c :: Δ` (handled at rank
   `k` when `c = a` by `cutFold_of_inner_eq`, and otherwise only the first fold
   premise is reached at rank `k`, from the left closure, by
   `mono (congr L)`; the second is not addressed), and *deep* essential uses
   (`UsesBelow`) are not analysed.  With the
   `→L`-root shapes and `c ∈ sub a` the rank-`k` fold is unconditional
   (`cutFold_of_both_sImpL_roots_of_mem_sub` and its mixed forms); the open part
   of the essential shape is therefore the `→L`-root shape with `c ∉ sub a` and
   failing `Q`-tail closure, together with the non-`→L` root shapes.  At rank
   `k + 1` the fold is available from the left closure
   (`cutFold_succ_of_left_closure`), which §2 shows independent.
3. **No counterexample to the fold, and no rank obstruction to find.**  The
   fold is not refuted in any essential shape: §3's instance is positive, and
   the `→L`-root construction is a genuine rank-`k` witness whenever the tail
   closure holds.  A rank lower bound cannot refute the fold either:
   `GbMDLCutRoot.foldPremises_rank_zero` gives cut-free derivations of both fold
   premises at **every** instance of the row, so any failure would have to be
   the syntactic tail discipline, not rank or validity (`foldPremises_valid`).

**Frontier sentence.**  The `Cut`-root fold at rank `k` is a theorem in the
essential shape on the contraction side (`cutFold_of_mem_left`), in the
`→L`-root shape with the `→R`-premise tail closure `∀ b ∈ sub c, NoCopy b Q`
(`foldLeft_of_sImpL_root`/`foldRight_of_sImpL_root`, both at rank `k`, no rank
step), and in the `→L`-root shape with `c ∈ sub a` unconditionally
(`cutFold_of_both_sImpL_roots_of_mem_sub` and its mixed forms, improving
`cutFold_succ_of_sub` from `k + 1` to `k`); the `Q`-tail closure is
kernel-checked independent of the row data (`es_no_q_closure`,
`es_no_left_closure`) and the canonical route through the cut on `a` is pinned
at exactly `k + 1` (`scrk_cut_route_eq_of_rank_succ`), so the essential shape's
fold is a pure tail-discipline question outside the constructed sub-shapes, with
no counterexample and no construction known.

## Build order

1. §0's `cutFold_mono`, `mem_cons_iff_of_mem`, `mem_cons_cons_iff_of_mem`, then
   `cutFold_of_mem_left`.
2. §1's `scrk_cut_route_eq_of_rank_succ`.
3. §2's `foldLeft_of_sImpL_root`, `foldRight_of_sImpL_root`, the three
   combined folds, `q_closure_of_mem_sub`, and the three `_of_mem_sub`
   corollaries.
4. §2b's `CutFoldObligation`, `EssentialCutFold`,
   `cutFoldObligation_iff_essential`.
5. §3's instance, in the order `esΔ`, `esQ`, `esL`, `esR1`, `esR2`, the
   `SatCl`/`NoCopy` facts, `es_satClS`, the rank facts, `es_essential`,
   `es_c_not_sub_a`, `es_no_left_closure`, `es_no_q_closure`, `es_route_rank`,
   `es_cutFold`, and the assembly `es_instance`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLCutEssential

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInnermost
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCutResidual
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLCutFold
open Scripture.Vedic.GbMDLCutRoot

/-! ## 0. The contraction sub-shape -/

/-- `CutFold` is monotone in the rank bound (an upper bound). -/
theorem cutFold_mono {S : List Formula} {k : Nat} {Γ Δ : List Formula} {c : Formula}
    (H : CutFold S k Γ Δ c) : CutFold S (k + 1) Γ Δ c := by
  obtain ⟨U1, U2, h1, h2, hc1, hc2, hcl, hn1, hn2⟩ := H
  exact ⟨U1, U2, by omega, by omega, hc1, hc2, hcl, hn1, hn2⟩

/-- Membership agreement between `a :: Γ` and `Γ` when `a ∈ Γ`. -/
theorem mem_cons_iff_of_mem {a : Formula} {Γ : List Formula} (hmem : a ∈ Γ) :
    ∀ z, z ∈ a :: Γ ↔ z ∈ Γ := by
  intro z
  constructor
  · intro hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hmem
    · exact hz
  · intro hz
    exact List.mem_cons_of_mem a hz

/-- Membership agreement between `c :: a :: Γ` and `c :: Γ` when `a ∈ Γ`. -/
theorem mem_cons_cons_iff_of_mem {a c : Formula} {Γ : List Formula} (hmem : a ∈ Γ) :
    ∀ z, z ∈ c :: a :: Γ ↔ z ∈ c :: Γ := by
  intro z
  constructor
  · intro hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_of_mem c hmem
      · exact List.mem_cons_of_mem c hz
  · intro hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem c (List.mem_cons_of_mem a hz)

/-- **The `Cut`-root fold at rank `k` when `a ∈ Γ`.**  The cut formula already
belongs to the shared left context, so the two contexts `a :: Γ` and `Γ` are
membership-equal (and so are `c :: a :: Γ` and `c :: Γ`): both fold premises are
congruences of `R1`/`R2`, at the same cut rank, carrying the same closure.  This
is the contraction sub-shape of the essential case, and it needs no hypothesis on
`Uses`. -/
theorem cutFold_of_mem_left {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k) (hmem : a ∈ Γ) :
    CutFold S k Γ Δ c := by
  obtain ⟨-, hclR1, hclR2, -, hnR1, hnR2, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hR1k : scrk R1 ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  have hR2k : scrk R2 ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  have hΓ : ∀ z, z ∈ a :: Γ ↔ z ∈ Γ := mem_cons_iff_of_mem hmem
  have hΓc : ∀ z, z ∈ c :: a :: Γ ↔ z ∈ c :: Γ := mem_cons_cons_iff_of_mem hmem
  refine ⟨SDer.congr R1 hΓ (fun _ => Iff.rfl),
    SDer.congr R2 hΓc (fun _ => Iff.rfl), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scrk_congr R1 hΓ (fun _ => Iff.rfl)]
    exact hR1k
  · rw [scrk_congr R2 hΓc (fun _ => Iff.rfl)]
    exact hR2k
  · exact (satCl_congr_iff R1 hΓ (fun _ => Iff.rfl)).mpr hclR1
  · exact (satCl_congr_iff R2 hΓc (fun _ => Iff.rfl)).mpr hclR2
  · intro b hb
    exact ⟨(noCopy_congr_iff R1 hΓ (fun _ => Iff.rfl)).mpr (hsubC b hb).1,
      (noCopy_congr_iff R2 hΓc (fun _ => Iff.rfl)).mpr (hsubC b hb).2⟩
  · exact (noCopyAll_congr_iff R1 hΓ (fun _ => Iff.rfl)).mpr hnR1
  · exact (noCopyAll_congr_iff R2 hΓc (fun _ => Iff.rfl)).mpr hnR2

/-! ## 1. The rank-`k+1` route cannot be weakened down -/

/-- **The canonical route has cut rank exactly `k + 1`.**  Every weakening of a
cut on `a` of rank `k + 1` between premises of cut rank `≤ k` has cut rank
exactly `k + 1`: the rank excess is *created* by the cut on `a`, not by the
conclusion contexts, so no transport of that derivation can be a rank-`k` fold
premise.  (The `escapeCut_scrk_eq` pattern, at the `Cut`-root fold's two
canonical premises.) -/
theorem scrk_cut_route_eq_of_rank_succ {k : Nat} {Γ Δ Γ' Δ' : List Formula}
    {a : Formula} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hu : scrk u ≤ k) (hv : scrk v ≤ k) (hr : rank a = k + 1)
    (hΓ : ∀ z ∈ Γ, z ∈ Γ') (hΔ : ∀ z ∈ Δ, z ∈ Δ') :
    scrk (SDer.mono (SDer.sCut rfl u v) hΓ hΔ) = k + 1 := by
  rw [scrk_mono, scrk_sCut]
  omega

/-! ## 2. The rank-`k` principal reduction at the `→L` root -/

/-- **The fold's first premise at rank `k` in the `→L`-root shape.**  The outer
left premise is `→R` at `a = x → y` with premise `Q`, and the inner left premise
is `→L` at the same `a` with tail `Γ₁` and premises `A`, `B`.  The canonical cut
on `a` costs `k + 1` (§1); the principal reduction instead cuts on `x` and `y`,
whose ranks are `≤ k`:

`U1 = cut (A widened to Γ) (cut (Q widened to x :: Γ ⊢ y :: c :: Δ)
                               (B widened to y :: x :: Γ ⊢ c :: Δ))`

on `x` (outer) and `y` (inner).  The construction consumes exactly the tail
closure of `Q` for `sub c` (`∀ b ∈ sub c, NoCopy b Q`), not the full left
closure of the outer premise; everything else (including the `sub x`/`sub y`
closure the retained cuts need) is read off `SatClS` at the row through
`sub x, sub y ⊆ sub a`. -/
theorem foldLeft_of_sImpL_root {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1 := by
  subst ha
  obtain ⟨hclL, hclR1, -, hnL, hnR1, -, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hQk : scrk Q ≤ k := by simpa using hL
  have hR1k : scrk (SDer.sImpL hm₁ hsub₁ A B) ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  have hAk : scrk A ≤ k := by
    have h := hR1k
    rw [scrk_sImpL] at h
    omega
  have hBk : scrk B ≤ k := by
    have h := hR1k
    rw [scrk_sImpL] at h
    omega
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ rfl hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ rfl hrank
  have hncLa : NoCopy (Formula.imp x y) (SDer.sImpR hm hsub Q) :=
    (hsubA _ (self_mem_sub _)).1
  have hncR1a : NoCopy (Formula.imp x y) (SDer.sImpL hm₁ hsub₁ A B) :=
    (hsubA _ (self_mem_sub _)).2.1
  obtain ⟨hnaΔ₁, -⟩ := (noCopy_sImpR_iff (a := Formula.imp x y)).mp hncLa
  obtain ⟨hnaΓ₁, -, -⟩ := (noCopy_sImpL_iff (a := Formula.imp x y)).mp hncR1a
  have hsubΔ : ∀ z ∈ Δ₁, z ∈ c :: Δ := by
    intro z hz
    rcases List.mem_cons.mp (hsub z hz) with heq | hz'
    · exact absurd (heq.symm ▸ hz) hnaΔ₁
    · exact List.mem_cons_of_mem c hz'
  have hsubΓ : ∀ z ∈ Γ₁, z ∈ Γ := by
    intro z hz
    rcases List.mem_cons.mp (hsub₁ z hz) with heq | hz'
    · exact absurd (heq.symm ▸ hz) hnaΓ₁
    · exact hz'
  have hΔ' : ∀ z ∈ y :: Δ₁, z ∈ y :: c :: Δ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (hsubΔ z hz)
  have hBΓ : ∀ z ∈ y :: Γ₁, z ∈ y :: x :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (List.mem_cons_of_mem x (hsubΓ z hz))
  let u : SDer true (x :: Γ) (y :: c :: Δ) :=
    SDer.mono Q (fun v hv => hv) hΔ'
  let B' : SDer true (y :: x :: Γ) (c :: Δ) :=
    SDer.mono B hBΓ (fun v hv => hv)
  let W : SDer true (x :: Γ) (c :: Δ) := SDer.sCut rfl u B'
  let A'' : SDer true Γ (x :: c :: Δ) := SDer.mono A hsubΓ (fun v hv => hv)
  let U1 : SDer true Γ (c :: Δ) := SDer.sCut rfl A'' W
  have hWk : scrk W ≤ k := by
    have h : scrk W = max (max (scrk Q) (scrk B)) (rank y) := by
      simp only [W, u, B', scrk_sCut, scrk_mono]
    omega
  have hU1k : scrk U1 ≤ k := by
    have h : scrk U1 = max (max (scrk A) (scrk W)) (rank x) := by
      simp only [U1, A'', scrk_sCut, scrk_mono]
    omega
  refine ⟨U1, hU1k, ?_, ?_, ?_⟩
  · refine (satCl_cut rfl A'' W).mpr ⟨?_, ?_, ?_⟩
    · intro b hb
      have hbA : b ∈ sub (Formula.imp x y) := sub_imp_left hb
      have hsubb := hsubA b hbA
      have hncR1b : NoCopy b (SDer.sImpL hm₁ hsub₁ A B) := hsubb.2.1
      have hncA : NoCopy b A := ((noCopy_sImpL_iff (a := b)).mp hncR1b).2.1
      have hncB : NoCopy b B := ((noCopy_sImpL_iff (a := b)).mp hncR1b).2.2
      have hncQ : NoCopy b Q := ((noCopy_sImpR_iff (a := b)).mp hsubb.1).2
      exact ⟨(noCopy_mono_iff A hsubΓ (fun v hv => hv)).mpr hncA,
        (noCopy_sCut_iff rfl u B').mpr
          ⟨(noCopy_mono_iff Q (fun v hv => hv) hΔ').mpr hncQ,
            (noCopy_mono_iff B hBΓ (fun v hv => hv)).mpr hncB⟩⟩
    · exact (satCl_mono_iff A hsubΓ (fun v hv => hv)).mpr
        ((satCl_sImpL).mp hclR1).1
    · refine (satCl_cut rfl u B').mpr ⟨?_, ?_, ?_⟩
      · intro b hb
        have hbA : b ∈ sub (Formula.imp x y) := sub_imp_right hb
        have hsubb := hsubA b hbA
        have hncR1b : NoCopy b (SDer.sImpL hm₁ hsub₁ A B) := hsubb.2.1
        have hncB : NoCopy b B := ((noCopy_sImpL_iff (a := b)).mp hncR1b).2.2
        have hncQ : NoCopy b Q := ((noCopy_sImpR_iff (a := b)).mp hsubb.1).2
        exact ⟨(noCopy_mono_iff Q (fun v hv => hv) hΔ').mpr hncQ,
          (noCopy_mono_iff B hBΓ (fun v hv => hv)).mpr hncB⟩
      · exact (satCl_mono_iff Q (fun v hv => hv) hΔ').mpr ((satCl_sImpR).mp hclL)
      · exact (satCl_mono_iff B hBΓ (fun v hv => hv)).mpr
          ((satCl_sImpL).mp hclR1).2
  · intro b hb
    have hsubb := hsubC b hb
    have hncR1b : NoCopy b (SDer.sImpL hm₁ hsub₁ A B) := hsubb.1
    have hncA : NoCopy b A := ((noCopy_sImpL_iff (a := b)).mp hncR1b).2.1
    have hncB : NoCopy b B := ((noCopy_sImpL_iff (a := b)).mp hncR1b).2.2
    exact (noCopy_sCut_iff rfl A'' W).mpr
      ⟨(noCopy_mono_iff A hsubΓ (fun v hv => hv)).mpr hncA,
        (noCopy_sCut_iff rfl u B').mpr
          ⟨(noCopy_mono_iff Q (fun v hv => hv) hΔ').mpr (hq b hb),
            (noCopy_mono_iff B hBΓ (fun v hv => hv)).mpr hncB⟩⟩
  · refine (noCopyAll_cut_iff rfl A'' W).mpr ⟨?_, ?_⟩
    · intro z hz
      exact (noCopy_mono_iff A hsubΓ (fun v hv => hv)).mpr
        (((noCopy_sImpL_iff (a := z)).mp (hnR1 z hz)).2.1)
    · refine (noCopyAll_cut_iff rfl u B').mpr ⟨?_, ?_⟩
      · intro z hz
        exact (noCopy_mono_iff Q (fun v hv => hv) hΔ').mpr
          (((noCopy_sImpR_iff (a := z)).mp (hnL z hz)).2)
      · intro z hz
        exact (noCopy_mono_iff B hBΓ (fun v hv => hv)).mpr
          (((noCopy_sImpL_iff (a := z)).mp (hnR1 z hz)).2.2)

/-- **The fold's second premise at rank `k` in the `→L`-root shape (right
premise).**  Dual to `foldLeft_of_sImpL_root`: the inner right premise is `→L`
at `a = x → y`, with premises `A2 : Γ₂ ⊢ x :: Δ` and `B2 : y :: Γ₂ ⊢ Δ`; the
target is `c :: Γ ⊢ Δ`.  The construction cuts `A2` (widened to `c :: Γ`) with
the cut of `Q` and `B2` on `x` then `y`, both subformula cuts of rank `≤ k`.  It
consumes the same tail closure of `Q`. -/
theorem foldRight_of_sImpL_root {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2 := by
  subst ha
  obtain ⟨hclL, -, hclR2, hnL, -, hnR2, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hQk : scrk Q ≤ k := by simpa using hL
  have hR2k : scrk (SDer.sImpL hm₂ hsub₂ A2 B2) ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  have hA2k : scrk A2 ≤ k := by
    have h := hR2k
    rw [scrk_sImpL] at h
    omega
  have hB2k : scrk B2 ≤ k := by
    have h := hR2k
    rw [scrk_sImpL] at h
    omega
  have hx : rank x ≤ k := rank_left_le_of_rank_imp_succ rfl hrank
  have hy : rank y ≤ k := rank_right_le_of_rank_imp_succ rfl hrank
  have hncLa : NoCopy (Formula.imp x y) (SDer.sImpR hm hsub Q) :=
    (hsubA _ (self_mem_sub _)).1
  have hncR2a : NoCopy (Formula.imp x y) (SDer.sImpL hm₂ hsub₂ A2 B2) :=
    (hsubA _ (self_mem_sub _)).2.2
  obtain ⟨hnaΔ₁, -⟩ := (noCopy_sImpR_iff (a := Formula.imp x y)).mp hncLa
  obtain ⟨hnaΓ₂, -, -⟩ := (noCopy_sImpL_iff (a := Formula.imp x y)).mp hncR2a
  have hsubΔ : ∀ z ∈ Δ₁, z ∈ Δ := by
    intro z hz
    rcases List.mem_cons.mp (hsub z hz) with heq | hz'
    · exact absurd (heq.symm ▸ hz) hnaΔ₁
    · exact hz'
  have hsubΓ₂ : ∀ z ∈ Γ₂, z ∈ c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp (hsub₂ z hz) with heq | hz'
    · exact heq.symm ▸ (List.mem_cons_self : c ∈ c :: Γ)
    · rcases List.mem_cons.mp hz' with heq | hz''
      · exact absurd (heq.symm ▸ hz) hnaΓ₂
      · exact List.mem_cons_of_mem c hz''
  have hΔ' : ∀ z ∈ y :: Δ₁, z ∈ y :: Δ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (hsubΔ z hz)
  have hQΓ : ∀ z ∈ x :: Γ, z ∈ x :: c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem x (List.mem_cons_of_mem c hz)
  have hBΓ : ∀ z ∈ y :: Γ₂, z ∈ y :: x :: c :: Γ := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y
        (List.mem_cons_of_mem x (hsubΓ₂ z hz))
  let u : SDer true (x :: c :: Γ) (y :: Δ) :=
    SDer.mono Q hQΓ hΔ'
  let B2' : SDer true (y :: x :: c :: Γ) Δ :=
    SDer.mono B2 hBΓ (fun v hv => hv)
  let W : SDer true (x :: c :: Γ) Δ := SDer.sCut rfl u B2'
  let A2' : SDer true (c :: Γ) (x :: Δ) :=
    SDer.mono A2 hsubΓ₂ (fun v hv => hv)
  let U2 : SDer true (c :: Γ) Δ := SDer.sCut rfl A2' W
  have hWk : scrk W ≤ k := by
    have h : scrk W = max (max (scrk Q) (scrk B2)) (rank y) := by
      simp only [W, u, B2', scrk_sCut, scrk_mono]
    omega
  have hU2k : scrk U2 ≤ k := by
    have h : scrk U2 = max (max (scrk A2) (scrk W)) (rank x) := by
      simp only [U2, A2', scrk_sCut, scrk_mono]
    omega
  refine ⟨U2, hU2k, ?_, ?_, ?_⟩
  · refine (satCl_cut rfl A2' W).mpr ⟨?_, ?_, ?_⟩
    · intro b hb
      have hbA : b ∈ sub (Formula.imp x y) := sub_imp_left hb
      have hsubb := hsubA b hbA
      have hncR2b : NoCopy b (SDer.sImpL hm₂ hsub₂ A2 B2) := hsubb.2.2
      have hncA2 : NoCopy b A2 := ((noCopy_sImpL_iff (a := b)).mp hncR2b).2.1
      have hncB2 : NoCopy b B2 := ((noCopy_sImpL_iff (a := b)).mp hncR2b).2.2
      have hncQ : NoCopy b Q := ((noCopy_sImpR_iff (a := b)).mp hsubb.1).2
      exact ⟨(noCopy_mono_iff A2 hsubΓ₂ (fun v hv => hv)).mpr hncA2,
        (noCopy_sCut_iff rfl u B2').mpr
          ⟨(noCopy_mono_iff Q hQΓ hΔ').mpr hncQ,
            (noCopy_mono_iff B2 hBΓ (fun v hv => hv)).mpr hncB2⟩⟩
    · exact (satCl_mono_iff A2 hsubΓ₂ (fun v hv => hv)).mpr
        ((satCl_sImpL).mp hclR2).1
    · refine (satCl_cut rfl u B2').mpr ⟨?_, ?_, ?_⟩
      · intro b hb
        have hbA : b ∈ sub (Formula.imp x y) := sub_imp_right hb
        have hsubb := hsubA b hbA
        have hncR2b : NoCopy b (SDer.sImpL hm₂ hsub₂ A2 B2) := hsubb.2.2
        have hncB2 : NoCopy b B2 := ((noCopy_sImpL_iff (a := b)).mp hncR2b).2.2
        have hncQ : NoCopy b Q := ((noCopy_sImpR_iff (a := b)).mp hsubb.1).2
        exact ⟨(noCopy_mono_iff Q hQΓ hΔ').mpr hncQ,
          (noCopy_mono_iff B2 hBΓ (fun v hv => hv)).mpr hncB2⟩
      · exact (satCl_mono_iff Q hQΓ hΔ').mpr ((satCl_sImpR).mp hclL)
      · exact (satCl_mono_iff B2 hBΓ (fun v hv => hv)).mpr
          ((satCl_sImpL).mp hclR2).2
  · intro b hb
    have hsubb := hsubC b hb
    have hncR2b : NoCopy b (SDer.sImpL hm₂ hsub₂ A2 B2) := hsubb.2
    have hncA2 : NoCopy b A2 := ((noCopy_sImpL_iff (a := b)).mp hncR2b).2.1
    have hncB2 : NoCopy b B2 := ((noCopy_sImpL_iff (a := b)).mp hncR2b).2.2
    exact (noCopy_sCut_iff rfl A2' W).mpr
      ⟨(noCopy_mono_iff A2 hsubΓ₂ (fun v hv => hv)).mpr hncA2,
        (noCopy_sCut_iff rfl u B2').mpr
          ⟨(noCopy_mono_iff Q hQΓ hΔ').mpr (hq b hb),
            (noCopy_mono_iff B2 hBΓ (fun v hv => hv)).mpr hncB2⟩⟩
  · refine (noCopyAll_cut_iff rfl A2' W).mpr ⟨?_, ?_⟩
    · intro z hz
      exact (noCopy_mono_iff A2 hsubΓ₂ (fun v hv => hv)).mpr
        (((noCopy_sImpL_iff (a := z)).mp (hnR2 z hz)).2.1)
    · refine (noCopyAll_cut_iff rfl u B2').mpr ⟨?_, ?_⟩
      · intro z hz
        exact (noCopy_mono_iff Q hQΓ hΔ').mpr
          (((noCopy_sImpR_iff (a := z)).mp (hnL z hz)).2)
      · intro z hz
        exact (noCopy_mono_iff B2 hBΓ (fun v hv => hv)).mpr
          (((noCopy_sImpL_iff (a := z)).mp (hnR2 z hz)).2.2)

/-- **The fold at rank `k` when both inner premises are rooted at `→L` at the
cut formula.**  Both fold premises are the principal reductions of
`foldLeft_of_sImpL_root`/`foldRight_of_sImpL_root`; no rank step and no passive
hypothesis is needed — only the `→R`-premise tail closure for `sub c`. -/
theorem cutFold_of_both_sImpL_roots {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B)
      (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, NoCopy b Q) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, hna1⟩ :=
    foldLeft_of_sImpL_root ha hm hsub Q hm₁ hsub₁ A B
      (SDer.sImpL hm₂ hsub₂ A2 B2) hS hL hR hrank hq
  obtain ⟨U2, h2, hc2, hn2, hna2⟩ :=
    foldRight_of_sImpL_root ha hm hsub Q (SDer.sImpL hm₁ hsub₁ A B) hm₂ hsub₂
      A2 B2 hS hL hR hrank hq
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, hna1, hna2⟩

/-- **The fold at rank `k` when the inner left premise is rooted at `→L` at the
cut formula and the inner right premise is passive.**  The first premise is the
principal reduction; the second is the erasure of `GbMDLCutRoot`, at the same
rank. -/
theorem cutFold_of_left_sImpL_root_of_notUses_right {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, NoCopy b Q)
    (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, h1, hc1, hn1, hna1⟩ :=
    foldLeft_of_sImpL_root ha hm hsub Q hm₁ hsub₁ A B R2 hS hL hR hrank hq
  obtain ⟨U2, h2, hc2, hn2, hna2⟩ := foldRight_of_passive hS hR hnot
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, hna1, hna2⟩

/-- **The dual fold at rank `k`**: inner right premise rooted at `→L` at the cut
formula, inner left premise passive. -/
theorem cutFold_of_right_sImpL_root_of_notUses_left {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hq : ∀ b ∈ sub c, NoCopy b Q)
    (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c := by
  obtain ⟨U2, h2, hc2, hn2, hna2⟩ :=
    foldRight_of_sImpL_root ha hm hsub Q R1 hm₂ hsub₂ A2 B2 hS hL hR hrank hq
  obtain ⟨U1, h1, hc1, hn1, hna1⟩ := foldLeft_of_passive hS hR hnot
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, hna1, hna2⟩

/-- **The `Q`-tail closure follows from `c ∈ sub a`.**  When `c` is a
subformula of the cut formula, the row's own subformula closure
(`NoCopy b L` for every `b ∈ sub a`) contains the tail closure of `Q` that the
principal reductions of §2 consume: `NoCopy b L` unfolds to
`b ∉ Δ₁ ∧ NoCopy b Q`.  So the `→L`-root theorems apply at rank `k` without any
extra hypothesis in this case. -/
theorem q_closure_of_mem_sub {S : List Formula} {Γ Δ Δ₁ : List Formula}
    {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 R2)))
    (hc : c ∈ sub a) : ∀ b ∈ sub c, NoCopy b Q := by
  subst ha
  obtain ⟨-, -, -, -, -, -, hsubA, -⟩ := cutRoot_invariants hS
  intro b hb
  have hbA : b ∈ sub (Formula.imp x y) :=
    sub_subset_of_mem_sub (Formula.imp x y) c hc b hb
  exact ((noCopy_sImpR_iff (a := b)).mp (hsubA b hbA).1).2

/-- **Both inner premises rooted at `→L` at `a`, with `c ∈ sub a`**: the fold at
rank `k` *unconditionally* (the rank-`k` counterpart of
`GbMDLCutRoot.cutFold_succ_of_sub`, which stops at `k + 1` without the `→L`-root
shape). -/
theorem cutFold_of_both_sImpL_roots_of_mem_sub {S : List Formula} {k : Nat}
    {Γ Δ Δ₁ Γ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B)
      (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1)
    (hc : c ∈ sub a) :
    CutFold S k Γ Δ c :=
  cutFold_of_both_sImpL_roots ha hm hsub Q hm₁ hsub₁ A B hm₂ hsub₂ A2 B2
    hS hL hR hrank (q_closure_of_mem_sub ha hm hsub Q
      (SDer.sImpL hm₁ hsub₁ A B) (SDer.sImpL hm₂ hsub₂ A2 B2) hS hc)

/-- **Inner left premise at `→L`, inner right passive, with `c ∈ sub a`**: the
fold at rank `k` with no extra tail hypothesis. -/
theorem cutFold_of_left_sImpL_root_of_mem_sub_of_notUses_right {S : List Formula}
    {k : Nat} {Γ Δ Δ₁ Γ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm₁ : Formula.imp x y ∈ a :: Γ) (hsub₁ : ∀ z ∈ Γ₁, z ∈ a :: Γ)
    (A : SDer true Γ₁ (x :: c :: Δ)) (B : SDer true (y :: Γ₁) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2)))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl (SDer.sImpL hm₁ hsub₁ A B) R2) ≤ k)
    (hrank : rank a = k + 1) (hc : c ∈ sub a) (hnot : ¬ Uses a R2) :
    CutFold S k Γ Δ c :=
  cutFold_of_left_sImpL_root_of_notUses_right ha hm hsub Q hm₁ hsub₁ A B R2
    hS hL hR hrank
    (q_closure_of_mem_sub ha hm hsub Q (SDer.sImpL hm₁ hsub₁ A B) R2 hS hc) hnot

/-- **Inner right premise at `→L`, inner left passive, with `c ∈ sub a`**: the
dual fold at rank `k` with no extra tail hypothesis. -/
theorem cutFold_of_right_sImpL_root_of_mem_sub_of_notUses_left {S : List Formula}
    {k : Nat} {Γ Δ Δ₁ Γ₂ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ))
    (hm₂ : Formula.imp x y ∈ c :: a :: Γ) (hsub₂ : ∀ z ∈ Γ₂, z ∈ c :: a :: Γ)
    (A2 : SDer true Γ₂ (x :: Δ)) (B2 : SDer true (y :: Γ₂) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sImpR hm hsub Q)
      (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2))))
    (hL : scrk (SDer.sImpR hm hsub Q) ≤ k)
    (hR : scrk (SDer.sCut rfl R1 (SDer.sImpL hm₂ hsub₂ A2 B2)) ≤ k)
    (hrank : rank a = k + 1) (hc : c ∈ sub a) (hnot : ¬ Uses a R1) :
    CutFold S k Γ Δ c :=
  cutFold_of_right_sImpL_root_of_notUses_left ha hm hsub Q R1 hm₂ hsub₂ A2 B2
    hS hL hR hrank
    (q_closure_of_mem_sub ha hm hsub Q R1 (SDer.sImpL hm₂ hsub₂ A2 B2) hS hc) hnot

/-! ## 2b. The `Cut`-root obligation is exactly its essential restriction -/

/-- The `Cut`-root fold obligation of `GbMDLCutFold.ResidualFolds`, restated as
a named `Prop`: at every row instance whose right premise is a cut, the fold at
the row's rank. -/
def CutFoldObligation : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sCut rfl R1 R2)) →
    scrk (SDer.sCut rfl R1 R2) ≤ k →
    CutFold S k Γ Δ c

/-- The same obligation restricted to the **essential shape**: only instances
where the inner cut essentially uses the cut formula `a` have to be decided. -/
def EssentialCutFold : Prop :=
  ∀ (S : List Formula) (k : Nat) {Γ Δ Δ₁ : List Formula} {a x y c : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (R1 : SDer true (a :: Γ) (c :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sCut rfl R1 R2)) →
    scrk (SDer.sCut rfl R1 R2) ≤ k →
    Uses a R1 ∨ Uses a R2 →
    CutFold S k Γ Δ c

/-- **The passive part is a theorem, so the essential shape is the exact
residual.**  The full `Cut`-root obligation follows from its restriction to
`Uses a R1 ∨ Uses a R2`, because the complementary shape is
`GbMDLCutRoot.cutFold_of_passive` at the same rank.  Conversely the restriction
is immediate.  This is `GbMDLCutRoot.cutFold_or_essential` at the obligation
level: no rank step remains on the passive side. -/
theorem cutFoldObligation_iff_essential :
    CutFoldObligation ↔ EssentialCutFold := by
  constructor
  · intro H S k Γ Δ Δ₁ a x y c ha hm hsub Q R1 R2 hS hR _
    exact H S k (Γ := Γ) (Δ := Δ) (Δ₁ := Δ₁) (a := a) (x := x) (y := y) (c := c)
      ha hm hsub Q R1 R2 hS hR
  · intro H S k Γ Δ Δ₁ a x y c ha hm hsub Q R1 R2 hS hR
    by_cases hpass : Uses a (SDer.sCut rfl R1 R2)
    · exact H S k (Γ := Γ) (Δ := Δ) (Δ₁ := Δ₁) (a := a) (x := x) (y := y) (c := c)
        ha hm hsub Q R1 R2 hS hR hpass
    · exact cutFold_of_passive hS hR hpass

/-! ## 3. The inhabited essential instance

`Γ = []`, `Δ = [a, P, atom 5]` with `a = (atom 2 → atom 3) → atom 0` and
`P = atom 2 → atom 2`, `c = atom 5`.  The outer left premise is `→R` at `a`
over `Q`: the `→R` node's own explicit tail is `[P, atom 5]` and `Q`'s explicit
tail is `[atom 5]`, so `atom 5 ∈ sub c` occurs in both, and both the left
closure and the `Q`-tail closure fail.  The inner left premise is `→L` at `a`,
so `a` is used essentially (`UsesRoot a R1`), and `c = atom 5 ∉ sub a`.  The
inner right premise is passive in `a`.  The full row data holds, the canonical cut route has
cut rank exactly `k + 1 = 2`, and the fold nevertheless holds at the row's rank
`k = 1` by explicit closed premises.  This is the kernel-checked statement that
essentiality does not determine the tail closure — and that the shape is not
refuted. -/

/-- The instance's left context. -/
abbrev esΓ : List Formula := []

/-- The instance's inner cut formula. -/
abbrev esC : Formula := Formula.atom 5

/-- The instance's outer cut formula `(atom 2 → atom 3) → atom 0`. -/
abbrev esA : Formula := Formula.imp (Formula.imp (Formula.atom 2) (Formula.atom 3))
  (Formula.atom 0)

/-- The auxiliary implication `atom 2 → atom 2`, used to re-fire `→R` in the
premises and as the passive principal of the inner right premise. -/
abbrev esP : Formula := Formula.imp (Formula.atom 2) (Formula.atom 2)

/-- The instance's right context. -/
abbrev esΔ : List Formula := [esA, esP, Formula.atom 5]

/-- The outer `→R` premise's explicit tail: it contains `atom 5 ∈ sub c`, which
is the failure of the left closure. -/
abbrev esΔ₁ : List Formula := [esP, Formula.atom 5]

/-- A leaf `atom 2 ⊢ atom 2`. -/
abbrev esLeaf2 : SDer true [Formula.atom 2] (Formula.atom 2 :: []) :=
  SDer.ax (p := 2) (by simp) (by simp)

/-- A leaf `atom 2, atom 3 ⊢ atom 2`. -/
abbrev esLeaf23 : SDer true [Formula.atom 2, Formula.atom 3] (Formula.atom 2 :: []) :=
  SDer.ax (p := 2) (by simp) (by simp)

/-- A leaf `(atom 2 → atom 3), atom 0 ⊢ atom 0`. -/
abbrev esLeaf30 : SDer true
    [Formula.imp (Formula.atom 2) (Formula.atom 3), Formula.atom 0]
    (Formula.atom 0 :: []) :=
  SDer.ax (p := 0) (by simp) (by simp)

/-- A leaf `atom 2, atom 5, a ⊢ atom 2`. -/
abbrev esLeaf2R : SDer true (Formula.atom 2 :: esC :: esA :: esΓ) (Formula.atom 2 :: []) :=
  SDer.ax (p := 2) (by simp [esC, esA]) (by simp)

/-- A leaf `atom 2, x ⊢ atom 2, atom 5`. -/
abbrev esLeaf25 : SDer true
    [Formula.atom 2, Formula.imp (Formula.atom 2) (Formula.atom 3)]
    (Formula.atom 2 :: [Formula.atom 5]) :=
  SDer.ax (p := 2) (by simp) (by simp)

/-- The `→R` premise `Q : x :: Γ ⊢ y :: Δ₁`, re-fired at `esP` with the explicit
tail `[atom 5]`: this makes `atom 5 ∈ sub c` occur in an explicit tail of `Q` as
well, so the `Q`-tail closure of §2 fails at this instance too. -/
abbrev esQ : SDer true [Formula.imp (Formula.atom 2) (Formula.atom 3)]
    (Formula.atom 0 :: esΔ₁) :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2)
    (Γ := [Formula.imp (Formula.atom 2) (Formula.atom 3)])
    (Δ := Formula.atom 0 :: esΔ₁) (Δ₁ := [Formula.atom 5])
    (by simp [esP, esΔ₁]) (by simp [esΔ₁]) esLeaf25

/-- The inner `→L` premise's first premise: `[] ⊢ x :: atom 5 :: Δ`, re-firing
`→R` at `esP`. -/
abbrev esR1Q1 : SDer true [] (Formula.imp (Formula.atom 2) (Formula.atom 3) :: esC :: esΔ) :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2) (Γ := [])
    (Δ := Formula.imp (Formula.atom 2) (Formula.atom 3) :: esC :: esΔ) (Δ₁ := [])
    (by simp [esP, esC, esΔ]) (by simp) esLeaf2

/-- The row's left premise: `→R` at `esA` over `Q` with tail `[P, atom 5]`. -/
abbrev esL : SDer true esΓ (esA :: esΔ) :=
  SDer.sImpR (x := Formula.imp (Formula.atom 2) (Formula.atom 3)) (y := Formula.atom 0)
    (Γ := esΓ) (Δ := esA :: esΔ) (Δ₁ := esΔ₁)
    (by simp [esA, esΔ]) (by simp [esA, esΔ, esΔ₁, esP]) esQ

/-- The `→L` premise's second premise: `atom 0 ⊢ atom 5 :: Δ`, re-firing
`→R` at `esA`. -/
abbrev esR1Q2 : SDer true [Formula.atom 0] (esC :: esΔ) :=
  SDer.sImpR (x := Formula.imp (Formula.atom 2) (Formula.atom 3)) (y := Formula.atom 0)
    (Γ := [Formula.atom 0]) (Δ := esC :: esΔ) (Δ₁ := [])
    (by simp [esA, esC, esΔ]) (by simp) esLeaf30

/-- The inner cut's left premise: `→L` at `esA`, premises over the empty tail. -/
abbrev esR1 : SDer true (esA :: esΓ) (esC :: esΔ) :=
  SDer.sImpL (x := Formula.imp (Formula.atom 2) (Formula.atom 3)) (y := Formula.atom 0)
    (Γ := esA :: esΓ) (Δ := esC :: esΔ) (Γ₁ := [])
    (by simp [esA]) (by simp) esR1Q1 esR1Q2

/-- The inner cut's right premise: passive in `esA`, `→R` at `esP`. -/
abbrev esR2 : SDer true (esC :: esA :: esΓ) esΔ :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2) (Γ := esC :: esA :: esΓ)
    (Δ := esΔ) (Δ₁ := [])
    (by simp [esP, esΔ]) (by simp) esLeaf2R

/-- The inner cut. -/
abbrev esR : SDer true (esA :: esΓ) esΔ := SDer.sCut rfl esR1 esR2

/-- The row's cut node. -/
abbrev esCut : SDer true esΓ esΔ := SDer.sCut rfl esL esR

/-! ### The instance's invariant and closures -/

theorem es_satClL : SatCl esL := by
  simp [SatCl, esL, esQ, esLeaf25]

theorem es_satClR1 : SatCl esR1 := by
  simp [SatCl, esR1, esR1Q1, esR1Q2, esLeaf2, esLeaf30, esP, esA, esC, esΔ, esΔ₁]

theorem es_satClR2 : SatCl esR2 := by
  simp [SatCl, esR2, esLeaf2R]

theorem es_nc_L_of_subA : ∀ b ∈ sub esA, NoCopy b esL := by
  intro b hb
  have hb' : b = esA ∨ b = Formula.imp (Formula.atom 2) (Formula.atom 3) ∨
      b = Formula.atom 2 ∨ b = Formula.atom 3 ∨ b = Formula.atom 0 := by
    simpa [esA, sub] using hb
  rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, esL, esQ, esLeaf25, esP, esA, esC, esΔ₁]

theorem es_nc_R1_of_subA : ∀ b ∈ sub esA, NoCopy b esR1 := by
  intro b hb
  have hb' : b = esA ∨ b = Formula.imp (Formula.atom 2) (Formula.atom 3) ∨
      b = Formula.atom 2 ∨ b = Formula.atom 3 ∨ b = Formula.atom 0 := by
    simpa [esA, sub] using hb
  rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, esR1, esR1Q1, esR1Q2, esLeaf2, esLeaf30, esP, esA, esC, esΔ, esΔ₁]

theorem es_nc_R2_of_subA : ∀ b ∈ sub esA, NoCopy b esR2 := by
  intro b hb
  have hb' : b = esA ∨ b = Formula.imp (Formula.atom 2) (Formula.atom 3) ∨
      b = Formula.atom 2 ∨ b = Formula.atom 3 ∨ b = Formula.atom 0 := by
    simpa [esA, sub] using hb
  rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    simp [NoCopy, esR2, esLeaf2R]

theorem es_nc_R1_of_subC : ∀ b ∈ sub esC, NoCopy b esR1 := by
  intro b hb
  have hb' : b = Formula.atom 5 := by simpa [esC, sub] using hb
  subst hb'
  simp [NoCopy, esR1, esR1Q1, esR1Q2, esLeaf2, esLeaf30, esP, esA, esC, esΔ, esΔ₁]

theorem es_nc_R2_of_subC : ∀ b ∈ sub esC, NoCopy b esR2 := by
  intro b hb
  have hb' : b = Formula.atom 5 := by simpa [esC, sub] using hb
  subst hb'
  simp [NoCopy, esR2, esLeaf2R]

theorem es_satCl : SatCl esCut := by
  rw [esCut, satCl_cut]
  refine ⟨?_, es_satClL, ?_⟩
  · intro b hb
    exact ⟨es_nc_L_of_subA b hb,
      (noCopy_sCut_iff rfl esR1 esR2).mpr
        ⟨es_nc_R1_of_subA b hb, es_nc_R2_of_subA b hb⟩⟩
  · rw [esR, satCl_cut]
    exact ⟨fun b hb => ⟨es_nc_R1_of_subC b hb, es_nc_R2_of_subC b hb⟩,
      es_satClR1, es_satClR2⟩

theorem es_satClS : SatClS [] esCut :=
  ⟨es_satCl, fun z hz => by simp at hz⟩

/-! ### The instance's ranks -/

theorem es_scrk_L : scrk esL = 0 := by
  simp [esL, esQ, esLeaf25]

theorem es_scrk_R : scrk esR = 0 := by
  simp [esR, esR1, esR2, esR1Q1, esR1Q2, esLeaf2, esLeaf2R, esLeaf30, esC,
    rank_atom, scrk_sCut, scrk_sImpL, scrk_sImpR, scrk_ax]

theorem es_rank : rank esA = 1 + 1 := by
  simp [esA, rank_imp, rank_atom]

theorem es_essential : Uses esA esR1 := Or.inl rfl

theorem es_rootUse : UsesRoot esA esR1 := by
  simp [esR1, UsesRoot, esA]

theorem es_c_not_sub_a : esC ∉ sub esA := by
  simp [esC, esA, sub]

theorem es_no_left_closure : ¬ (∀ b ∈ sub esC, NoCopy b esL) := by
  intro h
  have hc := h esC (self_mem_sub esC)
  simp [NoCopy, esL, esQ, esLeaf25, esP, esA, esC, esΔ₁] at hc

theorem es_no_q_closure : ¬ (∀ b ∈ sub esC, NoCopy b esQ) := by
  intro h
  have hc := h esC (self_mem_sub esC)
  simp [NoCopy, esQ, esLeaf25, esP, esC, esΔ₁] at hc

theorem es_notUses_R2 : ¬ Uses esA esR2 := by
  simp [esR2, Uses, esLeaf2R, esP, esA]

/-! ### The canonical route and the fold at the row's rank -/

/-- The canonical first fold premise: `L` widened to `a :: c :: Δ`, cut with
`R1` on `a`. -/
abbrev esL1 : SDer true esΓ (esA :: esC :: esΔ) :=
  SDer.mono esL (fun v hv => hv) (fun v hv => by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem esA (List.mem_cons_of_mem esC hv))

theorem es_route_rank : scrk (SDer.sCut rfl esL1 esR1) = 1 + 1 := by
  rw [scrk_sCut]
  have h1 : scrk esL1 = 0 := by
    rw [esL1, scrk_mono]
    exact es_scrk_L
  have h2 : scrk esR1 = 0 := by
    simp [esR1, esR1Q1, esR1Q2, esR2, esLeaf2, esLeaf30, scrk_sImpL, scrk_sImpR,
      scrk_ax]
  rw [h1, h2, es_rank]
  simp

/-- A disciplined first fold premise at rank zero: `→R` at `P` over a leaf,
with the empty explicit tail. -/
abbrev esU1 : SDer true esΓ (esC :: esΔ) :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2) (Γ := esΓ)
    (Δ := esC :: esΔ) (Δ₁ := [])
    (by simp [esP, esC, esΔ]) (by simp) esLeaf2

/-- A disciplined second fold premise at rank zero: the initial sequent on
`atom 5`. -/
abbrev esU2 : SDer true (esC :: esΓ) esΔ :=
  SDer.ax (p := 5) (by simp [esC]) (by simp [esΔ])

theorem es_cutFold : CutFold [] 1 esΓ esΔ esC := by
  refine ⟨esU1, esU2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [esU1, scrk_sImpR]
    exact Nat.zero_le 1
  · rw [esU2, scrk_ax]
    exact Nat.zero_le 1
  · simp [SatCl, esU1, esLeaf2]
  · simp [SatCl, esU2]
  · intro b hb
    exact ⟨by simp [NoCopy, esU1, esLeaf2], by simp [NoCopy, esU2]⟩
  · intro z hz
    simp [NoCopy, esU1, esLeaf2]
  · intro z hz
    simp [NoCopy, esU2]

/-- **The inhabited essential instance, assembled and kernel-checked.**  The
row's `Cut`-root data holds (`SatClS`, both rank bounds, the rank equation), the
inner left premise uses `a` essentially at its root (`UsesRoot a R1`), the inner
cut formula is not a subformula of `a`, the left closure and the `Q`-tail closure
both fail, the canonical route has rank exactly `k + 1` — and the fold holds at
the row's rank `k = 1`.  So essentiality does not determine either closure, and
the essential shape is not refuted. -/
theorem es_instance :
    SatClS [] esCut ∧ scrk esL ≤ 1 ∧ scrk esR ≤ 1 ∧ rank esA = 1 + 1 ∧
      Uses esA esR1 ∧ UsesRoot esA esR1 ∧ esC ∉ sub esA ∧
      ¬ (∀ b ∈ sub esC, NoCopy b esL) ∧
      ¬ (∀ b ∈ sub esC, NoCopy b esQ) ∧ ¬ Uses esA esR2 ∧
      scrk (SDer.sCut rfl esL1 esR1) = 1 + 1 ∧
      CutFold [] 1 esΓ esΔ esC :=
  ⟨es_satClS, by rw [es_scrk_L]; omega, by rw [es_scrk_R]; omega, es_rank,
    es_essential, es_rootUse, es_c_not_sub_a, es_no_left_closure, es_no_q_closure,
    es_notUses_R2, es_route_rank, es_cutFold⟩

end Scripture.Vedic.GbMDLCutEssential
