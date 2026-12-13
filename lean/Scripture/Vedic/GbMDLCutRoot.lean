import Scripture.Vedic.GbMDLCutFold
import Scripture.Vedic.GbMDLCbB

/-!
# Layer 3 — GbMDL: the `Cut`-root fold at rank `k` — the passive closure, the
inner-equal closure, and the exact residual

`GbMDLCutFold` left the `Cut`-root fold `CutFold S k Γ Δ c` open at rank `k`,
with a rank-`k + 1` theorem modulo one ingredient (`∀ b ∈ sub c, NoCopy b L`) and
an inhabited instance where that ingredient fails.  This module closes the fold
at its **own** rank `k` in two shapes, proves that the ingredient is implied
whenever `c ∈ sub a`, and pins the exact residual of the fold.

## What is proved

### §1. Subformula arithmetic

* `sub_subset_of_mem_sub` — membership in a subformula closure is transitive:
  `c ∈ sub a` implies `sub c ⊆ sub a`.  This is the missing piece that turns the
  row's `SatClS` closure (taken over `sub a`) into the closure the fold needs
  (taken over `sub c`).

### §2. The invariant at the `Cut` root, unpacked once

* `cutRoot_invariants` — from `SatClS S (sCut L (sCut R1 R2))`: `SatCl` at all
  three premises, `NoCopyAll S` at all three, `NoCopy b` at `L`, `R1`, `R2` for
  every `b ∈ sub a`, and `NoCopy b` at `R1`, `R2` for every `b ∈ sub c` — the
  last group is the inner cut's *own* closure, and it is what makes the passive
  case below need no extra ingredient at all.

### §3. The passive shape closes at the row's own rank `k`

* `foldLeft_of_passive` — if `a` is **passive** in `R1 : a :: Γ ⊢ c :: Δ`
  (`¬ Uses a R1`), the erasure lemma of `GbMDLCbB` trims the cut formula out of
  `R1`'s left context *at the same cut rank*, keeping `SatCl` and every `NoCopy`
  obligation: the fold's first premise `Γ ⊢ c :: Δ` exists at rank `≤ k` with the
  full closure of `sub c`.
* `foldRight_of_passive` — the same for `R2 : c :: a :: Γ ⊢ Δ`, giving
  `c :: Γ ⊢ Δ`.
* `cutFold_of_passive` — **the `Cut`-root fold holds at rank `k` whenever the
  inner cut's premises do not essentially use the cut formula.**  No hypothesis
  beyond the row's `SatClS`, the rank bound `scrk (sCut R1 R2) ≤ k`, and
  `¬ Uses a (sCut R1 R2)`.
* `cutFold_or_essential` — the exact dichotomy: at the `Cut` root the fold at
  rank `k` holds, or the inner cut essentially uses `a`.  So the residual of the
  fold is *not* a rank step: it is the essential use of `a` inside the inner cut.

### §4. The inner-equal shape closes at rank `k`

* `cutFold_of_inner_eq` — if the inner cut formula *is* the outer one (`c = a`),
  the fold holds at rank `k` outright: the left premise is `L` itself and the
  right premise is `R2` congruenced from `a :: a :: Γ` to `a :: Γ`.

### §5. `c ∈ sub a` determines the missing ingredient

* `noCopy_left_of_mem_sub` — the ingredient of `cutFold_succ_of_left_closure`
  (`∀ b ∈ sub c, NoCopy b L`) holds outright when `c ∈ sub a`.
* `cutFold_succ_of_sub` — consequently the fold at `k + 1` holds with **no**
  extra hypothesis at all whenever `c ∈ sub a`.  (Contrast `cf_instance` of
  `GbMDLCutFold`: there `c = atom 5 ∉ sub a`, and the ingredient fails.)

### §6. The determination: the fold's derivability content is implied by the row

* `foldLeft_valid`, `foldRight_valid` — **both fold premises are semantically
  valid** from the row's data alone: if all of `Γ` holds at a world and no
  member of `Δ` does, then `a` cannot hold there (`R1` would give `c`), and then
  `L` would have to give a member of `Δ` — a contradiction.  Symmetrically for
  `c :: Γ ⊢ Δ` using `R2` and `L`.
* `foldPremises_valid`, `foldPremises_cutfree`, `foldPremises_rank_zero` — hence
  both fold premises have **cut-free** derivations, at cut rank `0`, for every
  instance of the row.  The rank axis of `CutFold` is therefore never the
  obstruction.
* `cutFold_of_cutfree_avoiding` — conversely, cut-free derivations of the two
  premises whose explicit tails avoid `sub c` and the component `S` *are* a fold
  at every rank.  So the fold's whole residual content is tail avoidance.

### §7. The passive theorem is not vacuous

* `cf_passive`, `cf_cutFold_via_passive` — `GbMDLCutFold`'s inhabited instance
  (whose inner cut is over initial sequents, hence passive in `a`) satisfies the
  passive theorem's hypotheses, so `cf_cutFold` is *re-derived* here from the
  passive closure.

## What remains, exactly

1. **The essential shape of the `Cut` root.**  `cutFold_or_essential` reduces the
   fold at rank `k` to: `Uses a R1 ∨ Uses a R2`.  In this shape the inner cut's
   premises genuinely use `a` as a principal or cut formula, so the erasure of
   `§3` does not apply; `GbMDLCutFold`'s `cutFold_succ_of_left_closure` reaches
   `k + 1` from the ingredient, and `§5` supplies that ingredient when
   `c ∈ sub a`.  At rank `k` the essential shape is not decided here: no
   counterexample is exhibited, and no construction either.  Note the rank is not
   the blocker in the passive shape (§3 closes it at `k`), so any failure must be
   traced to the essential use.
2. **`c ∉ sub a` with essential use.**  Here the ingredient is not determined by
   the row's data (`GbMDLCutFold`'s `cf_no_left_closure` at an instance whose
   inner cut is nevertheless passive), and `§3`/`§5` give nothing: the fold at
   any rank in that shape is open.
3. **The `ImpRFold` shape and the `→L`-at-`a` root** are unchanged by this
   module: they are `GbMDLEscapeFold`'s `DeepUseFold` and the direct reduct of
   `rowReduct_R_sImpL_root`.

**Frontier sentence.**  The `Cut`-root fold `CutFold S k Γ Δ c` is a theorem at
the row's own rank `k` whenever the inner cut does not essentially use `a`
(`cutFold_of_passive`, by erasure of `a` from both inner premises) and whenever
`c = a` (`cutFold_of_inner_eq`); it is a theorem at rank `k + 1` with no extra
ingredient whenever `c ∈ sub a` (`cutFold_succ_of_sub`); its two premises are
always cut-free derivable (`foldPremises_rank_zero`), so the only open content is
tail-avoidance in the *essential* shape `Uses a R1 ∨ Uses a R2` with `c ∉ sub a`,
where no counterexample and no construction is known.

## Build order

1. `§1`'s `sub_subset_of_mem_sub`.
2. `§2`'s `cutRoot_invariants`.
3. `§3`'s `foldLeft_of_passive`, `foldRight_of_passive`, `cutFold_of_passive`,
   `cutFold_or_essential`.
4. `§4`'s `cutFold_of_inner_eq`.
5. `§5`'s `noCopy_left_of_mem_sub`, `cutFold_succ_of_sub`.
6. `§6`'s validity lemmas, the cut-free transfer, and
   `cutFold_of_cutfree_avoiding`.
7. `§7`'s `cf_passive`, `cf_cutFold_via_passive`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLCutRoot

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

/-! ## 1. Subformula arithmetic -/

/-- **Membership in a subformula closure is transitive.**  `c ∈ sub a` implies
`sub c ⊆ sub a`: the closure the row's `SatClS` carries (over `sub a`) contains
the closure the `Cut`-root fold needs (over `sub c`). -/
theorem sub_subset_of_mem_sub : ∀ (a c : Formula), c ∈ sub a → ∀ b ∈ sub c, b ∈ sub a
  | .atom p, c, hc => by
      simp only [sub, List.mem_singleton] at hc
      subst hc
      intro b hb
      exact hb
  | .bot, c, hc => by
      simp only [sub, List.mem_singleton] at hc
      subst hc
      intro b hb
      exact hb
  | .imp x y, c, hc => by
      have hc' : c = Formula.imp x y ∨ c ∈ sub x ∨ c ∈ sub y := by
        simpa only [sub, List.mem_cons, List.mem_append] using hc
      rcases hc' with rfl | hx | hy
      · intro b hb
        exact hb
      · intro b hb
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (sub_subset_of_mem_sub x c hx b hb))
      · intro b hb
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (sub_subset_of_mem_sub y c hy b hb))
  | .box x, c, hc => by
      have hc' : c = Formula.box x ∨ c ∈ sub x := by
        simpa only [sub, List.mem_cons] using hc
      rcases hc' with rfl | hx
      · intro b hb
        exact hb
      · intro b hb
        exact List.mem_cons_of_mem _ (sub_subset_of_mem_sub x c hx b hb)
  | .ob x y, c, hc => by
      have hc' : c = Formula.ob x y ∨ c ∈ sub x ∨ c ∈ sub y := by
        simpa only [sub, List.mem_cons, List.mem_append] using hc
      rcases hc' with rfl | hx | hy
      · intro b hb
        exact hb
      · intro b hb
        exact List.mem_cons_of_mem _ (List.mem_append_left _
          (sub_subset_of_mem_sub x c hx b hb))
      · intro b hb
        exact List.mem_cons_of_mem _ (List.mem_append_right _
          (sub_subset_of_mem_sub y c hy b hb))

/-! ## 2. The invariant at the `Cut` root, unpacked once -/

/-- **The complete unpacking of `SatClS S (sCut L (sCut R1 R2))`.**  Everything
the `Cut`-root rows consume, read off once: saturation of all three premises, the
component avoidance of all three, the `NoCopy` closure of the *outer* cut (over
`sub a`) at all three, and the `NoCopy` closure of the *inner* cut (over
`sub c`) at its own two premises. -/
theorem cutRoot_invariants {S : List Formula} {Γ Δ : List Formula} {a c : Formula}
    {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2))) :
    SatCl L ∧ SatCl R1 ∧ SatCl R2 ∧ NoCopyAll S L ∧ NoCopyAll S R1 ∧
      NoCopyAll S R2 ∧ (∀ b ∈ sub a, NoCopy b L ∧ NoCopy b R1 ∧ NoCopy b R2) ∧
      (∀ b ∈ sub c, NoCopy b R1 ∧ NoCopy b R2) := by
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hsubA, hclL, hclR⟩ := (satCl_cut rfl L (SDer.sCut rfl R1 R2)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sCut rfl R1 R2)).mp hn
  obtain ⟨hsubC, hclR1, hclR2⟩ := (satCl_cut rfl R1 R2).mp hclR
  obtain ⟨hnR1, hnR2⟩ := (noCopyAll_cut_iff rfl R1 R2).mp hnR
  exact ⟨hclL, hclR1, hclR2, hnL, hnR1, hnR2,
    fun b hb => ⟨(hsubA b hb).1, ((noCopy_sCut_iff rfl R1 R2).mp (hsubA b hb).2).1,
      ((noCopy_sCut_iff rfl R1 R2).mp (hsubA b hb).2).2⟩,
    hsubC⟩

/-! ## 3. The passive shape closes at the row's own rank `k` -/

/-- **The fold's first premise, at rank `k`, when `a` is passive in `R1`.**  The
erasure lemma of `GbMDLCbB` trims the cut formula out of `R1`'s left context and
keeps the cut rank, `SatCl` and every `NoCopy` obligation, so the trimmed premise
`Γ ⊢ c :: Δ` inherits the whole closure of `sub c` from `R1` — which the row's
inner-cut closure supplies. -/
theorem foldLeft_of_passive {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k) (hnot : ¬ Uses a R1) :
    ∃ U1 : SDer true Γ (c :: Δ), scrk U1 ≤ k ∧ SatCl U1 ∧
      (∀ b ∈ sub c, NoCopy b U1) ∧ NoCopyAll S U1 := by
  obtain ⟨-, hclR1, -, -, hnR1, -, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hncR1 : NoCopy a R1 := (hsubA a (self_mem_sub a)).2.1
  obtain ⟨U1, hscrk, hsat, htrans⟩ :=
    erase_left (c := a) (Γ := Γ) (Δ := c :: Δ) R1 hnot hncR1 hclR1
  have hR1k : scrk R1 ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  exact ⟨U1, by omega, hsat, fun b hb => htrans b (hsubC b hb).1,
    fun b hb => htrans b (hnR1 b hb)⟩

/-- **The fold's second premise, at rank `k`, when `a` is passive in `R2`.** -/
theorem foldRight_of_passive {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k) (hnot : ¬ Uses a R2) :
    ∃ U2 : SDer true (c :: Γ) Δ, scrk U2 ≤ k ∧ SatCl U2 ∧
      (∀ b ∈ sub c, NoCopy b U2) ∧ NoCopyAll S U2 := by
  obtain ⟨-, -, hclR2, -, -, hnR2, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hncR2 : NoCopy a R2 := (hsubA a (self_mem_sub a)).2.2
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
  let R2' : SDer true (a :: c :: Γ) Δ :=
    SDer.congr R2 (fun v => hswap v) (fun _ => Iff.rfl)
  have hnot' : ¬ Uses a R2' :=
    fun h => hnot ((uses_congr_iff R2 (fun v => hswap v) (fun _ => Iff.rfl)).mp h)
  have hnc' : NoCopy a R2' :=
    (noCopy_congr_iff R2 (fun v => hswap v) (fun _ => Iff.rfl)).mpr hncR2
  have hcl' : SatCl R2' :=
    (satCl_congr_iff R2 (fun v => hswap v) (fun _ => Iff.rfl)).mpr hclR2
  obtain ⟨U2, hscrk, hsat, htrans⟩ :=
    erase_left (c := a) (Γ := c :: Γ) (Δ := Δ) R2' hnot' hnc' hcl'
  have hR2k : scrk R2 ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  have hR2'k : scrk R2' = scrk R2 :=
    scrk_congr R2 (fun v => hswap v) (fun _ => Iff.rfl)
  refine ⟨U2, ?_, hsat, fun b hb => htrans b ?_, fun b hb => htrans b ?_⟩
  · rw [hscrk, hR2'k]
    exact hR2k
  · exact (noCopy_congr_iff R2 (fun v => hswap v) (fun _ => Iff.rfl)).mpr (hsubC b hb).2
  · exact (noCopy_congr_iff R2 (fun v => hswap v) (fun _ => Iff.rfl)).mpr (hnR2 b hb)

/-- **The `Cut`-root fold at the row's own rank `k`, in the passive shape.**
When the inner cut's premises do not essentially use the cut formula, the fold
needs no rank step and no extra ingredient: both trimmed premises are the
erasure of `R1`/`R2`, at the same cut rank, with the closure of `sub c` read off
the inner cut's own `SatCl` obligation. -/
theorem cutFold_of_passive {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k)
    (hpass : ¬ Uses a (SDer.sCut rfl R1 R2)) :
    CutFold S k Γ Δ c := by
  have hnot1 : ¬ Uses a R1 := fun h => hpass (Or.inl h)
  have hnot2 : ¬ Uses a R2 := fun h => hpass (Or.inr h)
  obtain ⟨U1, h1, hc1, hn1, hna1⟩ := foldLeft_of_passive hS hR hnot1
  obtain ⟨U2, h2, hc2, hn2, hna2⟩ := foldRight_of_passive hS hR hnot2
  exact ⟨U1, U2, h1, h2, hc1, hc2, fun b hb => ⟨hn1 b hb, hn2 b hb⟩, hna1, hna2⟩

/-- **The exact dichotomy at the `Cut` root.**  At the row's own rank `k` the
fold either holds, or the inner cut essentially uses the cut formula `a`.  So the
residual of the fold is not a rank step: it is the essential use of `a` inside
the inner cut. -/
theorem cutFold_or_essential {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hR : scrk (SDer.sCut rfl R1 R2) ≤ k) :
    CutFold S k Γ Δ c ∨ Uses a (SDer.sCut rfl R1 R2) := by
  by_cases hpass : Uses a (SDer.sCut rfl R1 R2)
  · exact Or.inr hpass
  · exact Or.inl (cutFold_of_passive hS hR hpass)

/-! ## 4. The inner-equal shape closes at rank `k` -/

/-- **The fold at rank `k` when the inner cut formula is the outer one.**  If
`c = a` the left premise of the fold *is* the row's left premise `L`, and the
right premise is `R2` congruenced from `a :: a :: Γ` to `a :: Γ` (the two
contexts have the same members), so no rank step and no rank-`k` construction is
needed. -/
theorem cutFold_of_inner_eq {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut rfl R1 R2) ≤ k) (heq : c = a) :
    CutFold S k Γ Δ c := by
  subst c
  obtain ⟨hclL, hclR1, hclR2, hnL, hnR1, hnR2, hsubA, hsubC⟩ := cutRoot_invariants hS
  have hsame : ∀ x : Formula, x ∈ a :: a :: Γ ↔ x ∈ a :: Γ := by
    intro x
    constructor
    · intro hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · exact hx
    · intro hx
      exact List.mem_cons_of_mem a hx
  have hR2k : scrk R2 ≤ k := by
    have h := hR
    rw [scrk_sCut] at h
    omega
  refine ⟨L, SDer.congr R2 hsame (fun _ => Iff.rfl), hL, ?_, hclL, ?_, ?_, hnL, ?_⟩
  · rw [scrk_congr R2 hsame (fun _ => Iff.rfl)]
    exact hR2k
  · exact (satCl_congr_iff R2 hsame (fun _ => Iff.rfl)).mpr hclR2
  · intro b hb
    exact ⟨(hsubA b hb).1,
      (noCopy_congr_iff R2 hsame (fun _ => Iff.rfl)).mpr (hsubA b hb).2.2⟩
  · exact (noCopyAll_congr_iff R2 hsame (fun _ => Iff.rfl)).mpr hnR2

/-! ## 5. `c ∈ sub a` determines the missing ingredient -/

/-- **The ingredient of `cutFold_succ_of_left_closure` holds when `c ∈ sub a`.**
`SatClS` closes `L` over `sub a`; `sub_subset_of_mem_sub` shrinks that to
`sub c`. -/
theorem noCopy_left_of_mem_sub {S : List Formula} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2))) (hc : c ∈ sub a) :
    ∀ b ∈ sub c, NoCopy b L := by
  obtain ⟨-, -, -, -, -, -, hsubA, -⟩ := cutRoot_invariants hS
  intro b hb
  exact (hsubA b (sub_subset_of_mem_sub a c hc b hb)).1

/-- **The fold at `k + 1` with no extra ingredient, whenever `c ∈ sub a`.**  The
previous module's `cutFold_succ_of_left_closure` needed `∀ b ∈ sub c, NoCopy b L`;
`noCopy_left_of_mem_sub` derives exactly that from the row's `SatClS`, so in this
shape the rank-`k + 1` fold is unconditional. -/
theorem cutFold_succ_of_sub {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {a c : Formula} {L : SDer true Γ (a :: Δ)} {R1 : SDer true (a :: Γ) (c :: Δ)}
    {R2 : SDer true (c :: a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut rfl R1 R2)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut rfl R1 R2) ≤ k)
    (hrank : rank a = k + 1) (hc : c ∈ sub a) :
    CutFold S (k + 1) Γ Δ c :=
  cutFold_succ_of_left_closure hS hL hR hrank (noCopy_left_of_mem_sub hS hc)

/-! ## 6. The determination: the fold's derivability content is implied -/

/-- **The fold's first premise is semantically valid from the row's data.**  If
all of `Γ` holds at a world and no member of `Δ` does, `L`'s validity puts a
member of `a :: Δ` there; it cannot be a member of `Δ`, so `a` holds, and then
`R1`'s validity puts a member of `c :: Δ` there. -/
theorem foldLeft_valid {Γ Δ : List Formula} {a c : Formula}
    (L : SDer true Γ (a :: Δ)) (R1 : SDer true (a :: Γ) (c :: Δ)) :
    SValid Γ (c :: Δ) := by
  intro n F hF val w hw
  obtain ⟨δ, hδ, hδt⟩ := L.sound n F hF val w hw
  rcases List.mem_cons.mp hδ with rfl | hδ
  · refine R1.sound n F hF val w ?_
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hδt
    · exact hw z hz
  · exact ⟨δ, List.mem_cons_of_mem c hδ, hδt⟩

/-- **The fold's second premise is semantically valid from the row's data.**  If
`c` and all of `Γ` hold at a world and no member of `Δ` does, then `a` cannot
hold (else `R2` would give a member of `Δ`), and then `L` would have to give one
— a contradiction. -/
theorem foldRight_valid {Γ Δ : List Formula} {a c : Formula}
    (L : SDer true Γ (a :: Δ)) (R2 : SDer true (c :: a :: Γ) Δ) :
    SValid (c :: Γ) Δ := by
  intro n F hF val w hw
  have hc : F.eval val c w = true := hw c List.mem_cons_self
  have hΓ : ∀ z ∈ Γ, F.eval val z w = true := fun z hz => hw z (List.mem_cons_of_mem c hz)
  cases hav : F.eval val a w with
  | false =>
      obtain ⟨δ, hδ, hδt⟩ := L.sound n F hF val w hΓ
      rcases List.mem_cons.mp hδ with rfl | hδ
      · rw [hav] at hδt
        cases hδt
      · exact ⟨δ, hδ, hδt⟩
  | true =>
      refine R2.sound n F hF val w ?_
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hc
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hav
        · exact hΓ z hz

/-- **Both fold premises are valid at every instance of the row.** -/
theorem foldPremises_valid {Γ Δ : List Formula} {a c : Formula}
    (L : SDer true Γ (a :: Δ)) (R1 : SDer true (a :: Γ) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ) :
    SValid Γ (c :: Δ) ∧ SValid (c :: Γ) Δ :=
  ⟨foldLeft_valid L R1, foldRight_valid L R2⟩

/-- Re-typing a cut-free derivation with `Cut`: only the `cut` constructor is
unavailable at `c = false`. -/
theorem der_true_of_der_false {Γ Δ : List Formula} (h : Der false Γ Δ) : Der true Γ Δ := by
  induction h with
  | ax hp hq => exact Der.ax hp hq
  | botL hb => exact Der.botL hb
  | impL hm s1 s2 ih1 ih2 => exact Der.impL hm ih1 ih2
  | impR hm s ih => exact Der.impR hm ih
  | four hm s ih => exact Der.four hm ih
  | t hm s ih => exact Der.t hm ih
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 => exact Der.mon h1 h2 ih1 ih2 ih3
  | d1 h1 s ih => exact Der.d1 h1 ih
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 => exact Der.d2 h1 h2 ih1 ih2 ih3
  | cut hc s1 s2 ih1 ih2 => cases hc

/-- A cut-free cumulative derivation transports to a saturated variant derivation
with **no cut nodes**: the cumulative rule instances become variant instances with
their conclusion context as their own tail, and `Cut` is absent. -/
theorem cutfree_sder_of_der_false {Γ Δ : List Formula} (h : Der false Γ Δ) :
    ∃ t : SDer true Γ Δ, cutCount t = 0 := by
  induction h with
  | ax hp hq => exact ⟨SDer.ax hp hq, by simp⟩
  | botL hb => exact ⟨SDer.botL hb, by simp⟩
  | impL hm s1 s2 ih1 ih2 =>
      obtain ⟨t1, h1⟩ := ih1
      obtain ⟨t2, h2⟩ := ih2
      exact ⟨SDer.sImpL hm (fun z hz => hz) t1 t2, by simp [cutCount_sImpL, h1, h2]⟩
  | impR hm s ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨SDer.sImpR hm (fun z hz => hz) t, by simp [cutCount_sImpR, ht]⟩
  | four hm s ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨SDer.sFour hm (fun z hz => hz) t, by simp [cutCount_sFour, ht]⟩
  | t hm s ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨SDer.sT hm (fun z hz => hz) t, by simp [cutCount_sT, ht]⟩
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      obtain ⟨t1, h1'⟩ := ih1
      obtain ⟨t2, h2'⟩ := ih2
      obtain ⟨t3, h3'⟩ := ih3
      exact ⟨SDer.sMon h1 h2 (fun z hz => hz) t1 t2 t3,
        by simp [cutCount_sMon, h1', h2', h3']⟩
  | d1 h1 s ih =>
      obtain ⟨t, ht⟩ := ih
      exact ⟨SDer.sD1 h1 (fun z hz => hz) t, by simp [cutCount_sD1, ht]⟩
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 =>
      obtain ⟨t1, h1'⟩ := ih1
      obtain ⟨t2, h2'⟩ := ih2
      obtain ⟨t3, h3'⟩ := ih3
      exact ⟨SDer.sD2 h1 h2 (fun z hz => hz) t1 t2 t3,
        by simp [cutCount_sD2, h1', h2', h3']⟩
  | cut hc s1 s2 ih1 ih2 => cases hc

/-- A cut-free derivation has cut rank zero. -/
theorem scrk_eq_zero_of_cutfree :
    ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), cutCount t = 0 → scrk t = 0
  | _, _, .ax _ _, _ => rfl
  | _, _, .botL _, _ => rfl
  | _, _, .sImpL _ _ s1 s2, h => by
      have h1 : cutCount s1 = 0 := by rw [cutCount_sImpL] at h; omega
      have h2 : cutCount s2 = 0 := by rw [cutCount_sImpL] at h; omega
      rw [scrk_sImpL, scrk_eq_zero_of_cutfree s1 h1, scrk_eq_zero_of_cutfree s2 h2]
      simp
  | _, _, .sImpR _ _ s, h => by
      have h' : cutCount s = 0 := by rw [cutCount_sImpR] at h; exact h
      rw [scrk_sImpR, scrk_eq_zero_of_cutfree s h']
  | _, _, .sFour _ _ s, h => by
      have h' : cutCount s = 0 := by rw [cutCount_sFour] at h; exact h
      rw [scrk_sFour, scrk_eq_zero_of_cutfree s h']
  | _, _, .sT _ _ s, h => by
      have h' : cutCount s = 0 := by rw [cutCount_sT] at h; exact h
      rw [scrk_sT, scrk_eq_zero_of_cutfree s h']
  | _, _, .sMon _ _ _ s1 s2 s3, h => by
      have h1 : cutCount s1 = 0 := by rw [cutCount_sMon] at h; omega
      have h2 : cutCount s2 = 0 := by rw [cutCount_sMon] at h; omega
      have h3 : cutCount s3 = 0 := by rw [cutCount_sMon] at h; omega
      rw [scrk_sMon, scrk_eq_zero_of_cutfree s1 h1, scrk_eq_zero_of_cutfree s2 h2,
        scrk_eq_zero_of_cutfree s3 h3]
      simp
  | _, _, .sD1 _ _ s, h => by
      have h' : cutCount s = 0 := by rw [cutCount_sD1] at h; exact h
      rw [scrk_sD1, scrk_eq_zero_of_cutfree s h']
  | _, _, .sD2 _ _ _ s1 s2 s3, h => by
      have h1 : cutCount s1 = 0 := by rw [cutCount_sD2] at h; omega
      have h2 : cutCount s2 = 0 := by rw [cutCount_sD2] at h; omega
      have h3 : cutCount s3 = 0 := by rw [cutCount_sD2] at h; omega
      rw [scrk_sD2, scrk_eq_zero_of_cutfree s1 h1, scrk_eq_zero_of_cutfree s2 h2,
        scrk_eq_zero_of_cutfree s3 h3]
      simp
  | _, _, .sCut _ _ _, h => by
      exfalso
      rw [cutCount_sCut] at h
      omega

/-- **Both fold premises have cut-free derivations.**  The row's data imply the
validity of `Γ ⊢ c :: Δ` and of `c :: Γ ⊢ Δ`; cut-free completeness of `GbMDL`
turns validity into a cut-free cumulative derivation, and the saturated variant
realizes it with no cut node.  In particular the two premises of `CutFold` exist
at cut rank `0` **at every instance of the row**: the rank axis of the fold is
never the obstruction. -/
theorem foldPremises_cutfree {Γ Δ : List Formula} {a c : Formula}
    (L : SDer true Γ (a :: Δ)) (R1 : SDer true (a :: Γ) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ) :
    (∃ U1 : SDer true Γ (c :: Δ), cutCount U1 = 0) ∧
      (∃ U2 : SDer true (c :: Γ) Δ, cutCount U2 = 0) :=
  ⟨cutfree_sder_of_der_false (completeness (foldLeft_valid L R1)),
    cutfree_sder_of_der_false (completeness (foldRight_valid L R2))⟩

/-- **Both fold premises exist at cut rank zero.** -/
theorem foldPremises_rank_zero {Γ Δ : List Formula} {a c : Formula}
    (L : SDer true Γ (a :: Δ)) (R1 : SDer true (a :: Γ) (c :: Δ))
    (R2 : SDer true (c :: a :: Γ) Δ) :
    (∃ U1 : SDer true Γ (c :: Δ), scrk U1 = 0) ∧
      (∃ U2 : SDer true (c :: Γ) Δ, scrk U2 = 0) := by
  obtain ⟨⟨U1, h1⟩, ⟨U2, h2⟩⟩ := foldPremises_cutfree L R1 R2
  exact ⟨⟨U1, scrk_eq_zero_of_cutfree U1 h1⟩, ⟨U2, scrk_eq_zero_of_cutfree U2 h2⟩⟩

/-- **The fold at every rank from cut-free, tail-avoiding premises.**  Cut-free
derivations are saturated (`SatCl`) and have cut rank zero, so the whole content
of `CutFold S k Γ Δ c` beyond the existence of the two derivations is the
avoidance of `sub c` and of the component `S` in their explicit tails. -/
theorem cutFold_of_cutfree_avoiding {S : List Formula} {k : Nat} {Γ Δ : List Formula}
    {c : Formula}
    (h1 : ∃ U1 : SDer true Γ (c :: Δ), cutCount U1 = 0 ∧ NoCopyAll (sub c) U1 ∧
      NoCopyAll S U1)
    (h2 : ∃ U2 : SDer true (c :: Γ) Δ, cutCount U2 = 0 ∧ NoCopyAll (sub c) U2 ∧
      NoCopyAll S U2) :
    CutFold S k Γ Δ c := by
  obtain ⟨U1, hc1, hnc1, hna1⟩ := h1
  obtain ⟨U2, hc2, hnc2, hna2⟩ := h2
  exact ⟨U1, U2, by rw [scrk_eq_zero_of_cutfree U1 hc1]; omega,
    by rw [scrk_eq_zero_of_cutfree U2 hc2]; omega,
    satCl_of_cutfree U1 hc1, satCl_of_cutfree U2 hc2,
    fun b hb => ⟨hnc1 b hb, hnc2 b hb⟩, hna1, hna2⟩

/-! ## 7. The passive theorem is not vacuous -/

/-- `GbMDLCutFold`'s instance inner cut is over initial sequents, so it is
passive in the cut formula `cfA`. -/
theorem cf_passive : ¬ Uses cfA (SDer.sCut rfl cfR1 cfR2) := by
  intro h
  have h1 : Uses cfA cfR1 ∨ Uses cfA cfR2 := h
  rcases h1 with h1 | h1
  · simp only [cfR1, Uses] at h1
    cases h1
  · simp only [cfR2, Uses] at h1
    cases h1

/-- **The previous module's instance fold re-derived from the passive closure.**
`cf_instance` satisfies the hypotheses of `cutFold_of_passive` at `k = 0`, so
`cf_cutFold` is not an isolated coincidence: it is the passive shape of the
`Cut` root. -/
theorem cf_cutFold_via_passive : CutFold [] 0 cfΓ cfΔ cfC :=
  cutFold_of_passive (S := []) (k := 0) (a := cfA) (c := cfC)
    (L := cfL) (R1 := cfR1) (R2 := cfR2) cf_satClS cf_scrk_R cf_passive

end Scripture.Vedic.GbMDLCutRoot
