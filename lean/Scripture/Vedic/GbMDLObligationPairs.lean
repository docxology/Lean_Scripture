import Scripture.Vedic.GbMDLEndgame
import Scripture.Vedic.GbMDLNonRoot
import Scripture.Vedic.GbMDLStripeFour

/-!
# Layer 3 — GbMDL: the obligation-root pairs, closed unconditionally

`GbMDLEndgame` left three rows of the rank-uniform frontier under the name
"obligation-root pairs": `Mon`/`Mon`, `Mon`/`D₁` and `Mon`/`D₂`.  Both
premises root-use an obligation formula `a = O(θ/χ)`, and the canonical
reduction of `GbMDLNonRoot`'s trace lemmas re-fires the obligation rule at the
*canonical* boxed contexts `boxes Γ`, so it consumes the boxed-context tail
discipline `S ∩ boxes Γ = ∅` — a condition the parent cut's `NoCopyAll S` does
not supply (it constrains only the nodes' own tails).  This module closes all
three rows, and removes them from the frontier.

## The three rows, exactly

`MonMonRow`, `MonD1Row`, `MonD2Row` and their union `ObligationRootPair` record
the row data: the left premise rooted at `Mon` with the cut formula as its
right principal, the right premise rooted at `Mon`/`D₁`/`D₂`, every principal
projection, premise and explicit tail, and the propositional alignments
`a = O(θ/χ)` (and, for `Mon`/`Mon`, the right premise's left principal).  The
row is a `Prop` over the two derivations, so the closures below are stated at
the exact data the trace machinery consumes.

## The closures: the canonical tail discipline is removable

The canonical construction merges the two premises at the *canonical* boxed
tails and re-fires the obligation rule at `boxes Γ₁ ++ boxes Γ₂`; the component
of that node is exactly the premise components plus the discipline
(`noCopyAll_smonMerged_iff`, `noCopyAll_sd1Merged_iff`,
`noCopyAll_sd2Merged_iff`).  The decisive observation of this module is that
the canonical tail is **not forced**.  The premises can be merged at their own
tails `ΓL`, `ΓR`, and the right root can be re-fired at the cut's *own*
conclusion over the merged tail `ΓL ++ ΓR`.  The parent's `NoCopyAll S`
already avoids `ΓL` and `ΓR`, so:

* `cutDeletion_of_principal_mon_mon` — the `Mon`/`Mon` row closes with the
  re-fired `Mon` at `Γ ⊢ Δ`, principals `O(φ/ψ)` and `O(θ'/χ')`, over
  `ΓL ++ ΓR`; three retained cuts on `θ`, `χ`, `χ`;
* `cutDeletion_of_principal_mon_d1` — the `Mon`/`D₁` row closes; when the
  `D₁` principal is the cut formula, one retained cut on `θ` and a `D₁`
  re-fired over `ΓL ++ ΓR`; when it is another obligation of `Γ`, the `D₁`
  node is re-fired over its own tail with no merge at all;
* `cutDeletion_of_principal_mon_d2` — the `Mon`/`D₂` row closes in all four
  configurations of its two principals against the cut formula: both equal
  (`D₁` on `θ`, `θ`, with the duplicate tail deduplicated), only the first
  (three retained cuts and a re-fired `D₂`), only the second (the same with the
  freed first principal), or neither (the `D₂` node re-fired over its own
  tail).  All casts of propositionally equal principal projections are the
  structural `SDer.congr`.

No row consumes a tail discipline.  `obligationRootPair_reduct` is the uniform
row closure at every rank and component.

## The discipline is real but not determined by the row

§3 states the canonical trace interface as `SatClS`: under
`TailDiscipline S (Γ₁ ++ Γ₂)`, each of the five obligation trace lemmas of
`GbMDLNonRoot` carries rank, saturation and the component
(`smonMon_trace_satClS`, `smonD1_trace_satClS`, `smonD2Mem_trace_satClS`,
`smonD2Second_trace_satClS`, `smonD2Eq_trace_satClS`).  §4 exhibits an
inhabited `Mon`/`Mon` row (`obRow_satClS`) at rank `0` whose every explicit
tail is empty — so the parent carries `SatClS` — while `S` contains a box of
`Γ` and the discipline fails (`tailDiscipline_not_determined`); the canonical
trace reduct at the row provably fails the component
(`obCanonical_not_noCopyAll`).  So the discipline is not a consequence of the
parent row; it is exactly the canonical construction's extra demand, and the
direct reduction of §2 is what removes it.

The two imported boundary machineries do not supply it either: the
`GbMDLQFree` off-universe closure is a premise-side `NoCopy` datum over
`sub c \ sub a` at a `→L`-root fold, while the branch closed form of
`GbMDLBranchDecide` is a derivability predicate and carries no component
(`NoCopyAll`) at all.  The discipline is a predicate of `(S, Γ)` alone; the
obstruction row shows the parent's `SatClS` does not determine it.  The direct
merged-tail reduction is therefore the route that closes the pairs, not a
weakened form of the canonical tail hypothesis.

## The frontier, without the pairs

`FrontierCutMinusObligation` is the endgame frontier with
`¬ ObligationRootPair` added; the pair closure makes it equivalent to the
obligation-free residual:

* `frontierCut_of_frontierCutMinusObligation` — the refined frontier implies
  `GbMDLEndgame.FrontierCut`;
* `satClSStep_all_iff_frontierMinusObligation` — **the exact reduction**: the
  component-carrying step for all ranks is equivalent to the frontier that no
  longer excludes the obligation-root pairs.  Its remaining content is the
  live-use copying rows (deficit: one rank step plus the `S`-avoiding tail)
  and the deletable cuts outside `AllDel`;
* `residualCut_of_frontierMinusObligation`,
  `gderiv_of_frontierMinusObligation`,
  `gderiv_cut_elimination_of_frontierMinusObligation` — the residual and the
  syntactic endforms from the refined frontier.

## What remains, exactly

1. **The live-use copying rows.**  Left `→L` / `T` / `Cut` and right `→R` /
   `Cut` with the cut formula used below the root.  Unchanged from
   `GbMDLEndgame`: the commuting reduct exists and is the parent cut retained
   at rank `k + 1`, so the row's deficit is one rank step plus the tail
   discipline at the re-fired rule.
2. **The deletable cuts outside `AllDel`.**  A `DelCut` cut whose premises are
   not both in `AllDel` still lies in the refined frontier; removing this half
   is the bookkeeping sharpening named in `GbMDLFullElim`.
3. **The propositional alignment in the refined frontier.**  The row
   predicates record the aligned principals directly (with the equalities
   `a = O(θ/χ)` and, for `Mon`/`Mon`, the right premise's left principal).
   The uniform row closure is stated and proved at exactly this data; the
   transport from a root-use instance whose principal is only propositionally
   equal to the cut formula is the same `SDer.congr` cast used inside the
   `Mon`/`D₂` row, not a separate mathematical case.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration uses
only `propext`, `Classical.choice` and `Quot.sound`.  Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace Scripture.Vedic.GbMDLObligationPairs

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNonRoot
open Scripture.Vedic.GbMDLEndgame
open Scripture.Vedic.GbMDLStripeFour

/-! ## Membership permutations for the direct tails -/

theorem mem_append_comm {Γ Γ' : List Formula} (z : Formula) :
    z ∈ Γ ++ Γ' ↔ z ∈ Γ' ++ Γ := by
  simp [List.mem_append, or_comm]

theorem mem_cons_append_insert {ΓL ΓR : List Formula} {φ θ : Formula} (z : Formula) :
    z ∈ φ :: (ΓL ++ θ :: ΓR) ↔ z ∈ φ :: (θ :: (ΓL ++ ΓR)) := by
  simp [List.mem_cons, List.mem_append, or_assoc, or_left_comm, or_comm]

theorem mem_cons_append_swap {ΓL ΓR : List Formula} {τ : Formula} (z : Formula) :
    z ∈ τ :: (ΓR ++ ΓL) ↔ z ∈ τ :: (ΓL ++ ΓR) := by
  simp [List.mem_cons, List.mem_append, or_comm]

theorem mem_cons_append_dup {ΓL ΓR : List Formula} {φ : Formula} (z : Formula) :
    z ∈ φ :: (ΓL ++ (φ :: (ΓL ++ ΓR))) ↔ z ∈ φ :: (ΓL ++ ΓR) := by
  constructor
  · exact subset_cons_append_self (A := ΓL) (B := ΓR) (c := φ) z
  · intro hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact List.mem_cons_self
    · rcases List.mem_append.mp hz with hz | hz
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hz)
      · exact List.mem_cons_of_mem φ (List.mem_append_right ΓL
          (List.mem_cons_of_mem φ (List.mem_append_right ΓL hz)))

theorem mem_cons_append_cons' {ΓL ΓR : List Formula} {φ φ₂ : Formula} (z : Formula) :
    z ∈ φ :: (ΓL ++ φ₂ :: ΓR) ↔ z ∈ φ :: (φ₂ :: (ΓL ++ ΓR)) := by
  simp [List.mem_cons, List.mem_append, or_assoc, or_left_comm, or_comm]

/-- The head swap `a :: b :: Γ` and `b :: a :: Γ`. -/
theorem mem_cons_append_swap_heads (a b : Formula) (Γ : List Formula) (x : Formula) :
    x ∈ a :: b :: Γ ↔ x ∈ b :: a :: Γ := by
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx)
  · rintro (rfl | rfl | hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx)

/-- The identity membership equivalence on a context. -/
theorem mem_self (Γ : List Formula) : ∀ x, x ∈ Γ ↔ x ∈ Γ := fun _ => Iff.rfl

theorem boxes_ob_cons (θ χ : Formula) (Γ : List Formula) :
    boxes (Formula.ob θ χ :: Γ) = boxes Γ := by
  simp [boxes, isBoxB]

/-! ## The `Mon`/`Mon` obligation-root pair, unconditionally -/

theorem cutDeletion_of_principal_mon_mon {k : Nat} {S : List Formula}
    {Γ Δ : List Formula} {a : Formula} {φ ψ θ χ φ₁ ψ₁ θ' χ' : Formula}
    {ΓL ΓR : List Formula}
    (hc : (true : Bool) = true)
    (ha : a = Formula.ob θ χ)
    (h1L : Formula.ob φ ψ ∈ Γ)
    (h2L : Formula.ob θ χ ∈ a :: Δ)
    (hsubL : ∀ z ∈ ΓL, z ∈ boxes Γ)
    (L1 : SDer true (φ :: ΓL) [θ]) (L2 : SDer true (ψ :: ΓL) [χ])
    (L3 : SDer true (χ :: ΓL) [ψ])
    (h1R : Formula.ob φ₁ ψ₁ ∈ a :: Γ)
    (hE : Formula.ob φ₁ ψ₁ = a)
    (h2R : Formula.ob θ' χ' ∈ Δ)
    (hsubR : ∀ z ∈ ΓR, z ∈ boxes (a :: Γ))
    (R1 : SDer true (φ₁ :: ΓR) [θ']) (R2 : SDer true (ψ₁ :: ΓR) [χ'])
    (R3 : SDer true (χ' :: ΓR) [ψ₁])
    (hS : SatClS S (SDer.sCut hc
      (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3)))
    (hL : scrk (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3) ≤ k)
    (hR : scrk (SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3) ≤ k)
    (hrank : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  subst ha
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ :=
    (satCl_cut hc (SDer.sMon (Δ := Formula.ob θ χ :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3)).mp hcl
  obtain ⟨hnL, hnR⟩ :=
    (noCopyAll_cut_iff hc (SDer.sMon (Δ := Formula.ob θ χ :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3)).mp hn
  obtain ⟨hclL1, hclL2, hclL3⟩ := (satCl_sMon).mp hclL
  obtain ⟨hclR1, hclR2, hclR3⟩ := (satCl_sMon).mp hclR
  have hLk : max (scrk L1) (max (scrk L2) (scrk L3)) ≤ k := by
    rwa [scrk_sMon] at hL
  have hRk : max (scrk R1) (max (scrk R2) (scrk R3)) ≤ k := by
    rwa [scrk_sMon] at hR
  have hθ : rank θ ≤ k := by rw [rank_ob] at hrank; omega
  have hχ : rank χ ≤ k := by rw [rank_ob] at hrank; omega
  have hφ : φ₁ = θ := by injection hE with hφ _
  have hψ : ψ₁ = χ := by injection hE with _ hψ
  have hΔnil : ∀ x, x ∈ ([] : List Formula) ↔ x ∈ ([] : List Formula) :=
    mem_self ([] : List Formula)
  have hΓR1 : ∀ x, x ∈ (φ₁ :: ΓR) ↔ x ∈ (θ :: ΓR) := by
    intro x; simp [hφ]
  have hΓR2 : ∀ x, x ∈ (ψ₁ :: ΓR) ↔ x ∈ (χ :: ΓR) := by
    intro x; simp [hψ]
  have hΔR3 : ∀ x, x ∈ ([ψ₁] : List Formula) ↔ x ∈ ([χ] : List Formula) := by
    intro x; simp [hψ]
  let R1' : SDer true (θ :: ΓR) [θ'] := SDer.congr R1 hΓR1 (mem_self ([θ'] : List Formula))
  let R2' : SDer true (χ :: ΓR) [χ'] := SDer.congr R2 hΓR2 (mem_self ([χ'] : List Formula))
  let R3' : SDer true (χ' :: ΓR) [χ] := SDer.congr R3 (mem_self (χ' :: ΓR)) hΔR3
  have hclR1' : SatCl R1' := by
    dsimp only [R1']; exact satCl_congr R1 hclR1 hΓR1 (mem_self ([θ'] : List Formula))
  have hclR2' : SatCl R2' := by
    dsimp only [R2']; exact satCl_congr R2 hclR2 hΓR2 (mem_self ([χ'] : List Formula))
  have hclR3' : SatCl R3' := by
    dsimp only [R3']; exact satCl_congr R3 hclR3 (mem_self (χ' :: ΓR)) hΔR3
  have htailL : ∀ z ∈ S, z ∉ ΓL := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).1
  have htailR : ∀ z ∈ S, z ∉ ΓR := fun z hz =>
    ((noCopy_sMon_iff).mp (hnR z hz)).1
  have hnL1 : NoCopyAll S L1 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).2.1
  have hnL2 : NoCopyAll S L2 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).2.2.1
  have hnL3 : NoCopyAll S L3 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).2.2.2
  have hnR1 : NoCopyAll S R1 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnR z hz)).2.1
  have hnR2 : NoCopyAll S R2 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnR z hz)).2.2.1
  have hnR3 : NoCopyAll S R3 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnR z hz)).2.2.2
  have hnR1' : NoCopyAll S R1' := by
    dsimp only [R1']; exact noCopyAll_congr R1 hnR1 hΓR1 (mem_self ([θ'] : List Formula))
  have hnR2' : NoCopyAll S R2' := by
    dsimp only [R2']; exact noCopyAll_congr R2 hnR2 hΓR2 (mem_self ([χ'] : List Formula))
  have hnR3' : NoCopyAll S R3' := by
    dsimp only [R3']; exact noCopyAll_congr R3 hnR3 (mem_self (χ' :: ΓR)) hΔR3
  have hncR1 : ∀ b ∈ sub θ, NoCopy b R1 := fun b hb =>
    (noCopy_sMon_iff).mp (hclos b (sub_ob_left hb)).2 |>.2.1
  have hncR2 : ∀ b ∈ sub χ, NoCopy b R2 := fun b hb =>
    (noCopy_sMon_iff).mp (hclos b (sub_ob_right hb)).2 |>.2.2.1
  have hncR3 : ∀ b ∈ sub χ, NoCopy b R3 := fun b hb =>
    (noCopy_sMon_iff).mp (hclos b (sub_ob_right hb)).2 |>.2.2.2
  have hnc1 : ∀ b ∈ sub θ, NoCopy b L1 ∧ NoCopy b R1' := fun b hb =>
    ⟨(noCopy_sMon_iff).mp (hclos b (sub_ob_left hb)).1 |>.2.1,
      by dsimp only [R1']; exact NoCopy_congr R1 (hncR1 b hb) hΓR1 (mem_self ([θ'] : List Formula))⟩
  have hnc2 : ∀ b ∈ sub χ, NoCopy b L2 ∧ NoCopy b R2' := fun b hb =>
    ⟨(noCopy_sMon_iff).mp (hclos b (sub_ob_right hb)).1 |>.2.2.1,
      by dsimp only [R2']; exact NoCopy_congr R2 (hncR2 b hb) hΓR2 (mem_self ([χ'] : List Formula))⟩
  have hnc3 : ∀ b ∈ sub χ, NoCopy b L3 ∧ NoCopy b R3' := fun b hb =>
    ⟨(noCopy_sMon_iff).mp (hclos b (sub_ob_right hb)).1 |>.2.2.2,
      by dsimp only [R3']; exact NoCopy_congr R3 (hncR3 b hb) (mem_self (χ' :: ΓR)) hΔR3⟩
  have hsubR' : ∀ z ∈ ΓR, z ∈ boxes Γ := fun z hz =>
    mem_boxes_cons_of_not_box (b := Formula.ob θ χ) rfl (hsubR z hz)
  have hsubΓ : ∀ z ∈ ΓL ++ ΓR, z ∈ boxes Γ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hsubL z hz
    · exact hsubR' z hz
  let P1 : SDer true (φ :: ΓL ++ ΓR) [θ'] := SDer.merge L1 R1'
  let P2 : SDer true (ψ :: ΓL ++ ΓR) [χ'] := SDer.merge L2 R2'
  let P3₀ : SDer true (χ' :: ΓR ++ ΓL) [ψ] := SDer.merge R3' L3
  let P3 : SDer true (χ' :: ΓL ++ ΓR) [ψ] :=
    SDer.congr P3₀ (fun z => mem_cons_append_swap z) (fun _ => Iff.rfl)
  let t : SDer true Γ Δ :=
    SDer.sMon (Γ := Γ) (Δ := Δ) (Γ₁ := ΓL ++ ΓR) h1L h2R hsubΓ P1 P2 P3
  have hP1k : scrk P1 ≤ k := by
    dsimp only [P1, R1']
    rw [scrk_merge, scrk_congr]; omega
  have hP2k : scrk P2 ≤ k := by
    dsimp only [P2, R2']
    rw [scrk_merge, scrk_congr]; omega
  have hP3k : scrk P3 ≤ k := by
    dsimp only [P3, P3₀, R3']
    rw [scrk_congr, scrk_merge, scrk_congr]; omega
  have hP1cl : SatCl P1 := by
    dsimp only [P1]
    exact satCl_merge hnc1 hclL1 hclR1'
  have hP2cl : SatCl P2 := by
    dsimp only [P2]
    exact satCl_merge hnc2 hclL2 hclR2'
  have hP3cl : SatCl P3 := by
    dsimp only [P3, P3₀]
    exact (satCl_congr_iff (SDer.merge R3' L3) _ _).mpr
      (satCl_merge (fun b hb => ⟨(hnc3 b hb).2, (hnc3 b hb).1⟩) hclR3' hclL3)
  have hP1n : NoCopyAll S P1 := by
    dsimp only [P1]
    exact (noCopyAll_merge_iff L1 R1').mpr ⟨hnL1, hnR1'⟩
  have hP2n : NoCopyAll S P2 := by
    dsimp only [P2]
    exact (noCopyAll_merge_iff L2 R2').mpr ⟨hnL2, hnR2'⟩
  have hP3n : NoCopyAll S P3 := by
    dsimp only [P3, P3₀]
    exact (noCopyAll_congr_iff (SDer.merge R3' L3) _ _).mpr
      ((noCopyAll_merge_iff R3' L3).mpr ⟨hnR3', hnL3⟩)
  have hTail : ∀ z ∈ S, z ∉ ΓL ++ ΓR := by
    intro z hz hmem
    rcases List.mem_append.mp hmem with h | h
    · exact htailL z hz h
    · exact htailR z hz h
  refine ⟨t, ?_, ?_⟩
  · dsimp only [t]
    rw [scrk_sMon]
    omega
  · refine ⟨?_, ?_⟩
    · dsimp only [t]
      exact (satCl_sMon).mpr ⟨hP1cl, hP2cl, hP3cl⟩
    · intro z hz
      dsimp only [t]
      exact (noCopy_sMon_iff).mpr ⟨hTail z hz, hP1n z hz, hP2n z hz, hP3n z hz⟩




/-! ## The `Mon`/`D₁` obligation-root pair, unconditionally -/

theorem cutDeletion_of_principal_mon_d1 {k : Nat} {S : List Formula}
    {Γ Δ : List Formula} {a : Formula} {φ ψ θ χ φ₁ ψ₁ : Formula}
    {ΓL ΓR : List Formula}
    (hc : (true : Bool) = true)
    (ha : a = Formula.ob θ χ)
    (h1L : Formula.ob φ ψ ∈ Γ)
    (h2L : Formula.ob θ χ ∈ a :: Δ)
    (hsubL : ∀ z ∈ ΓL, z ∈ boxes Γ)
    (L1 : SDer true (φ :: ΓL) [θ]) (L2 : SDer true (ψ :: ΓL) [χ])
    (L3 : SDer true (χ :: ΓL) [ψ])
    (h1R : Formula.ob φ₁ ψ₁ ∈ a :: Γ)
    (hsubR : ∀ z ∈ ΓR, z ∈ boxes (a :: Γ))
    (R1 : SDer true (φ₁ :: ΓR) [])
    (hS : SatClS S (SDer.sCut hc
      (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sD1 (Δ := Δ) h1R hsubR R1)))
    (hL : scrk (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3) ≤ k)
    (hR : scrk (SDer.sD1 (Δ := Δ) h1R hsubR R1) ≤ k)
    (hrank : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  subst ha
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ :=
    (satCl_cut hc (SDer.sMon (Δ := Formula.ob θ χ :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sD1 (Δ := Δ) h1R hsubR R1)).mp hcl
  obtain ⟨hnL, hnR⟩ :=
    (noCopyAll_cut_iff hc (SDer.sMon (Δ := Formula.ob θ χ :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sD1 (Δ := Δ) h1R hsubR R1)).mp hn
  obtain ⟨hclL1, -, -⟩ := (satCl_sMon).mp hclL
  have hclR1 : SatCl R1 := (satCl_sD1).mp hclR
  have hLk : max (scrk L1) (max (scrk L2) (scrk L3)) ≤ k := by
    rwa [scrk_sMon] at hL
  have hRk : scrk R1 ≤ k := by rwa [scrk_sD1] at hR
  have hθ : rank θ ≤ k := by rw [rank_ob] at hrank; omega
  have htailL : ∀ z ∈ S, z ∉ ΓL := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).1
  have htailR : ∀ z ∈ S, z ∉ ΓR := fun z hz =>
    ((noCopy_sD1_iff).mp (hnR z hz)).1
  have hnL1 : NoCopyAll S L1 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).2.1
  have hnR1 : NoCopyAll S R1 := fun z hz =>
    ((noCopy_sD1_iff).mp (hnR z hz)).2
  have hncL1 : ∀ b ∈ sub θ, NoCopy b L1 := fun b hb =>
    (noCopy_sMon_iff).mp (hclos b (sub_ob_left hb)).1 |>.2.1
  have hncR1 : ∀ b ∈ sub θ, NoCopy b R1 := fun b hb =>
    (noCopy_sD1_iff).mp (hclos b (sub_ob_left hb)).2 |>.2
  have hsubR' : ∀ z ∈ ΓR, z ∈ boxes Γ := fun z hz =>
    mem_boxes_cons_of_not_box (b := Formula.ob θ χ) rfl (hsubR z hz)
  have hsubΓ : ∀ z ∈ ΓL ++ ΓR, z ∈ boxes Γ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hsubL z hz
    · exact hsubR' z hz
  have hTail : ∀ z ∈ S, z ∉ ΓL ++ ΓR := by
    intro z hz hmem
    rcases List.mem_append.mp hmem with h | h
    · exact htailL z hz h
    · exact htailR z hz h
  by_cases hEq : Formula.ob φ₁ ψ₁ = Formula.ob θ χ
  · -- the right principal is the cut formula: retained cut on θ and re-fired D₁
    have hφ : φ₁ = θ := by injection hEq with hφ _
    have hΓ : ∀ x, x ∈ (φ₁ :: ΓR) ↔ x ∈ (θ :: ΓR) := by
      intro x; simp [hφ]
    have hΔ : ∀ x, x ∈ ([] : List Formula) ↔ x ∈ ([] : List Formula) := fun _ => Iff.rfl
    let R1' : SDer true (θ :: ΓR) [] := SDer.congr R1 hΓ hΔ
    have hclR1' : SatCl R1' := by
      dsimp only [R1']; exact satCl_congr R1 hclR1 hΓ hΔ
    have hncR1' : ∀ b ∈ sub θ, NoCopy b R1' := fun b hb => by
      dsimp only [R1']; exact NoCopy_congr R1 (hncR1 b hb) hΓ hΔ
    have hnR1' : NoCopyAll S R1' := by
      dsimp only [R1']; exact noCopyAll_congr R1 hnR1 hΓ hΔ
    let hmerge : SDer true (φ :: ΓL ++ ΓR) [] := SDer.merge L1 R1'
    have hmerge_k : scrk hmerge ≤ k := by
      dsimp only [hmerge, R1']
      rw [scrk_merge, scrk_congr]; omega
    have hmerge_cl : SatCl hmerge := by
      dsimp only [hmerge]
      exact satCl_merge (fun b hb => ⟨hncL1 b hb, hncR1' b hb⟩) hclL1 hclR1'
    have hmerge_n : NoCopyAll S hmerge := by
      dsimp only [hmerge]
      exact (noCopyAll_merge_iff L1 R1').mpr ⟨hnL1, hnR1'⟩
    let t : SDer true Γ Δ := SDer.sD1 (Δ := Δ) h1L hsubΓ hmerge
    refine ⟨t, ?_, ?_⟩
    · dsimp only [t]; rw [scrk_sD1]; exact hmerge_k
    · refine ⟨?_, ?_⟩
      · dsimp only [t]; exact (satCl_sD1).mpr hmerge_cl
      · intro z hz
        dsimp only [t]
        exact (noCopy_sD1_iff).mpr ⟨hTail z hz, hmerge_n z hz⟩
  · -- the right principal is some other obligation: re-fire D₁ over its own tail
    have hmem : Formula.ob φ₁ ψ₁ ∈ Γ := mem_of_cons_of_ne h1R hEq
    let t : SDer true Γ Δ := SDer.sD1 (Δ := Δ) hmem hsubR' R1
    refine ⟨t, ?_, ?_⟩
    · dsimp only [t]; rw [scrk_sD1]; exact hRk
    · refine ⟨?_, ?_⟩
      · dsimp only [t]; exact (satCl_sD1).mpr hclR1
      · intro z hz
        dsimp only [t]
        exact (noCopy_sD1_iff).mpr ⟨((noCopy_sD1_iff).mp (hnR z hz)).1,
          ((noCopy_sD1_iff).mp (hnR z hz)).2⟩

/-! ## The `Mon`/`D₂` obligation-root pair, unconditionally -/

theorem cutDeletion_of_principal_mon_d2 {k : Nat} {S : List Formula}
    {Γ Δ : List Formula} {a : Formula} {φ ψ θ χ φ₂ ψ₂ θ₂ χ₂ : Formula}
    {ΓL ΓR : List Formula}
    (hc : (true : Bool) = true)
    (ha : a = Formula.ob θ χ)
    (h1L : Formula.ob φ ψ ∈ Γ)
    (h2L : Formula.ob θ χ ∈ a :: Δ)
    (hsubL : ∀ z ∈ ΓL, z ∈ boxes Γ)
    (L1 : SDer true (φ :: ΓL) [θ]) (L2 : SDer true (ψ :: ΓL) [χ])
    (L3 : SDer true (χ :: ΓL) [ψ])
    (h1R : Formula.ob φ₂ ψ₂ ∈ a :: Γ)
    (h2R : Formula.ob θ₂ χ₂ ∈ a :: Γ)
    (hsubR : ∀ z ∈ ΓR, z ∈ boxes (a :: Γ))
    (R1 : SDer true (φ₂ :: θ₂ :: ΓR) [])
    (R2 : SDer true (ψ₂ :: ΓR) [χ₂])
    (R3 : SDer true (χ₂ :: ΓR) [ψ₂])
    (hS : SatClS S (SDer.sCut hc
      (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sD2 (Δ := Δ) h1R h2R hsubR R1 R2 R3)))
    (hL : scrk (SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3) ≤ k)
    (hR : scrk (SDer.sD2 (Δ := Δ) h1R h2R hsubR R1 R2 R3) ≤ k)
    (hrank : rank a = k + 1) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  subst ha
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hclos, hclL, hclR⟩ :=
    (satCl_cut hc (SDer.sMon (Δ := Formula.ob θ χ :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sD2 (Δ := Δ) h1R h2R hsubR R1 R2 R3)).mp hcl
  obtain ⟨hnL, hnR⟩ :=
    (noCopyAll_cut_iff hc (SDer.sMon (Δ := Formula.ob θ χ :: Δ) h1L h2L hsubL L1 L2 L3)
      (SDer.sD2 (Δ := Δ) h1R h2R hsubR R1 R2 R3)).mp hn
  obtain ⟨hclL1, hclL2, hclL3⟩ := (satCl_sMon).mp hclL
  obtain ⟨hclR1, hclR2, hclR3⟩ := (satCl_sD2).mp hclR
  have hLk : max (scrk L1) (max (scrk L2) (scrk L3)) ≤ k := by
    rwa [scrk_sMon] at hL
  have hRk : max (scrk R1) (max (scrk R2) (scrk R3)) ≤ k := by
    rwa [scrk_sD2] at hR
  have hθ : rank θ ≤ k := by rw [rank_ob] at hrank; omega
  have hχ : rank χ ≤ k := by rw [rank_ob] at hrank; omega
  have htailL : ∀ z ∈ S, z ∉ ΓL := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).1
  have htailR : ∀ z ∈ S, z ∉ ΓR := fun z hz =>
    ((noCopy_sD2_iff).mp (hnR z hz)).1
  have hnL1 : NoCopyAll S L1 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).2.1
  have hnL2 : NoCopyAll S L2 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).2.2.1
  have hnL3 : NoCopyAll S L3 := fun z hz =>
    ((noCopy_sMon_iff).mp (hnL z hz)).2.2.2
  have hnR1 : NoCopyAll S R1 := fun z hz =>
    ((noCopy_sD2_iff).mp (hnR z hz)).2.1
  have hnR2 : NoCopyAll S R2 := fun z hz =>
    ((noCopy_sD2_iff).mp (hnR z hz)).2.2.1
  have hnR3 : NoCopyAll S R3 := fun z hz =>
    ((noCopy_sD2_iff).mp (hnR z hz)).2.2.2
  have hncL1 : ∀ b ∈ sub θ, NoCopy b L1 := fun b hb =>
    (noCopy_sMon_iff).mp (hclos b (sub_ob_left hb)).1 |>.2.1
  have hncL2 : ∀ b ∈ sub χ, NoCopy b L2 := fun b hb =>
    (noCopy_sMon_iff).mp (hclos b (sub_ob_right hb)).1 |>.2.2.1
  have hncL3 : ∀ b ∈ sub χ, NoCopy b L3 := fun b hb =>
    (noCopy_sMon_iff).mp (hclos b (sub_ob_right hb)).1 |>.2.2.2
  have hncR1 : ∀ b ∈ sub θ, NoCopy b R1 := fun b hb =>
    (noCopy_sD2_iff).mp (hclos b (sub_ob_left hb)).2 |>.2.1
  have hncR2 : ∀ b ∈ sub χ, NoCopy b R2 := fun b hb =>
    (noCopy_sD2_iff).mp (hclos b (sub_ob_right hb)).2 |>.2.2.1
  have hncR3 : ∀ b ∈ sub χ, NoCopy b R3 := fun b hb =>
    (noCopy_sD2_iff).mp (hclos b (sub_ob_right hb)).2 |>.2.2.2
  have hsubR' : ∀ z ∈ ΓR, z ∈ boxes Γ := fun z hz =>
    mem_boxes_cons_of_not_box (b := Formula.ob θ χ) rfl (hsubR z hz)
  have hsubΓ : ∀ z ∈ ΓL ++ ΓR, z ∈ boxes Γ := by
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · exact hsubL z hz
    · exact hsubR' z hz
  have hTail : ∀ z ∈ S, z ∉ ΓL ++ ΓR := by
    intro z hz hmem
    rcases List.mem_append.mp hmem with h | h
    · exact htailL z hz h
    · exact htailR z hz h
  have hΔnil : ∀ x, x ∈ ([] : List Formula) ↔ x ∈ ([] : List Formula) :=
    mem_self ([] : List Formula)
  by_cases h1eq : Formula.ob φ₂ ψ₂ = Formula.ob θ χ
  · by_cases h2eq : Formula.ob θ₂ χ₂ = Formula.ob θ χ
    · -- (a) both principals are the cut formula: retained D₁ on θ, θ
      have hφ : φ₂ = θ := by injection h1eq with hφ _
      have hψ : ψ₂ = χ := by injection h1eq with _ hψ
      have hθ₂ : θ₂ = θ := by injection h2eq with hθ₂ _
      have hχ₂ : χ₂ = χ := by injection h2eq with _ hχ₂
      have hΓR1 : ∀ x, x ∈ (φ₂ :: θ₂ :: ΓR) ↔ x ∈ (θ :: θ :: ΓR) := by
        intro x; simp [hφ, hθ₂]
      let R1' : SDer true (θ :: θ :: ΓR) [] := SDer.congr R1 hΓR1 hΔnil
      have hclR1' : SatCl R1' := by
        dsimp only [R1']; exact satCl_congr R1 hclR1 hΓR1 hΔnil
      have hncR1' : ∀ b ∈ sub θ, NoCopy b R1' := fun b hb => by
        dsimp only [R1']; exact NoCopy_congr R1 (hncR1 b hb) hΓR1 hΔnil
      have hnR1' : NoCopyAll S R1' := by
        dsimp only [R1']; exact noCopyAll_congr R1 hnR1 hΓR1 hΔnil
      let hinner : SDer true (φ :: ΓL ++ θ :: ΓR) [] := SDer.merge L1 R1'
      let hinner' : SDer true (θ :: φ :: (ΓL ++ ΓR)) [] :=
        SDer.congr hinner (fun z => mem_cons_append_cons z) (fun _ => Iff.rfl)
      let houter : SDer true (φ :: (ΓL ++ (φ :: (ΓL ++ ΓR)))) [] :=
        SDer.merge L1 hinner'
      let hprem : SDer true (φ :: ΓL ++ ΓR) [] :=
        SDer.mono houter (fun z hz => (mem_cons_append_dup z).mp hz) (fun _ hx => hx)
      let t : SDer true Γ Δ := SDer.sD1 (Δ := Δ) h1L hsubΓ hprem
      have hinner_cl : SatCl hinner := by
        dsimp only [hinner]
        exact satCl_merge (fun b hb => ⟨hncL1 b hb, hncR1' b hb⟩) hclL1 hclR1'
      have hinner'_cl : SatCl hinner' := by
        dsimp only [hinner']
        exact satCl_congr hinner hinner_cl (fun z => mem_cons_append_cons z)
          (fun _ => Iff.rfl)
      have hinner_n : NoCopyAll S hinner := by
        dsimp only [hinner]
        exact (noCopyAll_merge_iff L1 R1').mpr ⟨hnL1, hnR1'⟩
      have hinner'_n : NoCopyAll S hinner' := by
        dsimp only [hinner']
        exact noCopyAll_congr hinner hinner_n (fun z => mem_cons_append_cons z)
          (fun _ => Iff.rfl)
      have houter_cl : SatCl houter := by
        dsimp only [houter]
        exact satCl_merge (fun b hb => ⟨hncL1 b hb,
            by
              dsimp only [hinner']
              exact NoCopy_congr hinner
                ((noCopy_merge_iff L1 R1').mpr ⟨hncL1 b hb, hncR1' b hb⟩)
                (fun z => mem_cons_append_cons z) (fun _ => Iff.rfl)⟩)
          hclL1 hinner'_cl
      have houter_n : NoCopyAll S houter := by
        dsimp only [houter]
        exact (noCopyAll_merge_iff L1 hinner').mpr ⟨hnL1, hinner'_n⟩
      have hprem_cl : SatCl hprem := by
        dsimp only [hprem]
        exact satCl_mono houter houter_cl (fun z hz => (mem_cons_append_dup z).mp hz)
          (fun _ hx => hx)
      have hprem_n : NoCopyAll S hprem := by
        dsimp only [hprem]
        exact (noCopyAll_mono_iff houter _ _).mpr houter_n
      refine ⟨t, ?_, ?_⟩
      · dsimp only [t]; rw [scrk_sD1]
        dsimp only [hprem, houter, hinner', hinner, R1']
        rw [scrk_mono, scrk_merge, scrk_congr, scrk_merge, scrk_congr]
        omega
      · refine ⟨?_, ?_⟩
        · dsimp only [t]; exact (satCl_sD1).mpr hprem_cl
        · intro z hz
          dsimp only [t]
          exact (noCopy_sD1_iff).mpr ⟨hTail z hz, hprem_n z hz⟩
    · -- (b) first principal is the cut formula
      have hφ : φ₂ = θ := by injection h1eq with hφ _
      have hψ : ψ₂ = χ := by injection h1eq with _ hψ
      have h2mem : Formula.ob θ₂ χ₂ ∈ Γ := mem_of_cons_of_ne h2R h2eq
      have hΓR1 : ∀ x, x ∈ (φ₂ :: θ₂ :: ΓR) ↔ x ∈ (θ :: θ₂ :: ΓR) := by
        intro x; simp [hφ]
      have hΓR2 : ∀ x, x ∈ (ψ₂ :: ΓR) ↔ x ∈ (χ :: ΓR) := by
        intro x; simp [hψ]
      have hΔR3 : ∀ x, x ∈ ([ψ₂] : List Formula) ↔ x ∈ ([χ] : List Formula) := by
        intro x; simp [hψ]
      let R1' : SDer true (θ :: θ₂ :: ΓR) [] := SDer.congr R1 hΓR1 hΔnil
      let R2' : SDer true (χ :: ΓR) [χ₂] := SDer.congr R2 hΓR2 (mem_self ([χ₂] : List Formula))
      let R3' : SDer true (χ₂ :: ΓR) [χ] := SDer.congr R3 (mem_self (χ₂ :: ΓR)) hΔR3
      have hclR1' : SatCl R1' := by
        dsimp only [R1']; exact satCl_congr R1 hclR1 hΓR1 hΔnil
      have hclR2' : SatCl R2' := by
        dsimp only [R2']; exact satCl_congr R2 hclR2 hΓR2 (mem_self ([χ₂] : List Formula))
      have hclR3' : SatCl R3' := by
        dsimp only [R3']; exact satCl_congr R3 hclR3 (mem_self (χ₂ :: ΓR)) hΔR3
      have hncR1' : ∀ b ∈ sub θ, NoCopy b R1' := fun b hb => by
        dsimp only [R1']; exact NoCopy_congr R1 (hncR1 b hb) hΓR1 hΔnil
      have hncR2' : ∀ b ∈ sub χ, NoCopy b R2' := fun b hb => by
        dsimp only [R2']; exact NoCopy_congr R2 (hncR2 b hb) hΓR2 (mem_self ([χ₂] : List Formula))
      have hncR3' : ∀ b ∈ sub χ, NoCopy b R3' := fun b hb => by
        dsimp only [R3']; exact NoCopy_congr R3 (hncR3 b hb) (mem_self (χ₂ :: ΓR)) hΔR3
      have hnR1' : NoCopyAll S R1' := by
        dsimp only [R1']; exact noCopyAll_congr R1 hnR1 hΓR1 hΔnil
      have hnR2' : NoCopyAll S R2' := by
        dsimp only [R2']; exact noCopyAll_congr R2 hnR2 hΓR2 (mem_self ([χ₂] : List Formula))
      have hnR3' : NoCopyAll S R3' := by
        dsimp only [R3']; exact noCopyAll_congr R3 hnR3 (mem_self (χ₂ :: ΓR)) hΔR3
      let hP1 : SDer true (φ :: θ₂ :: ΓL ++ ΓR) [] :=
        SDer.congr (SDer.merge L1 R1') (fun z => mem_cons_append_insert z)
          (fun _ => Iff.rfl)
      let hP2 : SDer true (ψ :: ΓL ++ ΓR) [χ₂] := SDer.merge L2 R2'
      let hP3 : SDer true (χ₂ :: ΓL ++ ΓR) [ψ] :=
        SDer.congr (SDer.merge R3' L3) (fun z => mem_cons_append_swap z)
          (fun _ => Iff.rfl)
      let t : SDer true Γ Δ :=
        SDer.sD2 (Γ := Γ) (Δ := Δ) (Γ₁ := ΓL ++ ΓR) h1L h2mem hsubΓ hP1 hP2 hP3
      have hP1_cl : SatCl hP1 := by
        dsimp only [hP1]
        exact satCl_congr (SDer.merge L1 R1')
          (satCl_merge (fun b hb => ⟨hncL1 b hb, hncR1' b hb⟩) hclL1 hclR1')
          (fun z => mem_cons_append_insert z) (fun _ => Iff.rfl)
      have hP2_cl : SatCl hP2 := by
        dsimp only [hP2]
        exact satCl_merge (fun b hb => ⟨hncL2 b hb, hncR2' b hb⟩) hclL2 hclR2'
      have hP3_cl : SatCl hP3 := by
        dsimp only [hP3]
        exact satCl_congr (SDer.merge R3' L3)
          (satCl_merge (fun b hb => ⟨hncR3' b hb, hncL3 b hb⟩) hclR3' hclL3)
          (fun z => mem_cons_append_swap z) (fun _ => Iff.rfl)
      have hP1_n : NoCopyAll S hP1 := by
        dsimp only [hP1]
        exact noCopyAll_congr (SDer.merge L1 R1')
          ((noCopyAll_merge_iff L1 R1').mpr ⟨hnL1, hnR1'⟩)
          (fun z => mem_cons_append_insert z) (fun _ => Iff.rfl)
      have hP2_n : NoCopyAll S hP2 := by
        dsimp only [hP2]
        exact (noCopyAll_merge_iff L2 R2').mpr ⟨hnL2, hnR2'⟩
      have hP3_n : NoCopyAll S hP3 := by
        dsimp only [hP3]
        exact noCopyAll_congr (SDer.merge R3' L3)
          ((noCopyAll_merge_iff R3' L3).mpr ⟨hnR3', hnL3⟩)
          (fun z => mem_cons_append_swap z) (fun _ => Iff.rfl)
      refine ⟨t, ?_, ?_⟩
      · dsimp only [t]; rw [scrk_sD2]
        dsimp only [hP1, hP3, hP2, R1', R2', R3']
        simp only [scrk_congr, scrk_merge]
        omega
      · refine ⟨?_, ?_⟩
        · dsimp only [t]; exact (satCl_sD2).mpr ⟨hP1_cl, hP2_cl, hP3_cl⟩
        · intro z hz
          dsimp only [t]
          exact (noCopy_sD2_iff).mpr ⟨hTail z hz, hP1_n z hz, hP2_n z hz, hP3_n z hz⟩
  · by_cases h2eq : Formula.ob θ₂ χ₂ = Formula.ob θ χ
    · -- (c) second principal is the cut formula
      have hθ₂ : θ₂ = θ := by injection h2eq with hθ₂ _
      have hχ₂ : χ₂ = χ := by injection h2eq with _ hχ₂
      have h1mem : Formula.ob φ₂ ψ₂ ∈ Γ := mem_of_cons_of_ne h1R h1eq
      have hΓR1a : ∀ x, x ∈ (φ₂ :: θ₂ :: ΓR) ↔ x ∈ (φ₂ :: θ :: ΓR) := by
        intro x; simp [hθ₂]
      have hΓR1b : ∀ x, x ∈ (φ₂ :: θ :: ΓR) ↔ x ∈ (θ :: φ₂ :: ΓR) :=
        fun x => mem_cons_append_swap_heads φ₂ θ ΓR x
      have hΓR1 : ∀ x, x ∈ (φ₂ :: θ₂ :: ΓR) ↔ x ∈ (θ :: φ₂ :: ΓR) :=
        fun x => (hΓR1a x).trans (hΓR1b x)
      have hΔR2 : ∀ x, x ∈ ([χ₂] : List Formula) ↔ x ∈ ([χ] : List Formula) := by
        intro x; simp [hχ₂]
      have hΓR3 : ∀ x, x ∈ (χ₂ :: ΓR) ↔ x ∈ (χ :: ΓR) := by
        intro x; simp [hχ₂]
      let R1' : SDer true (θ :: φ₂ :: ΓR) [] := SDer.congr R1 hΓR1 hΔnil
      let R2' : SDer true (ψ₂ :: ΓR) [χ] := SDer.congr R2 (mem_self (ψ₂ :: ΓR)) hΔR2
      let R3' : SDer true (χ :: ΓR) [ψ₂] := SDer.congr R3 hΓR3 (mem_self ([ψ₂] : List Formula))
      have hclR1' : SatCl R1' := by
        dsimp only [R1']; exact satCl_congr R1 hclR1 hΓR1 hΔnil
      have hclR2' : SatCl R2' := by
        dsimp only [R2']; exact satCl_congr R2 hclR2 (mem_self (ψ₂ :: ΓR)) hΔR2
      have hclR3' : SatCl R3' := by
        dsimp only [R3']; exact satCl_congr R3 hclR3 hΓR3 (mem_self ([ψ₂] : List Formula))
      have hncR1' : ∀ b ∈ sub θ, NoCopy b R1' := fun b hb => by
        dsimp only [R1']; exact NoCopy_congr R1 (hncR1 b hb) hΓR1 hΔnil
      have hncR2' : ∀ b ∈ sub χ, NoCopy b R2' := fun b hb => by
        dsimp only [R2']; exact NoCopy_congr R2 (hncR2 b hb) (mem_self (ψ₂ :: ΓR)) hΔR2
      have hncR3' : ∀ b ∈ sub χ, NoCopy b R3' := fun b hb => by
        dsimp only [R3']; exact NoCopy_congr R3 (hncR3 b hb) hΓR3 (mem_self ([ψ₂] : List Formula))
      have hnR1' : NoCopyAll S R1' := by
        dsimp only [R1']; exact noCopyAll_congr R1 hnR1 hΓR1 hΔnil
      have hnR2' : NoCopyAll S R2' := by
        dsimp only [R2']; exact noCopyAll_congr R2 hnR2 (mem_self (ψ₂ :: ΓR)) hΔR2
      have hnR3' : NoCopyAll S R3' := by
        dsimp only [R3']; exact noCopyAll_congr R3 hnR3 hΓR3 (mem_self ([ψ₂] : List Formula))
      let hP1 : SDer true (φ :: φ₂ :: ΓL ++ ΓR) [] :=
        SDer.congr (SDer.merge L1 R1') (fun z => mem_cons_append_insert z)
          (fun _ => Iff.rfl)
      let hP2 : SDer true (ψ :: ΓL ++ ΓR) [ψ₂] := SDer.merge L2 R3'
      let hP3 : SDer true (ψ₂ :: ΓL ++ ΓR) [ψ] :=
        SDer.congr (SDer.merge R2' L3) (fun z => mem_cons_append_swap z)
          (fun _ => Iff.rfl)
      let t : SDer true Γ Δ :=
        SDer.sD2 (Γ := Γ) (Δ := Δ) (Γ₁ := ΓL ++ ΓR) h1L h1mem hsubΓ hP1 hP2 hP3
      have hP1_cl : SatCl hP1 := by
        dsimp only [hP1]
        exact satCl_congr (SDer.merge L1 R1')
          (satCl_merge (fun b hb => ⟨hncL1 b hb, hncR1' b hb⟩) hclL1 hclR1')
          (fun z => mem_cons_append_insert z) (fun _ => Iff.rfl)
      have hP2_cl : SatCl hP2 := by
        dsimp only [hP2]
        exact satCl_merge (fun b hb => ⟨hncL2 b hb, hncR3' b hb⟩) hclL2 hclR3'
      have hP3_cl : SatCl hP3 := by
        dsimp only [hP3]
        exact satCl_congr (SDer.merge R2' L3)
          (satCl_merge (fun b hb => ⟨hncR2' b hb, hncL3 b hb⟩) hclR2' hclL3)
          (fun z => mem_cons_append_swap z) (fun _ => Iff.rfl)
      have hP1_n : NoCopyAll S hP1 := by
        dsimp only [hP1]
        exact noCopyAll_congr (SDer.merge L1 R1')
          ((noCopyAll_merge_iff L1 R1').mpr ⟨hnL1, hnR1'⟩)
          (fun z => mem_cons_append_insert z) (fun _ => Iff.rfl)
      have hP2_n : NoCopyAll S hP2 := by
        dsimp only [hP2]
        exact (noCopyAll_merge_iff L2 R3').mpr ⟨hnL2, hnR3'⟩
      have hP3_n : NoCopyAll S hP3 := by
        dsimp only [hP3]
        exact noCopyAll_congr (SDer.merge R2' L3)
          ((noCopyAll_merge_iff R2' L3).mpr ⟨hnR2', hnL3⟩)
          (fun z => mem_cons_append_swap z) (fun _ => Iff.rfl)
      refine ⟨t, ?_, ?_⟩
      · dsimp only [t]; rw [scrk_sD2]
        dsimp only [hP1, hP3, hP2, R1', R2', R3']
        simp only [scrk_congr, scrk_merge]
        omega
      · refine ⟨?_, ?_⟩
        · dsimp only [t]; exact (satCl_sD2).mpr ⟨hP1_cl, hP2_cl, hP3_cl⟩
        · intro z hz
          dsimp only [t]
          exact (noCopy_sD2_iff).mpr ⟨hTail z hz, hP1_n z hz, hP2_n z hz, hP3_n z hz⟩
    · -- (d) neither principal is the cut formula: re-fire over the own tail
      have h1mem : Formula.ob φ₂ ψ₂ ∈ Γ := mem_of_cons_of_ne h1R h1eq
      have h2mem : Formula.ob θ₂ χ₂ ∈ Γ := mem_of_cons_of_ne h2R h2eq
      let t : SDer true Γ Δ :=
        SDer.sD2 (Γ := Γ) (Δ := Δ) (Γ₁ := ΓR) h1mem h2mem hsubR' R1 R2 R3
      refine ⟨t, ?_, ?_⟩
      · dsimp only [t]; rw [scrk_sD2]; omega
      · refine ⟨?_, ?_⟩
        · dsimp only [t]; exact (satCl_sD2).mpr ⟨hclR1, hclR2, hclR3⟩
        · intro z hz
          dsimp only [t]
          exact (noCopy_sD2_iff).mpr ⟨htailR z hz, hnR1 z hz, hnR2 z hz, hnR3 z hz⟩


/-! ## 1. The three obligation-root pairs, exactly -/

/-- The boxed-context tail discipline: the component list `S` avoids every
boxed formula of the conclusion context `Γ`.  This is the condition the
*canonical* boxed-context reductions need; §4 exhibits a row where it fails. -/
def TailDiscipline (S Γ : List Formula) : Prop := ∀ z ∈ S, z ∉ boxes Γ

/-- **The `Mon`/`Mon` row.**  The left premise roots at `Mon` whose right
principal is the cut formula `a = O(θ/χ)`; the right premise roots at `Mon`
whose left principal `O(φ₁/ψ₁)` is propositionally the cut formula, with its
own left/right principals and premises recorded.  The equalities `ha` and
`hE` are exactly the propositional alignment the trace consumes. -/
def MonMonRow (Γ Δ : List Formula) (a : Formula)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (φ ψ θ χ φ₁ ψ₁ θ' χ' : Formula) (ΓL ΓR : List Formula)
    (ha : a = Formula.ob θ χ)
    (hE : Formula.ob φ₁ ψ₁ = a)
    (h1L : Formula.ob φ ψ ∈ Γ)
    (h2L : Formula.ob θ χ ∈ a :: Δ)
    (hsubL : ∀ z ∈ ΓL, z ∈ boxes Γ)
    (L1 : SDer true (φ :: ΓL) [θ])
    (L2 : SDer true (ψ :: ΓL) [χ])
    (L3 : SDer true (χ :: ΓL) [ψ])
    (h1R : Formula.ob φ₁ ψ₁ ∈ a :: Γ)
    (h2R : Formula.ob θ' χ' ∈ Δ)
    (hsubR : ∀ z ∈ ΓR, z ∈ boxes (a :: Γ))
    (R1 : SDer true (φ₁ :: ΓR) [θ'])
    (R2 : SDer true (ψ₁ :: ΓR) [χ'])
    (R3 : SDer true (χ' :: ΓR) [ψ₁]),
      L = SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3 ∧
      R = SDer.sMon (Δ := Δ) h1R h2R hsubR R1 R2 R3

/-- **The `Mon`/`D₁` row.**  The right premise roots at `D₁`; its principal
`O(φ₁/ψ₁)` may be the cut formula (then `φ₁ = θ`) or some other obligation of
`Γ`, and the closure theorem decides which. -/
def MonD1Row (Γ Δ : List Formula) (a : Formula)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (φ ψ θ χ φ₁ ψ₁ : Formula) (ΓL ΓR : List Formula)
    (ha : a = Formula.ob θ χ)
    (h1L : Formula.ob φ ψ ∈ Γ)
    (h2L : Formula.ob θ χ ∈ a :: Δ)
    (hsubL : ∀ z ∈ ΓL, z ∈ boxes Γ)
    (L1 : SDer true (φ :: ΓL) [θ])
    (L2 : SDer true (ψ :: ΓL) [χ])
    (L3 : SDer true (χ :: ΓL) [ψ])
    (h1R : Formula.ob φ₁ ψ₁ ∈ a :: Γ)
    (hsubR : ∀ z ∈ ΓR, z ∈ boxes (a :: Γ))
    (R1 : SDer true (φ₁ :: ΓR) []),
      L = SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3 ∧
      R = SDer.sD1 (Δ := Δ) h1R hsubR R1

/-- **The `Mon`/`D₂` row.**  Both `D₂` principals are recorded; the closure
theorem splits into the four configurations against the cut formula. -/
def MonD2Row (Γ Δ : List Formula) (a : Formula)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  ∃ (φ ψ θ χ φ₂ ψ₂ θ₂ χ₂ : Formula) (ΓL ΓR : List Formula)
    (ha : a = Formula.ob θ χ)
    (h1L : Formula.ob φ ψ ∈ Γ)
    (h2L : Formula.ob θ χ ∈ a :: Δ)
    (hsubL : ∀ z ∈ ΓL, z ∈ boxes Γ)
    (L1 : SDer true (φ :: ΓL) [θ])
    (L2 : SDer true (ψ :: ΓL) [χ])
    (L3 : SDer true (χ :: ΓL) [ψ])
    (h1R : Formula.ob φ₂ ψ₂ ∈ a :: Γ)
    (h2R : Formula.ob θ₂ χ₂ ∈ a :: Γ)
    (hsubR : ∀ z ∈ ΓR, z ∈ boxes (a :: Γ))
    (R1 : SDer true (φ₂ :: θ₂ :: ΓR) [])
    (R2 : SDer true (ψ₂ :: ΓR) [χ₂])
    (R3 : SDer true (χ₂ :: ΓR) [ψ₂]),
      L = SDer.sMon (Δ := a :: Δ) h1L h2L hsubL L1 L2 L3 ∧
      R = SDer.sD2 (Δ := Δ) h1R h2R hsubR R1 R2 R3

/-- The obligation-root pairs, as one predicate. -/
def ObligationRootPair (Γ Δ : List Formula) (a : Formula)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ) : Prop :=
  MonMonRow Γ Δ a L R ∨ MonD1Row Γ Δ a L R ∨ MonD2Row Γ Δ a L R

/-! ## 2. The row closures -/

/-- **The `Mon`/`Mon` row closes.**  From the row data and the parent cut's
`SatClS S`, the direct reduct re-fires `Mon` at the cut's own conclusion over
the merged premise tails `ΓL ++ ΓR`; no boxed-context tail discipline
is consumed. -/
theorem monMonRow_reduct {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (hrow : MonMonRow Γ Δ a L R) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨φ, ψ, θ, χ, φ₁, ψ₁, θ', χ', ΓL, ΓR, ha, hE, h1L, h2L, hsubL,
    L1, L2, L3, h1R, h2R, hsubR, R1, R2, R3, hLnode, hRnode⟩ := hrow
  rw [hLnode] at hS hL
  rw [hRnode] at hS hR
  exact cutDeletion_of_principal_mon_mon hc ha h1L h2L hsubL L1 L2 L3
    h1R hE h2R hsubR R1 R2 R3 hS hL hR hrank

/-- **The `Mon`/`D₁` row closes.** -/
theorem monD1Row_reduct {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (hrow : MonD1Row Γ Δ a L R) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨φ, ψ, θ, χ, φ₁, ψ₁, ΓL, ΓR, ha, h1L, h2L, hsubL,
    L1, L2, L3, h1R, hsubR, R1, hLnode, hRnode⟩ := hrow
  rw [hLnode] at hS hL
  rw [hRnode] at hS hR
  exact cutDeletion_of_principal_mon_d1 hc ha h1L h2L hsubL L1 L2 L3
    h1R hsubR R1 hS hL hR hrank

/-- **The `Mon`/`D₂` row closes.** -/
theorem monD2Row_reduct {k : Nat} {S : List Formula} {Γ Δ : List Formula}
    {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (hrow : MonD2Row Γ Δ a L R) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  obtain ⟨φ, ψ, θ, χ, φ₂, ψ₂, θ₂, χ₂, ΓL, ΓR, ha, h1L, h2L, hsubL,
    L1, L2, L3, h1R, h2R, hsubR, R1, R2, R3, hLnode, hRnode⟩ := hrow
  rw [hLnode] at hS hL
  rw [hRnode] at hS hR
  exact cutDeletion_of_principal_mon_d2 hc ha h1L h2L hsubL L1 L2 L3
    h1R h2R hsubR R1 R2 R3 hS hL hR hrank

/-- **Every obligation-root pair closes unconditionally**, at every rank and
component.  This is the row-level content of §2: the pairs need no tail
discipline once the merged tail is taken to be the union of the premises' own
tails. -/
theorem obligationRootPair_reduct {k : Nat} {S : List Formula}
    {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut hc L R)) (hL : scrk L ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (hrow : ObligationRootPair Γ Δ a L R) :
    ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t' := by
  rcases hrow with h | h | h
  · exact monMonRow_reduct hc L R hS hL hR hrank h
  · exact monD1Row_reduct hc L R hS hL hR hrank h
  · exact monD2Row_reduct hc L R hS hL hR hrank h

/-! ## 3. The canonical boxed-context discipline and the trace interface -/

/-- The canonical boxed tail `Γ₁^□ Γ₂^□` decomposes into the two premises'
canonical tails. -/
theorem tailDiscipline_append_iff {S Γ₁ Γ₂ : List Formula} :
    TailDiscipline S (Γ₁ ++ Γ₂) ↔ TailDiscipline S Γ₁ ∧ TailDiscipline S Γ₂ := by
  constructor
  · intro h
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · intro hmem
      exact h z hz (by rw [boxes_append]; exact List.mem_append_left _ hmem)
    · intro hmem
      exact h z hz (by rw [boxes_append]; exact List.mem_append_right _ hmem)
  · intro h z hz hmem
    rw [boxes_append] at hmem
    rcases List.mem_append.mp hmem with hmem | hmem
    · exact h.1 z hz hmem
    · exact h.2 z hz hmem

/-- **Where the discipline bites at the re-fired `Mon`.**  The canonical merged
`Mon` carries the component exactly when the three premise components do and
`S` avoids the merged boxed tail `Γ₁^□ Γ₂^□`. -/
theorem noCopyAll_smonMerged_iff {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Δ)
    (P1 : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) [θ])
    (P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    (NoCopyAll S (smonMerged (Δ := Δ) h1 h2 P1 P2 P3) ↔
      (∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂) ∧ NoCopyAll S P1 ∧
        NoCopyAll S P2 ∧ NoCopyAll S P3) := by
  constructor
  · intro hn
    exact ⟨fun z hz => (noCopy_sMon_iff).mp (hn z hz) |>.1,
      fun z hz => (noCopy_sMon_iff).mp (hn z hz) |>.2.1,
      fun z hz => (noCopy_sMon_iff).mp (hn z hz) |>.2.2.1,
      fun z hz => (noCopy_sMon_iff).mp (hn z hz) |>.2.2.2⟩
  · intro h z hz
    exact (noCopy_sMon_iff).mpr ⟨h.1 z hz, h.2.1 z hz, h.2.2.1 z hz, h.2.2.2 z hz⟩

/-- **Where the discipline bites at the re-fired `D₁`.** -/
theorem noCopyAll_sd1Merged_iff {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂)
    (P : SDer true (φ :: boxes Γ₁ ++ boxes Γ₂) []) :
    (NoCopyAll S (sd1Merged (Δ := Δ) h1 P) ↔
      (∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂) ∧ NoCopyAll S P) := by
  constructor
  · intro hn
    exact ⟨fun z hz => (noCopy_sD1_iff).mp (hn z hz) |>.1,
      fun z hz => (noCopy_sD1_iff).mp (hn z hz) |>.2⟩
  · intro h z hz
    exact (noCopy_sD1_iff).mpr ⟨h.1 z hz, h.2 z hz⟩

/-- **Where the discipline bites at the re-fired `D₂`.** -/
theorem noCopyAll_sd2Merged_iff {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} {S : List Formula}
    (h1 : Formula.ob φ ψ ∈ Γ₁ ++ Γ₂) (h2 : Formula.ob θ χ ∈ Γ₁ ++ Γ₂)
    (P1 : SDer true (φ :: θ :: boxes Γ₁ ++ boxes Γ₂) [])
    (P2 : SDer true (ψ :: boxes Γ₁ ++ boxes Γ₂) [χ])
    (P3 : SDer true (χ :: boxes Γ₁ ++ boxes Γ₂) [ψ]) :
    (NoCopyAll S (sd2Merged (Δ := Δ) h1 h2 P1 P2 P3) ↔
      (∀ z ∈ S, z ∉ boxes Γ₁ ++ boxes Γ₂) ∧ NoCopyAll S P1 ∧
        NoCopyAll S P2 ∧ NoCopyAll S P3) := by
  constructor
  · intro hn
    exact ⟨fun z hz => (noCopy_sD2_iff).mp (hn z hz) |>.1,
      fun z hz => (noCopy_sD2_iff).mp (hn z hz) |>.2.1,
      fun z hz => (noCopy_sD2_iff).mp (hn z hz) |>.2.2.1,
      fun z hz => (noCopy_sD2_iff).mp (hn z hz) |>.2.2.2⟩
  · intro h z hz
    exact (noCopy_sD2_iff).mpr ⟨h.1 z hz, h.2.1 z hz, h.2.2.1 z hz, h.2.2.2 z hz⟩

/-- **The `Mon`/`Mon` canonical trace, as `SatClS`.**  Under the boxed-tail
discipline the five-premise trace of `GbMDLNonRoot` carries rank, saturation and
the component: the canonical conditional closure of the pair. -/
theorem smonMon_trace_satClS {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ' χ' : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΔ₂ : Formula.ob θ' χ' ∈ Δ)
    (R1 : SDer true (θ :: boxes Γ₂) [θ'])
    (R2 : SDer true (χ :: boxes Γ₂) [χ'])
    (R3 : SDer true (χ' :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkL2 : scrk L2 ≤ k) (hcrkL3 : scrk L3 ≤ k)
    (hcrkR1 : scrk R1 ≤ k) (hcrkR2 : scrk R2 ≤ k) (hcrkR3 : scrk R3 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hclL1 : SatCl L1) (hclL2 : SatCl L2) (hclL3 : SatCl L3)
    (hclR1 : SatCl R1) (hclR2 : SatCl R2) (hclR3 : SatCl R3)
    (htail : TailDiscipline S (Γ₁ ++ Γ₂))
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatClS S t := by
  obtain ⟨hS₁, hS₂⟩ := tailDiscipline_append_iff.mp htail
  obtain ⟨t, hk', hcl', hn'⟩ := smon_mon_clash_trace hΓ₁ L1 L2 L3 hΔ₂ R1 R2 R3
    hk hcrkL1 hcrkL2 hcrkL3 hcrkR1 hcrkR2 hcrkR3 hc1 hc2 hc3
    hclL1 hclL2 hclL3 hclR1 hclR2 hclR3 hS₁ hS₂ hnL1 hnL2 hnL3 hnR1 hnR2 hnR3
  exact ⟨t, hk', hcl', hn'⟩

/-- **The `Mon`/`D₁` canonical trace, as `SatClS`.** -/
theorem smonD1_trace_satClS {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (R1 : SDer true (θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkR1 : scrk R1 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hclL1 : SatCl L1) (hclR1 : SatCl R1)
    (htail : TailDiscipline S (Γ₁ ++ Γ₂))
    (hnL1 : NoCopyAll S L1) (hnR1 : NoCopyAll S R1) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatClS S t := by
  obtain ⟨hS₁, hS₂⟩ := tailDiscipline_append_iff.mp htail
  obtain ⟨t, hk', hcl', hn'⟩ := smon_d1_clash_trace hΓ₁ L1 R1 hk hcrkL1 hcrkR1
    hc1 hclL1 hclR1 hS₁ hS₂ hnL1 hnR1
  exact ⟨t, hk', hcl', hn'⟩

/-- **The `Mon`/`D₂` canonical trace (second principal in the tail).** -/
theorem smonD2Mem_trace_satClS {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ θ₂ χ₂ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob θ₂ χ₂ ∈ Γ₂)
    (R1 : SDer true (θ :: θ₂ :: boxes Γ₂) [])
    (R2 : SDer true (χ :: boxes Γ₂) [χ₂])
    (R3 : SDer true (χ₂ :: boxes Γ₂) [χ])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkL2 : scrk L2 ≤ k) (hcrkL3 : scrk L3 ≤ k)
    (hcrkR1 : scrk R1 ≤ k) (hcrkR2 : scrk R2 ≤ k) (hcrkR3 : scrk R3 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hclL1 : SatCl L1) (hclL2 : SatCl L2) (hclL3 : SatCl L3)
    (hclR1 : SatCl R1) (hclR2 : SatCl R2) (hclR3 : SatCl R3)
    (htail : TailDiscipline S (Γ₁ ++ Γ₂))
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatClS S t := by
  obtain ⟨hS₁, hS₂⟩ := tailDiscipline_append_iff.mp htail
  obtain ⟨t, hk', hcl', hn'⟩ := smon_d2_clash_of_mem_trace hΓ₁ L1 L2 L3 hΓ₂
    R1 R2 R3 hk hcrkL1 hcrkL2 hcrkL3 hcrkR1 hcrkR2 hcrkR3 hc1 hc2 hc3
    hclL1 hclL2 hclL3 hclR1 hclR2 hclR3 hS₁ hS₂ hnL1 hnL2 hnL3 hnR1 hnR2 hnR3
  exact ⟨t, hk', hcl', hn'⟩

/-- **The `Mon`/`D₂` canonical trace (cut formula as second principal).** -/
theorem smonD2Second_trace_satClS {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ φ₂ ψ₂ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (L2 : SDer true (ψ :: boxes Γ₁) [χ])
    (L3 : SDer true (χ :: boxes Γ₁) [ψ])
    (hΓ₂ : Formula.ob φ₂ ψ₂ ∈ Γ₂)
    (R1 : SDer true (φ₂ :: θ :: boxes Γ₂) [])
    (R2 : SDer true (ψ₂ :: boxes Γ₂) [χ])
    (R3 : SDer true (χ :: boxes Γ₂) [ψ₂])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkL2 : scrk L2 ≤ k) (hcrkL3 : scrk L3 ≤ k)
    (hcrkR1 : scrk R1 ≤ k) (hcrkR2 : scrk R2 ≤ k) (hcrkR3 : scrk R3 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hc2 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L2 ∧ NoCopy b R2)
    (hc3 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L3 ∧ NoCopy b R3)
    (hclL1 : SatCl L1) (hclL2 : SatCl L2) (hclL3 : SatCl L3)
    (hclR1 : SatCl R1) (hclR2 : SatCl R2) (hclR3 : SatCl R3)
    (htail : TailDiscipline S (Γ₁ ++ Γ₂))
    (hnL1 : NoCopyAll S L1) (hnL2 : NoCopyAll S L2) (hnL3 : NoCopyAll S L3)
    (hnR1 : NoCopyAll S R1) (hnR2 : NoCopyAll S R2) (hnR3 : NoCopyAll S R3) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatClS S t := by
  obtain ⟨hS₁, hS₂⟩ := tailDiscipline_append_iff.mp htail
  obtain ⟨t, hk', hcl', hn'⟩ := smon_d2_clash_of_second_eq_trace hΓ₁ L1 L2 L3 hΓ₂
    R1 R2 R3 hk hcrkL1 hcrkL2 hcrkL3 hcrkR1 hcrkR2 hcrkR3 hc1 hc2 hc3
    hclL1 hclL2 hclL3 hclR1 hclR2 hclR3 hS₁ hS₂ hnL1 hnL2 hnL3 hnR1 hnR2 hnR3
  exact ⟨t, hk', hcl', hn'⟩

/-- **The `Mon`/`D₂` canonical trace (both principals the cut formula).** -/
theorem smonD2Eq_trace_satClS {k : Nat} {Γ₁ Γ₂ Δ : List Formula}
    {φ ψ θ χ : Formula} {S : List Formula}
    (hΓ₁ : Formula.ob φ ψ ∈ Γ₁)
    (L1 : SDer true (φ :: boxes Γ₁) [θ])
    (R1 : SDer true (θ :: θ :: boxes Γ₂) [])
    (hk : rank (Formula.ob θ χ) = k + 1)
    (hcrkL1 : scrk L1 ≤ k) (hcrkR1 : scrk R1 ≤ k)
    (hc1 : ∀ b ∈ sub (Formula.ob θ χ), NoCopy b L1 ∧ NoCopy b R1)
    (hclL1 : SatCl L1) (hclR1 : SatCl R1)
    (htail : TailDiscipline S (Γ₁ ++ Γ₂))
    (hnL1 : NoCopyAll S L1) (hnR1 : NoCopyAll S R1) :
    ∃ t : SDer true (Γ₁ ++ Γ₂) Δ, scrk t ≤ k ∧ SatClS S t := by
  obtain ⟨hS₁, hS₂⟩ := tailDiscipline_append_iff.mp htail
  obtain ⟨t, hk', hcl', hn'⟩ := smon_d2_clash_of_eq_trace hΓ₁ L1 R1 hk hcrkL1 hcrkR1
    hc1 hclL1 hclR1 hS₁ hS₂ hnL1 hnR1
  exact ⟨t, hk', hcl', hn'⟩



/-! ## 4. The discipline is not determined by the parent row -/

/-- The cut formula of the obstruction instance. -/
abbrev obA : Formula := Formula.ob (Formula.atom 0) (Formula.atom 1)

/-- The boxed formula whose presence in the conclusion context defeats the
canonical tail discipline. -/
abbrev obBox : Formula := Formula.box (Formula.atom 2)

/-- The left conclusion of the obstruction row. -/
abbrev obΓ : List Formula := [obA, obBox]

/-- The right conclusion of the obstruction row. -/
abbrev obΔ : List Formula := [obA]

/-- The component of the obstruction row: it contains the boxed formula. -/
abbrev obS : List Formula := [obBox]

def obL1 : SDer true [Formula.atom 0] [Formula.atom 0] := SDer.ax (p := 0) (by simp) (by simp)
def obL2 : SDer true [Formula.atom 1] [Formula.atom 1] := SDer.ax (p := 1) (by simp) (by simp)
def obL3 : SDer true [Formula.atom 1] [Formula.atom 1] := SDer.ax (p := 1) (by simp) (by simp)
def obR1 : SDer true [Formula.atom 0] [Formula.atom 0] := SDer.ax (p := 0) (by simp) (by simp)
def obR2 : SDer true [Formula.atom 1] [Formula.atom 1] := SDer.ax (p := 1) (by simp) (by simp)
def obR3 : SDer true [Formula.atom 1] [Formula.atom 1] := SDer.ax (p := 1) (by simp) (by simp)

/-- The left `Mon` premise of the obstruction row, over the empty tail. -/
def obL : SDer true obΓ (obA :: obΔ) :=
  SDer.sMon (Γ := obΓ) (Δ := obA :: obΔ) (Γ₁ := [])
    (φ := Formula.atom 0) (ψ := Formula.atom 1)
    (θ := Formula.atom 0) (χ := Formula.atom 1)
    (by simp [obΓ, obA]) (by simp [obΔ, obA]) (by simp)
    obL1 obL2 obL3

/-- The right `Mon` premise of the obstruction row, over the empty tail. -/
def obR : SDer true (obA :: obΓ) obΔ :=
  SDer.sMon (Γ := obA :: obΓ) (Δ := obΔ) (Γ₁ := [])
    (φ := Formula.atom 0) (ψ := Formula.atom 1)
    (θ := Formula.atom 0) (χ := Formula.atom 1)
    (by simp [obA]) (by simp [obΔ, obA]) (by simp)
    obR1 obR2 obR3

/-- The obstruction cut: a `Mon`/`Mon` obligation-root pair. -/
def obCut : SDer true obΓ obΔ := SDer.sCut rfl obL obR

theorem obL_scrk : scrk obL ≤ 0 := by
  rw [obL, scrk_sMon]
  simp [obL1, obL2, obL3]

theorem obR_scrk : scrk obR ≤ 0 := by
  rw [obR, scrk_sMon]
  simp [obR1, obR2, obR3]

theorem ob_rank : rank obA = 0 + 1 := by simp [obA, rank_ob]

/-- **The parent row carries `SatClS`.**  Every explicit tail is empty, so the
component is satisfied at the parent cut even though `S` meets `boxes obΓ`. -/
theorem obL_noCopy (b : Formula) : NoCopy b obL := by
  rw [obL]
  exact (noCopy_sMon_iff).mpr
    ⟨(by intro h; cases h),
     (by rw [obL1]; exact (noCopy_ax).mpr trivial),
     (by rw [obL2]; exact (noCopy_ax).mpr trivial),
     (by rw [obL3]; exact (noCopy_ax).mpr trivial)⟩

theorem obR_noCopy (b : Formula) : NoCopy b obR := by
  rw [obR]
  exact (noCopy_sMon_iff).mpr
    ⟨(by intro h; cases h),
     (by rw [obR1]; exact (noCopy_ax).mpr trivial),
     (by rw [obR2]; exact (noCopy_ax).mpr trivial),
     (by rw [obR3]; exact (noCopy_ax).mpr trivial)⟩

theorem obL_noCopyAll (S : List Formula) : NoCopyAll S obL :=
  fun z _ => obL_noCopy z

theorem obR_noCopyAll (S : List Formula) : NoCopyAll S obR :=
  fun z _ => obR_noCopy z

theorem obRow_satClS : SatClS obS obCut := by
  refine ⟨?_, ?_⟩
  · change SatCl (SDer.sCut rfl obL obR)
    rw [satCl_cut]
    refine ⟨?_, ?_, ?_⟩
    · intro b hb
      exact ⟨obL_noCopy b, obR_noCopy b⟩
    · rw [obL, satCl_sMon]
      exact ⟨by simp [SatCl, obL1], by simp [SatCl, obL2], by simp [SatCl, obL3]⟩
    · rw [obR, satCl_sMon]
      exact ⟨by simp [SatCl, obR1], by simp [SatCl, obR2], by simp [SatCl, obR3]⟩
  · change NoCopyAll obS (SDer.sCut rfl obL obR)
    rw [noCopyAll_cut_iff]
    exact ⟨obL_noCopyAll obS, obR_noCopyAll obS⟩

/-- **The canonical tail discipline fails on the row.**  `obBox ∈ S` and
`obBox ∈ boxes obΓ`, so `S` meets the canonical boxed tail. -/
theorem obTail_fails : ¬ TailDiscipline obS obΓ := by
  intro h
  exact h obBox (by simp [obS])
    (by rw [mem_boxes]; exact ⟨by simp [obΓ, obBox], rfl⟩)

/-- **The row data do not determine the discipline**: an inhabited `SatClS`
row at rank `0` on which `S ∩ boxes Γ ≠ ∅`. -/
theorem tailDiscipline_not_determined :
    SatClS obS obCut ∧ scrk obL ≤ 0 ∧ scrk obR ≤ 0 ∧ rank obA = 0 + 1 ∧
      ¬ TailDiscipline obS obΓ :=
  ⟨obRow_satClS, obL_scrk, obR_scrk, ob_rank, obTail_fails⟩

def obP1 : SDer true (Formula.atom 0 :: boxes obΓ ++ boxes obΓ) [Formula.atom 0] :=
  SDer.mono obL1 (fun x hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact List.mem_cons_self) (fun _ hx => hx)

def obP2 : SDer true (Formula.atom 1 :: boxes obΓ ++ boxes obΓ) [Formula.atom 1] :=
  SDer.mono obL2 (fun x hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact List.mem_cons_self) (fun _ hx => hx)

def obP3 : SDer true (Formula.atom 1 :: boxes obΓ ++ boxes obΓ) [Formula.atom 1] :=
  SDer.mono obL3 (fun x hx => by
    rw [List.mem_singleton] at hx
    subst hx
    exact List.mem_cons_self) (fun _ hx => hx)

/-- The canonical boxed-tail `Mon` reduct of the trace construction at the
obstruction row. -/
def obCanonical : SDer true (obΓ ++ obΓ) obΔ :=
  smonMerged (Δ := obΔ) (by simp [obΓ, obA]) (by simp [obΔ, obA])
    obP1 obP2 obP3

/-- **The canonical trace reduct fails the component on the row.**  Its
explicit tail is `boxes obΓ ++ boxes obΓ`, which contains `obBox ∈ S`; hence
`NoCopyAll obS` fails at the re-fired node.  This is the exact point where the
discipline bites, and why the canonical reduction needs it. -/
theorem obCanonical_not_noCopyAll : ¬ NoCopyAll obS obCanonical := by
  intro hn
  have hz : obBox ∈ boxes obΓ := by
    rw [mem_boxes]; exact ⟨by simp [obΓ, obBox], rfl⟩
  have hmem : obBox ∈ boxes obΓ ++ boxes obΓ := List.mem_append_left _ hz
  have hnc : NoCopy obBox (smonMerged (Δ := obΔ)
      (by simp [obΓ, obA]) (by simp [obΔ, obA]) obP1 obP2 obP3) := by
    have := hn obBox (by simp [obS])
    simpa only [obCanonical] using this
  exact ((noCopy_sMon_iff).mp (by simpa only [smonMerged] using hnc)).1 hmem

/-! ## 5. The frontier without the obligation-root pairs -/

open Scripture.Vedic.GbMDLFullElim
open Scripture.Vedic.GbMDLInnermost

/-- **The frontier with the obligation-root pairs removed.**  The residual
restricted to the instances that the contraction rows, the implication/box
principal rows and the three obligation-root pairs do not close. -/
def FrontierCutMinusObligation (k : Nat) : Prop :=
  ∀ (S : List Formula) {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true)
    (L : SDer true Γ (a :: Δ)) (R : SDer true (a :: Γ) Δ),
    SatClS S (SDer.sCut hc L R) → scrk L ≤ k → scrk R ≤ k → rank a = k + 1 →
      ¬ (DelCut L R ∧ AllDel L ∧ AllDel R) →
      a ∉ Γ → a ∉ Δ → ¬ PrincipalPairImpBox a L R →
      ¬ ObligationRootPair Γ Δ a L R →
        ∃ t' : SDer true Γ Δ, scrk t' ≤ k ∧ SatClS S t'

/-- **The refined frontier implies the endgame frontier.**  The only new case
is the obligation-root pair, closed unconditionally by
`obligationRootPair_reduct`. -/
theorem frontierCut_of_frontierCutMinusObligation
    (H : ∀ k, FrontierCutMinusObligation k) : ∀ k, FrontierCut k := by
  intro k S Γ Δ a hc L R hS hL hR hrank hnd haΓ haΔ hpp
  by_cases hob : ObligationRootPair Γ Δ a L R
  · exact obligationRootPair_reduct hc L R hS hL hR hrank hob
  · exact H k S hc L R hS hL hR hrank hnd haΓ haΔ hpp hob

/-- **The step from the refined frontier.** -/
theorem satClSStep_all_of_frontierMinusObligation
    (H : ∀ k, FrontierCutMinusObligation k) : ∀ k, SatClSStep k :=
  satClSStep_all_of_frontier (frontierCut_of_frontierCutMinusObligation H)

/-- **The refined frontier is exact.**  The component-carrying step for all
ranks is equivalent to the frontier without the obligation-root pairs. -/
theorem satClSStep_all_iff_frontierMinusObligation :
    (∀ k, SatClSStep k) ↔ (∀ k, FrontierCutMinusObligation k) := by
  constructor
  · intro H k S Γ Δ a hc L R hS hL hR hrank _ _ _ _ _
    have hcrk : scrk (SDer.sCut hc L R) ≤ k + 1 := by
      rw [scrk_sCut]; omega
    obtain ⟨t', ht', hS'⟩ := H k S (SDer.sCut hc L R) hS hcrk
    exact ⟨t', ht', hS'⟩
  · intro H
    exact satClSStep_all_of_frontierMinusObligation H

/-- The residual from the refined frontier. -/
theorem residualCut_of_frontierMinusObligation
    (H : ∀ k, FrontierCutMinusObligation k) : ∀ k, ResidualCut k :=
  residualCut_of_frontier (frontierCut_of_frontierCutMinusObligation H)

/-- The syntactic endgame from the refined frontier. -/
theorem gderiv_of_frontierMinusObligation
    (H : ∀ k, FrontierCutMinusObligation k) {S : List Formula}
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatClS S t) : GDeriv Γ Δ :=
  gderiv_of_frontier (frontierCut_of_frontierCutMinusObligation H) t h

/-- The syntactic endform from the refined frontier. -/
theorem gderiv_cut_elimination_of_frontierMinusObligation
    (H : ∀ k, FrontierCutMinusObligation k)
    {Γ Δ : List Formula} (t : SDer true Γ Δ) (h : SatCl t) : GDeriv Γ Δ :=
  gderiv_cut_elimination_of_frontier (frontierCut_of_frontierCutMinusObligation H) t h

end Scripture.Vedic.GbMDLObligationPairs