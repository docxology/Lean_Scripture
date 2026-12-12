import Scripture.Vedic.GbMDLBranchDecide

/-!
# Layer 3 — GbMDL: bounding the branch recursion's cut candidates

`GbMDLBranchDecide` refuted the naive **alphabet** closure: the forbidden list
`U` is contravariant in the canonical tails `keepNot U`, so
`BranchClosed U k Γ Δ → BranchClosed (U ++ sub Γ ++ sub Δ) k Γ Δ` is not a
theorem.  The correct parameter for the subformula analysis is instead a finite
**cut-candidate list** `A` constraining the `cut` constructor's formula.

This module defines that bounded recursion and settles what can be settled:

* `BranchClosedA A U k Γ Δ` — the same ten constructors as `BranchClosed`, but
  the `cut` constructor carries `a ∈ A`.
* `branchClosedA_mono_A` — the recursion is monotone in the candidate list (a
  wider bound is a weaker hypothesis);
  `branchClosed_of_branchClosedA` — it is inside the unbounded recursion;
  `branchClosedA_mono_rank`, `branchClosedA_mono` — monotonicity in the rank
  budget and in the contexts.

### The finiteness of each derivation's cut-candidate set

* `branchClosedA_exists_rank_bounded` — **every** `BranchClosed U k Γ Δ`
  derivation admits a bounded form whose candidate list is finite and contains
  only formulas of rank at most `k`; `branchClosedA_exists` drops the rank
  qualifier and `branchClosed_iff_exists_branchClosedA` records the equivalence
  `BranchClosed ↔ ∃ A, BranchClosedA A` at fixed instances.
* `leftBranch_candidates_finite` / `rightBranch_candidates_finite` — the same
  finiteness for the branch obligations: every branch has a finite candidate
  bound of rank at most its rank budget.

### The bounded recursion's exact derivational content

`CutsWithin A W` says the derivation `W` uses no cut outside `A`.

* `branchClosedA_sound` — a bounded witness is a real derivation whose cuts all
  lie in `A`.
* `branchClosedA_complete` — every derivation with cut rank `≤ k`, saturated,
  tail-disciplined against `U`, and cuts inside `A` is a bounded witness.
* `branchClosedA_iff_deriv` — the exact characterization:
  `BranchClosedA A U k Γ Δ ↔ ∃ W, CutsWithin A W ∧ scrk W ≤ k ∧ SatCl W ∧
  NoCopyAll U W`.
* `branchClosedA_of_cutFree` — any cut-free disciplined witness is a bounded
  witness for *every* candidate list (cut-freeness satisfies `CutsWithin` for
  free): the decidable `CutFree` criterion transplants into the bounded form
  with the empty candidate list.  With `leftBranch_of_branchClosedA` this
  composes back to the branch.

### The settled fragment: rank zero over atom/`⊥` contexts

* `branchClosedA_zero_atom_iff` (+ its `atomsOf`-bounded form and
  `branchClosedA_zero_atom_decidable`) — over atom/`⊥` contexts the bounded
  recursion at rank zero is exactly the initial-sequent test, *independently of
  the candidate list*.
* `branchClosed_zero_atom_nil_candidates` — **the uniform rank-zero normal
  form**: every rank-zero `BranchClosed` over atom/`⊥` contexts is a bounded
  witness with candidate list `[]`.  The cut candidates are not merely finite at
  rank zero over the fragment: they are unnecessary.
* `leftBranch_zero_atom_iff_branchClosedA` (+ dual,
  `leftBranch_zero_atom_bounded_decidable` / `rightBranch_zero_atom_bounded_decidable`)
  — the exact branch obligation on the fragment is a bounded witness at the
  empty candidate list, and is decided by the bounded recursion's `Decidable`
  instance.

### The obstruction to the subformula candidate list

The candidate list `alphabet U Γ Δ = U ++ subAll Γ ++ subAll Δ` cannot be
reached by preserving the derivation tree: `fresh_cut_holds` exhibits a
kernel-checked `BranchClosed [] 1 freshΓ freshΔ` whose top cut formula
`freshA = atom 0 → atom 1` lies *outside* `alphabet [] freshΓ freshΔ`
(`freshA_not_mem_alphabet`, `not_cutsWithin_alphabet_freshW`).  The mechanism is
exactly the cut's alphabet growth: `U ++ sub freshA` forbids `atom 0` and
`atom 1`, which erases the whole left context from the `→L`/`→R` tails; the
subformula closure of the cut formula, not a formula of the end sequent, is what
permits the step.  The escape is nevertheless *not* a counterexample to the
candidate bound: a cut-free reduct at the same sequent is a bounded witness for
the very same subformula list (`fresh_alphabet_normal_form`).

## What remains, exactly

The normalization `BranchClosed U k Γ Δ → BranchClosedA A U k Γ Δ` with a
**uniform** finite `A` computed from `U, Γ, Δ` — specifically
`A = alphabet U Γ Δ` — is not proved here and is *not* implied by the
derivation-dependent bound of §2.  The kernel-checked escape
`not_cutsWithin_alphabet_freshW` shows that tree preservation cannot supply it:
the bounded form of a derivation can require cut formulas outside the end
sequent's subformula closure.  The remaining step is a cut reduction of
"live-use" cuts on formulas outside `univ Γ Δ` under the tail discipline, of the
same shape as the residual `GbMDLEndgame.FrontierCut`; after it, `alphabet`
would bound the recursion uniformly.  Even then the exact criterion would not be
decided automatically: the bounded recursion is not a depth-bounded search,
because `→L`/`→R` can re-fire on a retained implication and grow the explicit
context, so termination must be supplied separately (the settled fragment has
it by the rank-zero atomic criterion).  Over the settled fragments (rank zero
over atom/`⊥` contexts, and the cut-free `NoBoxOb` fragment) the bound is landed:
`branchClosed_zero_atom_nil_candidates` needs no candidate at all, and
`branchClosedA_of_cutFree` lands the bounded form with any finite list.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLBranchBound

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLBranchGeneral
open Scripture.Vedic.GbMDLBranchDecide
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLEssentialRoot
open Scripture.Vedic.GbMDLLeafSeq4

/-! ## 1. The bounded recursion -/

/-- **The branch recursion with a bounded cut-candidate list.**  Identical to
`BranchClosed` constructor for constructor, except that the `cut` constructor's
formula must lie in the finite list `A`; the forbidden alphabet still grows by
`sub a` at the cut premises, so the tail discipline is exactly the unbounded
one. -/
inductive BranchClosedA (A : List Formula) :
    List Formula → Nat → List Formula → List Formula → Prop where
  /-- `⊥`-left. -/
  | bot {U : List Formula} {k : Nat} {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) :
      BranchClosedA A U k Γ Δ
  /-- The initial sequent. -/
  | ax {U : List Formula} {k : Nat} {Γ Δ : List Formula} {p : Nat}
      (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ) :
      BranchClosedA A U k Γ Δ
  /-- `→L` at an implication of the left context, over the canonical tail. -/
  | impL {U : List Formula} {k : Nat} {Γ Δ : List Formula} {x y : Formula}
      (hm : Formula.imp x y ∈ Γ)
      (h1 : BranchClosedA A U k (keepNot U Γ) (x :: Δ))
      (h2 : BranchClosedA A U k (y :: keepNot U Γ) Δ) :
      BranchClosedA A U k Γ Δ
  /-- `→R` at an implication of the right context, over the canonical tail. -/
  | impR {U : List Formula} {k : Nat} {Γ Δ : List Formula} {x y : Formula}
      (hm : Formula.imp x y ∈ Δ)
      (h0 : BranchClosedA A U k (x :: Γ) (y :: keepNot U Δ)) :
      BranchClosedA A U k Γ Δ
  /-- `4` at a boxed right-context formula, over the canonical boxed tail. -/
  | four {U : List Formula} {k : Nat} {Γ Δ : List Formula} {b : Formula}
      (hm : Formula.box b ∈ Δ)
      (h0 : BranchClosedA A U k (keepNot U (boxes Γ)) [b]) :
      BranchClosedA A U k Γ Δ
  /-- `T` at a boxed left-context formula, over the canonical tail. -/
  | t {U : List Formula} {k : Nat} {Γ Δ : List Formula} {b : Formula}
      (hm : Formula.box b ∈ Γ)
      (h0 : BranchClosedA A U k (b :: keepNot U Γ) Δ) :
      BranchClosedA A U k Γ Δ
  /-- `Mon` at a pair of obligations, over the canonical boxed tail. -/
  | mon {U : List Formula} {k : Nat} {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
      (h1' : BranchClosedA A U k (φ :: keepNot U (boxes Γ)) [θ])
      (h2' : BranchClosedA A U k (ψ :: keepNot U (boxes Γ)) [χ])
      (h3' : BranchClosedA A U k (χ :: keepNot U (boxes Γ)) [ψ]) :
      BranchClosedA A U k Γ Δ
  /-- `D₁` at an obligation of the left context. -/
  | d1 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {φ ψ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ)
      (h0 : BranchClosedA A U k (φ :: keepNot U (boxes Γ)) []) :
      BranchClosedA A U k Γ Δ
  /-- `D₂` at two obligations of the left context. -/
  | d2 {U : List Formula} {k : Nat} {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
      (h0 : BranchClosedA A U k (φ :: θ :: keepNot U (boxes Γ)) [])
      (h1' : BranchClosedA A U k (ψ :: keepNot U (boxes Γ)) [χ])
      (h2' : BranchClosedA A U k (χ :: keepNot U (boxes Γ)) [ψ]) :
      BranchClosedA A U k Γ Δ
  /-- The cut rule, with the cut formula drawn from the candidate list. -/
  | cut {U : List Formula} {k : Nat} {Γ Δ : List Formula} {a : Formula}
      (hA : a ∈ A)
      (hrank : rank a ≤ k)
      (h1 : BranchClosedA A (U ++ sub a) k Γ (a :: Δ))
      (h2 : BranchClosedA A (U ++ sub a) k (a :: Γ) Δ) :
      BranchClosedA A U k Γ Δ

/-! ## 2. The candidate list is a weakening -/

/-- **A wider candidate list is a weaker hypothesis.** -/
theorem branchClosedA_mono_A {A A' : List Formula} {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} (h : BranchClosedA A U k Γ Δ)
    (hsub : ∀ z ∈ A, z ∈ A') :
    BranchClosedA A' U k Γ Δ := by
  induction h with
  | bot hb => exact .bot hb
  | ax hp hq => exact .ax hp hq
  | impL hm h1 h2 ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm h0 ih0 => exact .impR hm ih0
  | four hm h0 ih0 => exact .four hm ih0
  | t hm h0 ih0 => exact .t hm ih0
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 h0 ih0 => exact .d1 h1 ih0
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 => exact .d2 h1 h2 ih0 ih1 ih2
  | cut hA hrank h1 h2 ih1 ih2 =>
      rename_i Uc kc Gc Dc ac
      exact .cut (hsub ac hA) hrank ih1 ih2

/-- The left append of a candidate list is wider. -/
theorem branchClosedA_mono_A_append_left {A B : List Formula} {U : List Formula}
    {k : Nat} {Γ Δ : List Formula} (h : BranchClosedA A U k Γ Δ) :
    BranchClosedA (A ++ B) U k Γ Δ :=
  branchClosedA_mono_A h (fun _ hz => List.mem_append_left _ hz)

/-- The right append of a candidate list is wider. -/
theorem branchClosedA_mono_A_append_right {A B : List Formula} {U : List Formula}
    {k : Nat} {Γ Δ : List Formula} (h : BranchClosedA B U k Γ Δ) :
    BranchClosedA (A ++ B) U k Γ Δ :=
  branchClosedA_mono_A h (fun _ hz => List.mem_append_right _ hz)

/-- **The bounded recursion is inside the unbounded one.** -/
theorem branchClosed_of_branchClosedA {A : List Formula} {U : List Formula}
    {k : Nat} {Γ Δ : List Formula} (h : BranchClosedA A U k Γ Δ) :
    BranchClosed U k Γ Δ := by
  induction h with
  | bot hb => exact .bot hb
  | ax hp hq => exact .ax hp hq
  | impL hm h1 h2 ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm h0 ih0 => exact .impR hm ih0
  | four hm h0 ih0 => exact .four hm ih0
  | t hm h0 ih0 => exact .t hm ih0
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 h0 ih0 => exact .d1 h1 ih0
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 => exact .d2 h1 h2 ih0 ih1 ih2
  | cut hA hrank h1 h2 ih1 ih2 => exact .cut hrank ih1 ih2

/-- **The bounded recursion is monotone in the rank budget.** -/
theorem branchClosedA_mono_rank {A : List Formula} {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} (h : BranchClosedA A U k Γ Δ) :
    ∀ {k' : Nat}, k ≤ k' → BranchClosedA A U k' Γ Δ := by
  induction h with
  | bot hb => intro k' _; exact .bot hb
  | ax hp hq => intro k' _; exact .ax hp hq
  | impL hm h1 h2 ih1 ih2 => intro k' hk; exact .impL hm (ih1 hk) (ih2 hk)
  | impR hm h0 ih0 => intro k' hk; exact .impR hm (ih0 hk)
  | four hm h0 ih0 => intro k' hk; exact .four hm (ih0 hk)
  | t hm h0 ih0 => intro k' hk; exact .t hm (ih0 hk)
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      intro k' hk; exact .mon h1 h2 (ih1 hk) (ih2 hk) (ih3 hk)
  | d1 h1 h0 ih0 => intro k' hk; exact .d1 h1 (ih0 hk)
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      intro k' hk; exact .d2 h1 h2 (ih0 hk) (ih1 hk) (ih2 hk)
  | cut hA hrank h1 h2 ih1 ih2 =>
      intro k' hk
      exact .cut hA (by omega) (ih1 hk) (ih2 hk)

/-- Successor form of the rank monotonicity. -/
theorem branchClosedA_succ {A : List Formula} {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} (h : BranchClosedA A U k Γ Δ) :
    BranchClosedA A U (k + 1) Γ Δ :=
  branchClosedA_mono_rank h (Nat.le_succ k)

/-- **The bounded recursion is monotone in the two contexts.** -/
theorem branchClosedA_mono {A : List Formula} {U : List Formula} {k : Nat}
    {Γ Δ Γ' Δ' : List Formula} (h : BranchClosedA A U k Γ Δ)
    (hΓ : ∀ z ∈ Γ, z ∈ Γ') (hΔ : ∀ z ∈ Δ, z ∈ Δ') :
    BranchClosedA A U k Γ' Δ' := by
  induction h generalizing Γ' Δ' with
  | bot hb => exact .bot (hΓ _ hb)
  | ax hp hq => exact .ax (hΓ _ hp) (hΔ _ hq)
  | impL hm h1 h2 ih1 ih2 =>
      refine .impL (hΓ _ hm) ?_ ?_
      · refine ih1 (keepNot_mono hΓ) ?_
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΔ _ hz)
      · refine ih2 ?_ hΔ
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keepNot_mono hΓ _ hz)
  | impR hm h0 ih0 =>
      refine .impR (hΔ _ hm) ?_
      refine ih0 ?_ ?_
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hΓ _ hz)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keepNot_mono hΔ _ hz)
  | four hm h0 ih0 =>
      refine .four (hΔ _ hm) ?_
      exact ih0 (keepNot_mono (boxes_mono hΓ)) (fun z hz => hz)
  | t hm h0 ih0 =>
      refine .t (hΓ _ hm) ?_
      refine ih0 ?_ hΔ
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (keepNot_mono hΓ _ hz)
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      refine .mon (hΓ _ h1) (hΔ _ h2) ?_ ?_ ?_
      · exact ih1 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
      · exact ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
      · exact ih3 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
  | d1 h1 h0 ih0 =>
      refine .d1 (hΓ _ h1) ?_
      exact ih0 (fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
        (fun z hz => hz)
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      refine .d2 (hΓ _ h1) (hΓ _ h2) ?_ ?_ ?_
      · exact ih0 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz)))
          (fun z hz => hz)
      · exact ih1 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
      · exact ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (keepNot_mono (boxes_mono hΓ) _ hz))
          (fun z hz => hz)
  | cut hA hrank h1 h2 ih1 ih2 =>
      exact .cut hA hrank
        (ih1 hΓ (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΔ _ hz)))
        (ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hΓ _ hz)) hΔ)

/-! ## 3. The cut-candidate set of a derivation is finite -/

theorem rank_bound_append {A B : List Formula} {k : Nat}
    (hA : ∀ z ∈ A, rank z ≤ k) (hB : ∀ z ∈ B, rank z ≤ k) :
    ∀ z ∈ A ++ B, rank z ≤ k := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact hA z hz
  · exact hB z hz

/-- **Every closed-form derivation has a finite bounded form**, and the
candidates can be taken among the formulas of rank at most `k` (the cut
constructor's rank budget).  The candidate list is assembled from the two
premises at a cut; it is the set of cut formulas actually used. -/
theorem branchClosedA_exists_rank_bounded {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} (h : BranchClosed U k Γ Δ) :
    ∃ A : List Formula, (∀ z ∈ A, rank z ≤ k) ∧ BranchClosedA A U k Γ Δ := by
  induction h with
  | bot hb => exact ⟨[], by intro z hz; simp at hz, .bot hb⟩
  | ax hp hq => exact ⟨[], by intro z hz; simp at hz, .ax hp hq⟩
  | impL hm h1 h2 ih1 ih2 =>
      obtain ⟨A1, hA1, h1'⟩ := ih1
      obtain ⟨A2, hA2, h2'⟩ := ih2
      exact ⟨A1 ++ A2, rank_bound_append hA1 hA2,
        .impL hm (branchClosedA_mono_A_append_left h1')
          (branchClosedA_mono_A_append_right h2')⟩
  | impR hm h0 ih0 =>
      obtain ⟨A0, hA0, h0'⟩ := ih0
      exact ⟨A0, hA0, .impR hm h0'⟩
  | four hm h0 ih0 =>
      obtain ⟨A0, hA0, h0'⟩ := ih0
      exact ⟨A0, hA0, .four hm h0'⟩
  | t hm h0 ih0 =>
      obtain ⟨A0, hA0, h0'⟩ := ih0
      exact ⟨A0, hA0, .t hm h0'⟩
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      obtain ⟨A1, hA1, h1''⟩ := ih1
      obtain ⟨A2, hA2, h2''⟩ := ih2
      obtain ⟨A3, hA3, h3''⟩ := ih3
      refine ⟨(A1 ++ A2) ++ A3, rank_bound_append (rank_bound_append hA1 hA2) hA3,
        .mon h1 h2 (branchClosedA_mono_A_append_left (branchClosedA_mono_A_append_left h1''))
          (branchClosedA_mono_A_append_left (branchClosedA_mono_A_append_right h2''))
          (branchClosedA_mono_A_append_right h3'')⟩
  | d1 h1 h0 ih0 =>
      obtain ⟨A0, hA0, h0'⟩ := ih0
      exact ⟨A0, hA0, .d1 h1 h0'⟩
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      obtain ⟨A0, hA0, h0''⟩ := ih0
      obtain ⟨A1, hA1, h1''⟩ := ih1
      obtain ⟨A2, hA2, h2''⟩ := ih2
      refine ⟨(A0 ++ A1) ++ A2, rank_bound_append (rank_bound_append hA0 hA1) hA2,
        .d2 h1 h2 (branchClosedA_mono_A_append_left (branchClosedA_mono_A_append_left h0''))
          (branchClosedA_mono_A_append_left (branchClosedA_mono_A_append_right h1''))
          (branchClosedA_mono_A_append_right h2'')⟩
  | cut hrank h1 h2 ih1 ih2 =>
      obtain ⟨A1, hA1, h1'⟩ := ih1
      obtain ⟨A2, hA2, h2'⟩ := ih2
      rename_i Uc kc Gc Dc ac
      refine ⟨ac :: (A1 ++ A2), ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · omega
        · exact rank_bound_append hA1 hA2 z hz
      · refine .cut (List.mem_cons_self) hrank ?_ ?_
        · exact branchClosedA_mono_A h1' (fun z hz =>
            List.mem_cons_of_mem _ (List.mem_append_left _ hz))
        · exact branchClosedA_mono_A h2' (fun z hz =>
            List.mem_cons_of_mem _ (List.mem_append_right _ hz))

/-- Every closed-form derivation admits a bounded form with a finite candidate
list. -/
theorem branchClosedA_exists {U : List Formula} {k : Nat} {Γ Δ : List Formula}
    (h : BranchClosed U k Γ Δ) :
    ∃ A : List Formula, BranchClosedA A U k Γ Δ := by
  obtain ⟨A, -, hA⟩ := branchClosedA_exists_rank_bounded h
  exact ⟨A, hA⟩

/-- **The bounded recursion cuts out exactly the derivations with bounded cut
formulas**: at every instance the unbounded closed form is equivalent to the
existence of a finite bound. -/
theorem branchClosed_iff_exists_branchClosedA {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} :
    BranchClosed U k Γ Δ ↔ ∃ A : List Formula, BranchClosedA A U k Γ Δ :=
  ⟨branchClosedA_exists, fun ⟨_, h⟩ => branchClosed_of_branchClosedA h⟩

/-! ## 4. The exact derivational content of the bounded recursion -/

/-- `CutsWithin A W`: the derivation `W` uses no cut formula outside the finite
list `A`. -/
def CutsWithin {c : Bool} : {Γ Δ : List Formula} → (A : List Formula) →
    SDer c Γ Δ → Prop
  | _, _, _, .ax _ _ => True
  | _, _, _, .botL _ => True
  | _, _, A, .sImpL _ _ s1 s2 => CutsWithin A s1 ∧ CutsWithin A s2
  | _, _, A, .sImpR _ _ s => CutsWithin A s
  | _, _, A, .sFour _ _ s => CutsWithin A s
  | _, _, A, .sT _ _ s => CutsWithin A s
  | _, _, A, .sMon _ _ _ s1 s2 s3 =>
      CutsWithin A s1 ∧ CutsWithin A s2 ∧ CutsWithin A s3
  | _, _, A, .sD1 _ _ s => CutsWithin A s
  | _, _, A, .sD2 _ _ _ s1 s2 s3 =>
      CutsWithin A s1 ∧ CutsWithin A s2 ∧ CutsWithin A s3
  | _, _, A, @SDer.sCut _ _ _ a _ s1 s2 =>
      a ∈ A ∧ CutsWithin A s1 ∧ CutsWithin A s2

/-- A cut-free derivation uses no cut formula outside any candidate list. -/
theorem cutsWithin_of_cutCount_zero {A : List Formula} :
    ∀ {Γ Δ : List Formula} (u : SDer true Γ Δ), cutCount u = 0 → CutsWithin A u
  | _, _, .ax _ _, _ => trivial
  | _, _, .botL _, _ => trivial
  | _, _, .sImpL _ _ s1 s2, h => by
      rw [cutCount_sImpL] at h
      exact ⟨cutsWithin_of_cutCount_zero s1 (by omega),
        cutsWithin_of_cutCount_zero s2 (by omega)⟩
  | _, _, .sImpR _ _ s, h => by
      rw [cutCount_sImpR] at h
      exact cutsWithin_of_cutCount_zero s h
  | _, _, .sFour _ _ s, h => by
      rw [cutCount_sFour] at h
      exact cutsWithin_of_cutCount_zero s h
  | _, _, .sT _ _ s, h => by
      rw [cutCount_sT] at h
      exact cutsWithin_of_cutCount_zero s h
  | _, _, .sMon _ _ _ s1 s2 s3, h => by
      rw [cutCount_sMon] at h
      exact ⟨cutsWithin_of_cutCount_zero s1 (by omega),
        cutsWithin_of_cutCount_zero s2 (by omega),
        cutsWithin_of_cutCount_zero s3 (by omega)⟩
  | _, _, .sD1 _ _ s, h => by
      rw [cutCount_sD1] at h
      exact cutsWithin_of_cutCount_zero s h
  | _, _, .sD2 _ _ _ s1 s2 s3, h => by
      rw [cutCount_sD2] at h
      exact ⟨cutsWithin_of_cutCount_zero s1 (by omega),
        cutsWithin_of_cutCount_zero s2 (by omega),
        cutsWithin_of_cutCount_zero s3 (by omega)⟩
  | _, _, @SDer.sCut _ _ _ a _ s1 s2, h => by
      rw [cutCount_sCut] at h
      omega

/-! ## 5. Soundness of the bounded recursion -/

/-- **Soundness of the bounded recursion.**  A bounded witness builds a real
derivation whose cut formulas all lie in the candidate list. -/
theorem branchClosedA_sound {A : List Formula} {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} (h : BranchClosedA A U k Γ Δ) :
    ∃ W : SDer true Γ Δ, CutsWithin A W ∧ scrk W ≤ k ∧ SatCl W ∧ NoCopyAll U W := by
  induction h with
  | bot hb =>
      exact ⟨SDer.botL hb, trivial, by simp, by simp [SatCl], fun b _ => by simp [NoCopy]⟩
  | ax hp hq =>
      exact ⟨SDer.ax hp hq, trivial, by simp, by simp [SatCl], fun b _ => by simp [NoCopy]⟩
  | impL hm h1 h2 ih1 ih2 =>
      obtain ⟨W1, hc1, hk1, hs1, hn1⟩ := ih1
      obtain ⟨W2, hc2, hk2, hs2, hn2⟩ := ih2
      refine ⟨SDer.sImpL hm (fun z hz => keepNot_sub hz) W1 W2, ⟨hc1, hc2⟩, ?_,
        (satCl_sImpL).mpr ⟨hs1, hs2⟩, ?_⟩
      · rw [scrk_sImpL]
        omega
      · intro b hb
        exact (noCopy_sImpL_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn1 b hb, hn2 b hb⟩
  | impR hm h0 ih0 =>
      obtain ⟨W0, hc0, hk0, hs0, hn0⟩ := ih0
      refine ⟨SDer.sImpR hm (fun z hz => keepNot_sub hz) W0, hc0, ?_,
        (satCl_sImpR).mpr hs0, ?_⟩
      · rw [scrk_sImpR]
        exact hk0
      · intro b hb
        exact (noCopy_sImpR_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | four hm h0 ih0 =>
      obtain ⟨W0, hc0, hk0, hs0, hn0⟩ := ih0
      refine ⟨SDer.sFour hm (fun z hz => keepNot_sub hz) W0, hc0, ?_,
        (satCl_sFour).mpr hs0, ?_⟩
      · rw [scrk_sFour]
        exact hk0
      · intro b hb
        exact (noCopy_sFour_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | t hm h0 ih0 =>
      obtain ⟨W0, hc0, hk0, hs0, hn0⟩ := ih0
      refine ⟨SDer.sT hm (fun z hz => keepNot_sub hz) W0, hc0, ?_,
        (satCl_sT).mpr hs0, ?_⟩
      · rw [scrk_sT]
        exact hk0
      · intro b hb
        exact (noCopy_sT_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | mon h1 h2 h1' h2' h3' ih1 ih2 ih3 =>
      obtain ⟨W1, hc1, hk1, hs1, hn1⟩ := ih1
      obtain ⟨W2, hc2, hk2, hs2, hn2⟩ := ih2
      obtain ⟨W3, hc3, hk3, hs3, hn3⟩ := ih3
      refine ⟨SDer.sMon h1 h2 (fun z hz => keepNot_sub hz) W1 W2 W3, ⟨hc1, hc2, hc3⟩, ?_,
        (satCl_sMon).mpr ⟨hs1, hs2, hs3⟩, ?_⟩
      · rw [scrk_sMon]
        omega
      · intro b hb
        exact (noCopy_sMon_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn1 b hb, hn2 b hb, hn3 b hb⟩
  | d1 h1 h0 ih0 =>
      obtain ⟨W0, hc0, hk0, hs0, hn0⟩ := ih0
      refine ⟨SDer.sD1 h1 (fun z hz => keepNot_sub hz) W0, hc0, ?_,
        (satCl_sD1).mpr hs0, ?_⟩
      · rw [scrk_sD1]
        exact hk0
      · intro b hb
        exact (noCopy_sD1_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb⟩
  | d2 h1 h2 h0 h1' h2' ih0 ih1 ih2 =>
      obtain ⟨W0, hc0, hk0, hs0, hn0⟩ := ih0
      obtain ⟨W1, hc1, hk1, hs1, hn1⟩ := ih1
      obtain ⟨W2, hc2, hk2, hs2, hn2⟩ := ih2
      refine ⟨SDer.sD2 h1 h2 (fun z hz => keepNot_sub hz) W0 W1 W2, ⟨hc0, hc1, hc2⟩, ?_,
        (satCl_sD2).mpr ⟨hs0, hs1, hs2⟩, ?_⟩
      · rw [scrk_sD2]
        omega
      · intro b hb
        exact (noCopy_sD2_iff (a := b)).mpr
          ⟨fun hmem => keepNot_not_mem hmem hb, hn0 b hb, hn1 b hb, hn2 b hb⟩
  | cut hA hrank h1 h2 ih1 ih2 =>
      obtain ⟨W1, hc1, hk1, hs1, hn1⟩ := ih1
      obtain ⟨W2, hc2, hk2, hs2, hn2⟩ := ih2
      refine ⟨SDer.sCut rfl W1 W2, ⟨hA, hc1, hc2⟩, ?_,
        (satCl_cut rfl W1 W2).mpr ⟨?_, hs1, hs2⟩,
        (noCopyAll_cut_iff rfl W1 W2).mpr ⟨?_, ?_⟩⟩
      · rw [scrk_sCut]
        omega
      · intro b hb
        exact ⟨hn1 b (List.mem_append_right _ hb), hn2 b (List.mem_append_right _ hb)⟩
      · intro b hb
        exact hn1 b (List.mem_append_left _ hb)
      · intro b hb
        exact hn2 b (List.mem_append_left _ hb)

/-! ## 6. Completeness of the bounded recursion -/

/-- **Completeness of the bounded recursion.**  Every derivation with cut rank
`≤ k`, saturated, tail-disciplined against `U`, and cut formulas inside `A`, is a
bounded witness.  The proof is the transposition of
`GbMDLBranchGeneral.branchClosed_complete` with the cut-candidate conjunct
threaded through; the `→L`/`→R` roots move their own tail into the canonical
`keepNot`, and the cut root spends its candidate membership `a ∈ A`. -/
theorem branchClosedA_complete :
    ∀ {Γ Δ : List Formula} (u : SDer true Γ Δ) (A U : List Formula) (k : Nat),
      CutsWithin A u → scrk u ≤ k → SatCl u → NoCopyAll U u →
        BranchClosedA A U k Γ Δ := by
  intro Γ Δ u
  induction u with
  | ax hp hq =>
      intro A U k _ _ _ _
      exact .ax hp hq
  | botL hb =>
      intro A U k _ _ _ _
      exact .bot hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ Γ₁ x y
      intro A U k hcuts hscrk hsat hnc
      have hcuts1 : CutsWithin A s1 := hcuts.1
      have hcuts2 : CutsWithin A s2 := hcuts.2
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sImpL] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sImpL] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_sImpL).mp hsat).1
      have hsat2 : SatCl s2 := ((satCl_sImpL).mp hsat).2
      have hnc1 : NoCopyAll U s1 :=
        fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hnc b hb)).2.1
      have hnc2 : NoCopyAll U s2 :=
        fun b hb => ((noCopy_sImpL_iff (a := b)).mp (hnc b hb)).2.2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U Γ₀ := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sImpL_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .impL hm ?_ ?_
      · exact branchClosedA_mono (ih1 A U k hcuts1 hscrk1 hsat1 hnc1) htail
          (fun z hz => hz)
      · exact branchClosedA_mono (ih2 A U k hcuts2 hscrk2 hsat2 hnc2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
  | sImpR hm hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Δ₁ x y
      intro A U k hcuts hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sImpR] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sImpR).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b hb => ((noCopy_sImpR_iff (a := b)).mp (hnc b hb)).2
      have htail : ∀ z ∈ Δ₁, z ∈ keepNot U Δ₀ := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sImpR_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .impR hm ?_
      exact branchClosedA_mono (ih0 A U k hcuts hscrk0 hsat0 hnc0)
        (fun z hz => hz)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htail z hz))
  | sFour hm hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Γ₁ b
      intro A U k hcuts hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sFour] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sFour).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b' hb' => ((noCopy_sFour_iff (a := b')).mp (hnc b' hb')).2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sFour_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .four hm ?_
      exact branchClosedA_mono (ih0 A U k hcuts hscrk0 hsat0 hnc0) htail
        (fun z hz => hz)
  | sT hm hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Γ₁ b
      intro A U k hcuts hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sT] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sT).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b' hb' => ((noCopy_sT_iff (a := b')).mp (hnc b' hb')).2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U Γ₀ := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sT_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .t hm ?_
      exact branchClosedA_mono (ih0 A U k hcuts hscrk0 hsat0 hnc0)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htail z hz))
        (fun z hz => hz)
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rename_i Γ₀ Δ₀ Γ₁ φ ψ θ χ
      intro A U k hcuts hscrk hsat hnc
      have hcuts1 : CutsWithin A s1 := hcuts.1
      have hcuts2 : CutsWithin A s2 := hcuts.2.1
      have hcuts3 : CutsWithin A s3 := hcuts.2.2
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sMon] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sMon] at hscrk; omega
      have hscrk3 : scrk s3 ≤ k := by rw [scrk_sMon] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_sMon).mp hsat).1
      have hsat2 : SatCl s2 := ((satCl_sMon).mp hsat).2.1
      have hsat3 : SatCl s3 := ((satCl_sMon).mp hsat).2.2
      have hnc1 : NoCopyAll U s1 :=
        fun b hb => ((noCopy_sMon_iff (a := b)).mp (hnc b hb)).2.1
      have hnc2 : NoCopyAll U s2 :=
        fun b hb => ((noCopy_sMon_iff (a := b)).mp (hnc b hb)).2.2.1
      have hnc3 : NoCopyAll U s3 :=
        fun b hb => ((noCopy_sMon_iff (a := b)).mp (hnc b hb)).2.2.2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sMon_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .mon h1 h2 ?_ ?_ ?_
      · exact branchClosedA_mono (ih1 A U k hcuts1 hscrk1 hsat1 hnc1)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
      · exact branchClosedA_mono (ih2 A U k hcuts2 hscrk2 hsat2 hnc2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
      · exact branchClosedA_mono (ih3 A U k hcuts3 hscrk3 hsat3 hnc3)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
  | sD1 h1 hsub s0 ih0 =>
      rename_i Γ₀ Δ₀ Γ₁ φ ψ
      intro A U k hcuts hscrk hsat hnc
      have hscrk0 : scrk s0 ≤ k := by rw [scrk_sD1] at hscrk; exact hscrk
      have hsat0 : SatCl s0 := (satCl_sD1).mp hsat
      have hnc0 : NoCopyAll U s0 :=
        fun b hb => ((noCopy_sD1_iff (a := b)).mp (hnc b hb)).2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sD1_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .d1 h1 ?_
      exact branchClosedA_mono (ih0 A U k hcuts hscrk0 hsat0 hnc0)
        (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htail z hz))
        (fun z hz => hz)
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rename_i Γ₀ Δ₀ Γ₁ φ ψ θ χ
      intro A U k hcuts hscrk hsat hnc
      have hcuts1 : CutsWithin A s1 := hcuts.1
      have hcuts2 : CutsWithin A s2 := hcuts.2.1
      have hcuts3 : CutsWithin A s3 := hcuts.2.2
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sD2] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sD2] at hscrk; omega
      have hscrk3 : scrk s3 ≤ k := by rw [scrk_sD2] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_sD2).mp hsat).1
      have hsat2 : SatCl s2 := ((satCl_sD2).mp hsat).2.1
      have hsat3 : SatCl s3 := ((satCl_sD2).mp hsat).2.2
      have hnc1 : NoCopyAll U s1 :=
        fun b hb => ((noCopy_sD2_iff (a := b)).mp (hnc b hb)).2.1
      have hnc2 : NoCopyAll U s2 :=
        fun b hb => ((noCopy_sD2_iff (a := b)).mp (hnc b hb)).2.2.1
      have hnc3 : NoCopyAll U s3 :=
        fun b hb => ((noCopy_sD2_iff (a := b)).mp (hnc b hb)).2.2.2
      have htail : ∀ z ∈ Γ₁, z ∈ keepNot U (boxes Γ₀) := fun z hz =>
        mem_keepNot.mpr ⟨hsub z hz,
          fun hzU => ((noCopy_sD2_iff (a := z)).mp (hnc z hzU)).1 hz⟩
      refine .d2 h1 h2 ?_ ?_ ?_
      · exact branchClosedA_mono (ih1 A U k hcuts1 hscrk1 hsat1 hnc1)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (htail z hz)))
          (fun z hz => hz)
      · exact branchClosedA_mono (ih2 A U k hcuts2 hscrk2 hsat2 hnc2)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
      · exact branchClosedA_mono (ih3 A U k hcuts3 hscrk3 hsat3 hnc3)
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (htail z hz))
          (fun z hz => hz)
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ a
      intro A U k hcuts hscrk hsat hnc
      have hA : a ∈ A := hcuts.1
      have hcuts1 : CutsWithin A s1 := hcuts.2.1
      have hcuts2 : CutsWithin A s2 := hcuts.2.2
      have hrank : rank a ≤ k := by
        rw [scrk_sCut] at hscrk
        omega
      have hscrk1 : scrk s1 ≤ k := by rw [scrk_sCut] at hscrk; omega
      have hscrk2 : scrk s2 ≤ k := by rw [scrk_sCut] at hscrk; omega
      have hsat1 : SatCl s1 := ((satCl_cut hc s1 s2).mp hsat).2.1
      have hsat2 : SatCl s2 := ((satCl_cut hc s1 s2).mp hsat).2.2
      have hnc1 : NoCopyAll (U ++ sub a) s1 := fun b hb =>
        (List.mem_append.mp hb).elim
          (fun hU => (noCopyAll_cut_iff hc s1 s2).mp hnc |>.1 b hU)
          (fun hsubA => ((satCl_cut hc s1 s2).mp hsat).1 b hsubA |>.1)
      have hnc2 : NoCopyAll (U ++ sub a) s2 := fun b hb =>
        (List.mem_append.mp hb).elim
          (fun hU => (noCopyAll_cut_iff hc s1 s2).mp hnc |>.2 b hU)
          (fun hsubA => ((satCl_cut hc s1 s2).mp hsat).1 b hsubA |>.2)
      exact .cut hA hrank (ih1 A (U ++ sub a) k hcuts1 hscrk1 hsat1 hnc1)
        (ih2 A (U ++ sub a) k hcuts2 hscrk2 hsat2 hnc2)

/-- **The exact characterization of the bounded recursion**: it is exactly the
existence of a real derivation with the same rank, saturation and tail
discipline whose cut formulas lie in the finite candidate list. -/
theorem branchClosedA_iff_deriv {A : List Formula} {U : List Formula} {k : Nat}
    {Γ Δ : List Formula} :
    BranchClosedA A U k Γ Δ ↔
      ∃ W : SDer true Γ Δ, CutsWithin A W ∧ scrk W ≤ k ∧ SatCl W ∧ NoCopyAll U W :=
  ⟨branchClosedA_sound, fun ⟨W, hcuts, hscrk, hsat, hnc⟩ =>
    branchClosedA_complete W A U k hcuts hscrk hsat hnc⟩

/-! ## 7. The cut-free transfer: the settled fragment needs no candidate -/

/-- **Any cut-free disciplined witness is a bounded witness for every candidate
list**, in particular for the empty one.  This transplants the decidable
`GbMDLLeafSeq4.CutFree` criterion into the bounded recursion; with
`leftBranch_of_branchClosedA` it transports back to the branch. -/
theorem branchClosedA_of_cutFree {A : List Formula} {U T Θ Ξ : List Formula}
    {k K : Nat} (hdisj : ∀ b ∈ U, b ∉ T) (hcf : CutFree T Θ Ξ K) :
    BranchClosedA A U k Θ Ξ := by
  obtain ⟨s, hcut, hdisc, -⟩ := cutFree_sound hcf
  refine branchClosedA_complete s A U k (cutsWithin_of_cutCount_zero s hcut) ?_
    (satCl_of_cutfree s hcut) ?_
  · rw [scrk_eq_zero_of_cutfree s hcut]
    omega
  · intro b hb
    exact hdisc b (hdisj b hb)

/-- The bounded recursion gives the branch obligation directly. -/
theorem leftBranch_of_branchClosedA {A : List Formula} {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : BranchClosedA A (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ)) :
    LeftBranch S k Γ Δ a c x y :=
  leftBranch_of_branchClosed (branchClosed_of_branchClosedA h)

/-- **Every left branch has a finite cut-candidate bound** of rank at most its
rank budget, by transposing the closed form and
`branchClosedA_exists_rank_bounded` through `branchClosed_of_leftBranch`. -/
theorem leftBranch_candidates_finite {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : LeftBranch S k Γ Δ a c x y) :
    ∃ A : List Formula, (∀ z ∈ A, rank z ≤ k) ∧
      BranchClosedA A (branchForbidden S a c) k (x :: Γ) (y :: c :: Δ) :=
  branchClosedA_exists_rank_bounded (branchClosed_of_leftBranch h)

/-- The dual finite cut-candidate bound for the right branch. -/
theorem rightBranch_candidates_finite {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula}
    (h : RightBranch S k Γ Δ a c x y) :
    ∃ A : List Formula, (∀ z ∈ A, rank z ≤ k) ∧
      BranchClosedA A (branchForbidden S a c) k (x :: c :: Γ) (y :: Δ) :=
  branchClosedA_exists_rank_bounded (branchClosed_of_rightBranch h)

/-- **The branch from the cut-free criterion through the bounded form** with any
finite candidate list: the settled-style criterion is a bounded witness at the
empty candidate list. -/
theorem leftBranch_of_cutFreeA {A : List Formula} {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a c x y : Formula} {T : List Formula} {K : Nat}
    (hdisj : ∀ b ∈ branchForbidden S a c, b ∉ T)
    (hcf : CutFree T (x :: Γ) (y :: c :: Δ) K) :
    LeftBranch S k Γ Δ a c x y :=
  leftBranch_of_branchClosedA (A := A) (branchClosedA_of_cutFree (A := A) hdisj hcf)

/-! ## 8. The settled fragment: rank zero over atom/`⊥` contexts -/

/-- **At rank zero over atom/`⊥` contexts the bounded recursion is exactly the
initial-sequent test, independently of the candidate list.**  The forward
direction is the unbounded atomic refutation (`branchClosedA` embeds into
`branchClosed`); the backward direction is the `bot`/`ax` leaves. -/
theorem branchClosedA_zero_atom_iff {A U Γ Δ : List Formula}
    (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    BranchClosedA A U 0 Γ Δ ↔
      (Formula.bot ∈ Γ ∨ ∃ p, Formula.atom p ∈ Γ ∧ Formula.atom p ∈ Δ) := by
  constructor
  · intro h
    exact (branchClosed_zero_atom_iff hΓ hΔ).mp (branchClosed_of_branchClosedA h)
  · rintro (hb | ⟨p, hp, hq⟩)
    · exact .bot hb
    · exact .ax hp hq

/-- The bounded criterion with the atomic quantifier read off the context. -/
theorem branchClosedA_zero_atom_iff_bounded {A U Γ Δ : List Formula}
    (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    BranchClosedA A U 0 Γ Δ ↔
      (Formula.bot ∈ Γ ∨ ∃ p, p ∈ atomsOf Γ ∧ Formula.atom p ∈ Δ) := by
  rw [branchClosedA_zero_atom_iff hΓ hΔ]
  constructor
  · rintro (hb | ⟨p, hp, hq⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨p, mem_atomsOf.mpr hp, hq⟩
  · rintro (hb | ⟨p, hp, hq⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨p, mem_atomsOf.mp hp, hq⟩

/-- **Uniform rank-zero normal form.**  Every rank-zero `BranchClosed` over
atom/`⊥` contexts is a bounded witness with the **empty** candidate list: at rank
zero over the fragment the cut candidates are not merely finite, they are
unnecessary. -/
theorem branchClosed_zero_atom_nil_candidates {U Γ Δ : List Formula}
    (h : BranchClosed U 0 Γ Δ) (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    BranchClosedA [] U 0 Γ Δ :=
  (branchClosedA_zero_atom_iff hΓ hΔ).mpr ((branchClosed_zero_atom_iff hΓ hΔ).mp h)

/-- Every other candidate list works as well at rank zero over the fragment. -/
theorem branchClosed_zero_atom_any_candidates {A U Γ Δ : List Formula}
    (h : BranchClosed U 0 Γ Δ) (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    BranchClosedA A U 0 Γ Δ :=
  branchClosedA_mono_A (branchClosed_zero_atom_nil_candidates h hΓ hΔ)
    (fun _ hz => by simp at hz)

/-- **The rank-zero atomic refutation, bounded form.** -/
theorem not_branchClosedA_zero_atom {A U Γ Δ : List Formula}
    (h : BranchClosedA A U 0 Γ Δ) (hΓ : AtomicList Γ) (hΔ : AtomicList Δ)
    (hbot : Formula.bot ∉ Γ)
    (hshare : ∀ p, Formula.atom p ∈ Γ → Formula.atom p ∉ Δ) : False := by
  rcases (branchClosedA_zero_atom_iff hΓ hΔ).mp h with hb | ⟨p, hp, hq⟩
  · exact hbot hb
  · exact hshare p hp hq

/-- **Decidability of the bounded recursion at rank zero over atom/`⊥`
contexts.** -/
def branchClosedA_zero_atom_decidable (A U Γ Δ : List Formula)
    (hΓ : AtomicList Γ) (hΔ : AtomicList Δ) :
    Decidable (BranchClosedA A U 0 Γ Δ) := by
  haveI : Decidable (∃ p, p ∈ atomsOf Γ ∧ Formula.atom p ∈ Δ) :=
    decidableExistsMem (atomsOf Γ) (fun p => Formula.atom p ∈ Δ) (fun p => inferInstance)
  exact decidable_of_iff _ (branchClosedA_zero_atom_iff_bounded hΓ hΔ).symm

/-- **The exact branch on the rank-zero atomic fragment is a bounded witness
with the empty candidate list**: the normal form of §8 composed with
`leftBranch_iff_branchClosed`. -/
theorem leftBranch_zero_atom_iff_branchClosedA {S : List Formula}
    {a c x y : Formula} {Γ Δ : List Formula}
    (hL : AtomicList (x :: Γ)) (hR : AtomicList (y :: c :: Δ)) :
    LeftBranch S 0 Γ Δ a c x y ↔
      BranchClosedA [] (branchForbidden S a c) 0 (x :: Γ) (y :: c :: Δ) := by
  rw [leftBranch_iff_branchClosed]
  exact ⟨fun h => branchClosed_zero_atom_nil_candidates h hL hR,
    fun h => branchClosed_of_branchClosedA h⟩

/-- The dual exact-branch statement on the rank-zero atomic fragment. -/
theorem rightBranch_zero_atom_iff_branchClosedA {S : List Formula}
    {a c x y : Formula} {Γ Δ : List Formula}
    (hL : AtomicList (x :: c :: Γ)) (hR : AtomicList (y :: Δ)) :
    RightBranch S 0 Γ Δ a c x y ↔
      BranchClosedA [] (branchForbidden S a c) 0 (x :: c :: Γ) (y :: Δ) := by
  rw [rightBranch_iff_branchClosed]
  exact ⟨fun h => branchClosed_zero_atom_nil_candidates h hL hR,
    fun h => branchClosed_of_branchClosedA h⟩

/-- **The decision procedure for the exact left branch** on the rank-zero
atomic fragment, through the bounded recursion at the empty candidate list. -/
def leftBranch_zero_atom_bounded_decidable {S : List Formula}
    {a c x y : Formula} {Γ Δ : List Formula}
    (hL : AtomicList (x :: Γ)) (hR : AtomicList (y :: c :: Δ)) :
    Decidable (LeftBranch S 0 Γ Δ a c x y) := by
  haveI := branchClosedA_zero_atom_decidable [] (branchForbidden S a c)
    (x :: Γ) (y :: c :: Δ) hL hR
  exact decidable_of_iff _ (leftBranch_zero_atom_iff_branchClosedA hL hR).symm

/-- The dual decision procedure for the exact right branch. -/
def rightBranch_zero_atom_bounded_decidable {S : List Formula}
    {a c x y : Formula} {Γ Δ : List Formula}
    (hL : AtomicList (x :: c :: Γ)) (hR : AtomicList (y :: Δ)) :
    Decidable (RightBranch S 0 Γ Δ a c x y) := by
  haveI := branchClosedA_zero_atom_decidable [] (branchForbidden S a c)
    (x :: c :: Γ) (y :: Δ) hL hR
  exact decidable_of_iff _ (rightBranch_zero_atom_iff_branchClosedA hL hR).symm

/-! ## 9. The obstruction to the subformula candidate list -/

/-- The cut formula of the escape instance: `atom 0 → atom 1`, a fresh
implication whose *subformula closure* is not contained in the end sequent's. -/
def freshA : Formula := Formula.imp (Formula.atom 0) (Formula.atom 1)

/-- The left context of the escape instance. -/
def freshΓ : List Formula := [Formula.atom 0, Formula.atom 1]

/-- The right context of the escape instance. -/
def freshΔ : List Formula := [Formula.imp (Formula.atom 2) (Formula.atom 2)]

theorem fresh_sub : sub freshA = [freshA, Formula.atom 0, Formula.atom 1] := by decide

/-- The mechanism: the cut's alphabet growth forbids `atom 0` and `atom 1`,
erasing the whole left context from the `→L` premise tail. -/
theorem fresh_keepNot_nil :
    keepNot ([] ++ sub freshA) (freshA :: freshΓ) = [] := by decide

/-- **A kernel-checked derivation with a cut on a formula outside the end
sequent's subformula closure.**  The top cut is on `freshA = atom 0 → atom 1`;
the premises are the `→R` and `→L` at `freshA`, and the `→L` premise's tail is
empty because `sub freshA` is forbidden. -/
theorem fresh_cut_holds : BranchClosed [] 1 freshΓ freshΔ := by
  refine BranchClosed.cut (a := freshA) (by decide) ?_ ?_
  · refine BranchClosed.impR (x := Formula.atom 0) (y := Formula.atom 1)
      (by decide) ?_
    rw [show keepNot ([] ++ sub freshA) (freshA :: freshΔ) = freshΔ from by decide]
    exact BranchClosed.ax (p := 1) (by decide) (by decide)
  · refine BranchClosed.impL (x := Formula.atom 0) (y := Formula.atom 1)
      (by decide) ?_ ?_
    · rw [fresh_keepNot_nil]
      refine BranchClosed.impR (x := Formula.atom 2) (y := Formula.atom 2)
        (by decide) ?_
      rw [show keepNot ([] ++ sub freshA) (Formula.atom 0 :: freshΔ) = freshΔ
      from by decide]
      exact BranchClosed.ax (p := 2) (by decide) (by decide)
    · rw [fresh_keepNot_nil]
      refine BranchClosed.impR (x := Formula.atom 2) (y := Formula.atom 2)
        (by decide) ?_
      rw [show keepNot ([] ++ sub freshA) freshΔ = freshΔ from by decide]
      exact BranchClosed.ax (p := 2) (by decide) (by decide)

/-- The escape cut formula is outside the subformula alphabet
`alphabet [] freshΓ freshΔ = subAll freshΓ ++ subAll freshΔ`. -/
theorem freshA_not_mem_alphabet : freshA ∉ alphabet [] freshΓ freshΔ := by decide

/-- The explicit derivation of the escape instance, with the top cut node. -/
abbrev freshW : SDer true freshΓ freshΔ :=
  SDer.sCut rfl
    (SDer.sImpR (x := Formula.atom 0) (y := Formula.atom 1)
      (Γ := freshΓ) (Δ := freshA :: freshΔ) (Δ₁ := freshΔ)
      (by decide) (by decide)
      (SDer.ax (p := 1) (by decide) (by decide)))
    (SDer.sImpL (x := Formula.atom 0) (y := Formula.atom 1)
      (Γ := freshA :: freshΓ) (Δ := freshΔ) (Γ₁ := [])
      (by decide) (by decide)
      (SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2)
        (Γ := []) (Δ := Formula.atom 0 :: freshΔ) (Δ₁ := [])
        (by decide) (by decide)
        (SDer.ax (p := 2) (by decide) (by decide)))
      (SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 2)
        (Γ := [Formula.atom 1]) (Δ := freshΔ) (Δ₁ := [])
        (by decide) (by decide)
        (SDer.ax (p := 2) (by decide) (by decide))))

/-- **Tree preservation cannot supply the subformula candidate list**: this
derivation's cut formula escapes `alphabet [] freshΓ freshΔ`. -/
theorem not_cutsWithin_alphabet_freshW :
    ¬ CutsWithin (alphabet [] freshΓ freshΔ) freshW := by
  intro h
  exact freshA_not_mem_alphabet h.1

/-- **The exact widening the identity tree needs**: adding the one escape
formula to the subformula alphabet bounds the derivation. -/
theorem fresh_tree_widening :
    CutsWithin (freshA :: alphabet [] freshΓ freshΔ) freshW ∧
      ¬ CutsWithin (alphabet [] freshΓ freshΔ) freshW := by
  refine ⟨?_, not_cutsWithin_alphabet_freshW⟩
  simp [CutsWithin, freshW, freshA, freshΓ, freshΔ, alphabet, subAll, sub]

/-- **The escape does not refute the candidate bound.**  The very same sequent
has a cut-free reduct, and hence a bounded witness for the subformula alphabet
itself: the candidate list can be smaller than the formulas one derivation
uses. -/
theorem fresh_alphabet_normal_form :
    BranchClosedA (alphabet [] freshΓ freshΔ) [] 1 freshΓ freshΔ := by
  refine BranchClosedA.impR (x := Formula.atom 2) (y := Formula.atom 2)
    (by decide) ?_
  rw [show keepNot ([] : List Formula) freshΔ = freshΔ from by decide]
  exact BranchClosedA.ax (p := 2) (by decide) (by decide)

/-- **The escape instance, packaged.**  The branch closed form holds at its own
alphabet with a cut on a formula outside the end sequent's subformula closure;
the identity tree misses the subformula candidate list; and the same sequent is
nevertheless bounded by that list through a cut-free reduct. -/
theorem fresh_cut_escape :
    BranchClosed [] 1 freshΓ freshΔ ∧
      freshA ∉ alphabet [] freshΓ freshΔ ∧
      ¬ CutsWithin (alphabet [] freshΓ freshΔ) freshW ∧
      BranchClosedA (alphabet [] freshΓ freshΔ) [] 1 freshΓ freshΔ :=
  ⟨fresh_cut_holds, freshA_not_mem_alphabet, not_cutsWithin_alphabet_freshW,
    fresh_alphabet_normal_form⟩

end Scripture.Vedic.GbMDLBranchBound
