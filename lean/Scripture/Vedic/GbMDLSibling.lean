import Scripture.Vedic.GbMDLCopyRows
import Scripture.Vedic.GbMDLCbB
import Scripture.Vedic.GbMDLCutRoot

/-!
# Layer 3 — GbMDL: the nested-cut rows' sibling closure — supply, fragments, exact deficit

`GbMDLCopyRows` reduced the two nested-cut copying rows (left `Cut`, right `Cut`)
at rank `k` to the residual at their two strictly smaller `a`-merge nodes plus the
*sibling closure* `NoCopyAll (sub b) R` (resp. `L`) at the grown component
`S ++ sub b`; it kernel-checked that the closure is necessary for the canonical
nested reduct (`rightCut_sibling_necessary`) and not implied by the row data
(`leftCut_sibling_needed`).  The residual is a *component* deficit, not a rank
step.  This module closes what is closable of that deficit and pins the rest.

## The exact row data

`leftCutRow_invariants` / `rightCutRow_invariants` unpack the row's single
hypothesis `SatClS S (sCut ⋯)` once: saturation and `S`-avoidance of all three
premises, the parent-side closure `sub a` at all three, and the inner-side
closure `sub b` at the inner cut's *own two premises*.  The gap is structural:
nothing in the row data mentions the sibling premise at `sub b`.  The only two
sources of `NoCopyAll (sub b)` of the sibling are

* the **parent-side closure** `sub a` of the row data, when `b ∈ sub a`
  (`sub_subset_of_mem_sub` shrinks `sub a` to `sub b`), and
* an **enriched component list** `S ⊇ sub b`, in particular the derivation's
  trace (`TraceOK S`), because `b` is an inner cut formula of the row
  (`coversSub_of_trace_left` / `coversSub_of_trace_right`).

Both are stated and composed with the row closures.

## What is proved

### §1. The component list that covers the sibling (`CoversSub`)

* `CoversSub S b` — `S` contains the whole subformula closure of `b`;
  `coversSub_of_mem_sub` extracts it from the parent-side closure when
  `b ∈ sub a`; `coversSub_of_trace_left` / `coversSub_of_trace_right` extract it
  from `TraceOK S` at either nested shape (the inner cut formula occurs in the
  trace).
* `noCopyAll_of_covers` — `NoCopyAll (sub b)` follows from `NoCopyAll S` once
  `S` covers `sub b`.

### §2. The sibling closure, supplied

* `leftCut_sibling_of_covers` / `rightCut_sibling_of_covers` — from the parent's
  `NoCopyAll S` and `CoversSub S b`.
* `leftCut_sibling_of_mem_sub` / `rightCut_sibling_of_mem_sub` — from the row's
  own `SatClS` when `b ∈ sub a` (`sub_subset_of_mem_sub`).
* `leftCut_sibling_of_trace` / `rightCut_sibling_of_trace` — from `TraceOK S`.

### §3. The exact row data (one unpacking per nested shape)

* `leftCutRow_invariants` / `rightCutRow_invariants` — the single row hypothesis
  `SatClS S (sCut ⋯)` unpacked once: saturation and `S`-avoidance of all three
  premises, the parent-side `sub a` closure at all three, and the inner-side
  `sub b` closure at the inner cut's own two premises.  The sibling premise is
  the one place `sub b` is *not* read off, which is the whole deficit.

### §4. The two rows at rank `k`, sibling closure supplied

* `leftCut_row_of_inner_of_covers` / `rightCut_row_of_inner_of_covers` — the
  exact rank-`k` closure from the inner `a`-merge residual `MergeStepUpTo k n`
  plus `CoversSub S b` (no separate sibling hypothesis).
* `..._of_mem_sub` and `..._of_trace` — the two supplies instantiated; each is
  exactly `GbMDLCopyRows.leftCut_row_of_inner_of_subB` /
  `rightCut_row_of_inner_of_subB` after the supply.
* `..._row_at_succ_of_mem_sub` / `..._row_at_succ_of_trace` — the one-step forms,
  from the corresponding `..._row_at_succ_of_subB`.

### §5. The exact conditional of the canonical nested reduct

* `leftCutComm_satCl_iff_sibling_of_row` /
  `rightCutComm_satCl_iff_sibling_of_row` — **given the row data**, the canonical
  nested reduct (`leftCutComm` / `rightCutComm`) is saturated **iff** the sibling
  closure holds.  Both directions: necessity (`leftCutComm_satCl_imp_sibling`) and
  sufficiency (the sibling closure yields the saturated merge reduct).
* This is the exact sense in which the canonical route's residual is a
  component: no rank equation, tail discipline or choice of re-firing enters the
  iff.

### §6. The component deficit is not an artefact of the canonical choice

* `bCutMerge_satCl_imp_sibling_left` / `bCutMerge_satCl_imp_sibling_right` — a
  *family lower bound*: any reduct whose `b`-cut has as one premise **any**
  `a`-merge against the sibling (not necessarily the canonical `leftCutCut₁` /
  `rightCutCut₂`) has `SatCl` only if the sibling closure holds.  So every
  reduct of the row that re-fires the `b`-cut over the `a`-elimination merges
  needs the component.
* `leftCutCut₁_sibling_of_satCl` / `rightCutCut₂_sibling_of_satCl` — the
  canonical premises instantiate the family: a `b`-cut over `leftCutCut₁ u R`
  (resp. under `rightCutCut₂ L v`) is saturated only with the sibling closure,
  whatever the other premise is.

### §7. The deficit is real on both rows, and it is the canonical shape's

* `rightCut_sibling_needed` — the right mirror of `leftCut_sibling_needed`: an
  inhabited right `Cut` row instance (a live-use row, `Uses a v` rooted at `→L`
  at the cut formula), every rank within budget at `k = 0`, parent and inner cut
  saturated, on which the sibling closure fails and the canonical nested reduct
  is not saturated.
* `left_witness_deficit` / `right_witness_deficit` — the contrast: at both
  witnesses the *row's* reduct obligation `RowReduct [] 0 Γ Δ` holds (the
  conclusion has a cut-free derivation), while the canonical nested reduct is
  not saturated.  The deficit is the canonical shape's, not the row's.

## What remains, exactly

1. **Per-row status, left `Cut`.**  The rank-`k` closure is a theorem whenever
   the sibling closure is supplied, and the supply is now a theorem in two
   independent cases: `b ∈ sub a` (from the row's own `SatClS`) and
   `CoversSub S b` (from the trace certificate `TraceOK S`, since `b` is an
   inner cut formula).  For a component list that neither contains `sub b` nor
   has `b ∈ sub a`, the sibling closure is not implied by the row data
   (`leftCut_sibling_needed`), the canonical nested reduct is saturated exactly
   when it holds (`leftCutComm_satCl_iff_sibling_of_row`) and is never saturated
   without it (`leftCutComm_satCl_imp_sibling`), and every `b`-cut
   reduct over an `a`-merge against the sibling requires it
   (`bCutMerge_satCl_imp_sibling_left`).  The exact residual at the row is the
   sibling closure itself; `CoversSub S b` is the component-supply form into
   which it collapses — a component, not a rank.
2. **Per-row status, right `Cut`.**  The exact mirror, with
   `CoversSub S b` supplied from the trace or from `b ∈ sub a`, the exact iff
   `rightCutComm_satCl_iff_sibling_of_row`, the family lower bound
   `bCutMerge_satCl_imp_sibling_right`, and the non-implication
   `rightCut_sibling_needed` (the previously missing mirror of the left
   witness).  Both rows are therefore closed at rank `k` on the union of the
   `b ∈ sub a` fragment and the trace-certified fragment, and nowhere else on
   the canonical route.
3. **The reduct space of the row is larger than the canonical shape.**  At both
   witnesses the row's own obligation holds while the canonical reduct fails
   (`left_witness_deficit`, `right_witness_deficit`); the family lower bound is
   stated for the `b`-cut-over-`a`-merge shape only, and no obstruction is
   claimed for reducts whose last rule is not a cut on `b`.  A global lower bound
   (no sibling-free reduct at all) is not available: `RowReduct S k Γ Δ` at
   `S = []` is discharged semantically by `GbMDLEndgame.rankZero_of_avoid_univ`
   (validity + completeness) whenever `S` avoids the conclusion universe, so the
   deficit is a property of the canonical route, not of the row's reduct
   existence.

**Frontier (roadmap row), one sentence.**  The two nested-cut rows are closed at
rank `k` from the inner `a`-merge residual exactly when the sibling closure
`NoCopyAll (sub b) R` (resp. `L`) is supplied — supplied by the row data when
`b ∈ sub a`, supplied under the trace certificate `TraceOK S` (where `CoversSub S b`
holds because `b` is an inner cut formula), and not supplied in general, where the
canonical nested reduct is saturated iff it holds and every `b`-cut reduct over an
`a`-merge against the sibling requires it.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLSibling

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCopyRows
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLCutRoot
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLEndgame

/-! ## 1. The component list that covers the sibling -/

/-- `S` covers the sibling component of an inner cut on `b`: it contains the whole
subformula closure of `b`.  This is the exact hypothesis the two nested-cut rows
consume besides the inner `a`-merge residual. -/
def CoversSub (S : List Formula) (b : Formula) : Prop := ∀ c ∈ sub b, c ∈ S

/-- `NoCopyAll` at `S` descends to `sub b` once `S` covers it. -/
theorem noCopyAll_of_covers {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ)
    {S : List Formula} {b : Formula} (h : CoversSub S b) (hn : NoCopyAll S t) :
    NoCopyAll (sub b) t :=
  fun a ha => hn a (h a ha)

/-- When the inner cut formula is a subformula of the eliminated formula, the
parent-side closure `sub a` covers `sub b` (`sub_subset_of_mem_sub`). -/
theorem coversSub_of_mem_sub {S : List Formula} {a b : Formula} (hba : b ∈ sub a)
    (hSa : ∀ c ∈ sub a, c ∈ S) : CoversSub S b :=
  fun c hc => hSa c (sub_subset_of_mem_sub a b hba c hc)

/-- **The trace supplies the sibling component at the left-nested shape**: the
inner cut formula `b` is a cut formula of the parent derivation, so a component
list containing the whole trace contains `sub b`. -/
theorem coversSub_of_trace_left {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut hc u v) R)) : CoversSub S b := by
  intro c hc'
  have h1 : b ∈ cutForms (SDer.sCut hc u v) := by
    rw [cutForms_sCut hc]
    exact List.mem_cons_self
  have h2 : b ∈ cutForms (SDer.sCut hc u v) ++ cutForms R := List.mem_append_left _ h1
  have h3 : b ∈ cutForms (SDer.sCut rfl (SDer.sCut hc u v) R) := by
    rw [cutForms_sCut rfl]
    exact List.mem_cons_of_mem _ h2
  exact htr b h3 c hc'

/-- **The trace supplies the sibling component at the right-nested shape.** -/
theorem coversSub_of_trace_right {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} {L : SDer true Γ (a :: Δ)}
    (htr : TraceOK S (SDer.sCut rfl L (SDer.sCut hc u v))) : CoversSub S b := by
  intro c hc'
  have h1 : b ∈ cutForms (SDer.sCut hc u v) := by
    rw [cutForms_sCut hc]
    exact List.mem_cons_self
  have h2 : b ∈ cutForms L ++ cutForms (SDer.sCut hc u v) := List.mem_append_right _ h1
  have h3 : b ∈ cutForms (SDer.sCut rfl L (SDer.sCut hc u v)) := by
    rw [cutForms_sCut rfl]
    exact List.mem_cons_of_mem _ h2
  exact htr b h3 c hc'

/-! ## 2. The sibling closure, supplied -/

/-- **Left sibling closure from a covering component list.** -/
theorem leftCut_sibling_of_covers {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sCut hc u v) R)) (h : CoversSub S b) :
    NoCopyAll (sub b) R :=
  noCopyAll_of_covers R h ((noCopyAll_cut_iff rfl (SDer.sCut hc u v) R).mp hn).2

/-- **Right sibling closure from a covering component list.** -/
theorem rightCut_sibling_of_covers {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} {L : SDer true Γ (a :: Δ)}
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sCut hc u v))) (h : CoversSub S b) :
    NoCopyAll (sub b) L :=
  noCopyAll_of_covers L h ((noCopyAll_cut_iff rfl L (SDer.sCut hc u v)).mp hn).1

/-- **The left sibling closure from the row's own `SatClS` when `b ∈ sub a`.**  The
parent cut's `SatCl` closes the sibling premise over `sub a`; the subformula
arithmetic shrinks it to `sub b`. -/
theorem leftCut_sibling_of_mem_sub {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R)) (hba : b ∈ sub a) :
    NoCopyAll (sub b) R := by
  have hsa : NoCopyAll (sub a) R :=
    fun c hc' => ((satCl_cut rfl (SDer.sCut hc u v) R).mp hS.1).1 c hc' |>.2
  exact noCopyAll_of_covers R (coversSub_of_mem_sub hba (fun _ hc' => hc')) hsa

/-- **The right sibling closure from the row's own `SatClS` when `b ∈ sub a`.** -/
theorem rightCut_sibling_of_mem_sub {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} {L : SDer true Γ (a :: Δ)}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v))) (hba : b ∈ sub a) :
    NoCopyAll (sub b) L := by
  have hsa : NoCopyAll (sub a) L :=
    fun c hc' => ((satCl_cut rfl L (SDer.sCut hc u v)).mp hS.1).1 c hc' |>.1
  exact noCopyAll_of_covers L (coversSub_of_mem_sub hba (fun _ hc' => hc')) hsa

/-- **The left sibling closure from the trace certificate.** -/
theorem leftCut_sibling_of_trace {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (hn : NoCopyAll S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut hc u v) R)) :
    NoCopyAll (sub b) R :=
  leftCut_sibling_of_covers hn (coversSub_of_trace_left htr)

/-- **The right sibling closure from the trace certificate.** -/
theorem rightCut_sibling_of_trace {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} {L : SDer true Γ (a :: Δ)}
    (hn : NoCopyAll S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (htr : TraceOK S (SDer.sCut rfl L (SDer.sCut hc u v))) :
    NoCopyAll (sub b) L :=
  rightCut_sibling_of_covers hn (coversSub_of_trace_right htr)

/-! ## 3. The exact row data: one unpacking per nested shape -/

/-- **The complete unpacking of `SatClS S (sCut (sCut u v) R)`** (the left `Cut`
row).  Everything the row consumes, read off once: saturation of all three
premises, the component avoidance of all three, the parent-side `sub a` closure
of all three, and the inner-side `sub b` closure of the inner cut's *own two
premises*.  Note the gap: the sibling `R` occurs at `sub b` nowhere. -/
theorem leftCutRow_invariants {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (b :: a :: Δ)}
    {v : SDer true (b :: Γ) (a :: Δ)} {R : SDer true (a :: Γ) Δ}
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R)) :
    SatCl u ∧ SatCl v ∧ SatCl R ∧ NoCopyAll S u ∧ NoCopyAll S v ∧ NoCopyAll S R ∧
      (∀ c ∈ sub a, NoCopy c u ∧ NoCopy c v ∧ NoCopy c R) ∧
      (∀ c ∈ sub b, NoCopy c u ∧ NoCopy c v) := by
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hsubA, hclL, hclR⟩ := (satCl_cut rfl (SDer.sCut hc u v) R).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl (SDer.sCut hc u v) R).mp hn
  obtain ⟨hsubB, hclU, hclV⟩ := (satCl_cut hc u v).mp hclL
  obtain ⟨hnU, hnV⟩ := (noCopyAll_cut_iff hc u v).mp hnL
  refine ⟨hclU, hclV, hclR, hnU, hnV, hnR, ?_, hsubB⟩
  intro c hc'
  exact ⟨((noCopy_sCut_iff hc u v).mp (hsubA c hc').1).1,
    ((noCopy_sCut_iff hc u v).mp (hsubA c hc').1).2, (hsubA c hc').2⟩

/-- **The complete unpacking of `SatClS S (sCut L (sCut u v))`** (the right `Cut`
row): the mirror of `leftCutRow_invariants`, with the sibling `L` untouched at
`sub b`. -/
theorem rightCutRow_invariants {S : List Formula} {Γ Δ : List Formula} {a b : Formula}
    {hc : (true : Bool) = true} {u : SDer true (a :: Γ) (b :: Δ)}
    {v : SDer true (b :: a :: Γ) Δ} {L : SDer true Γ (a :: Δ)}
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v))) :
    SatCl L ∧ SatCl u ∧ SatCl v ∧ NoCopyAll S L ∧ NoCopyAll S u ∧ NoCopyAll S v ∧
      (∀ c ∈ sub a, NoCopy c L ∧ NoCopy c u ∧ NoCopy c v) ∧
      (∀ c ∈ sub b, NoCopy c u ∧ NoCopy c v) := by
  obtain ⟨hcl, hn⟩ := hS
  obtain ⟨hsubA, hclL, hclR⟩ := (satCl_cut rfl L (SDer.sCut hc u v)).mp hcl
  obtain ⟨hnL, hnR⟩ := (noCopyAll_cut_iff rfl L (SDer.sCut hc u v)).mp hn
  obtain ⟨hsubB, hclU, hclV⟩ := (satCl_cut hc u v).mp hclR
  obtain ⟨hnU, hnV⟩ := (noCopyAll_cut_iff hc u v).mp hnR
  refine ⟨hclL, hclU, hclV, hnL, hnU, hnV, ?_, hsubB⟩
  intro c hc'
  exact ⟨(hsubA c hc').1, ((noCopy_sCut_iff hc u v).mp (hsubA c hc').2).1,
    ((noCopy_sCut_iff hc u v).mp (hsubA c hc').2).2⟩

/-! ## 4. The two rows at rank `k`, sibling closure supplied -/

/-- **The left `Cut` row at rank `k` from a covering component list.**  The two
inner `a`-merges are replaced by rank-`k` reducts at the grown component
`S ++ sub b` (`MergeStepUpTo k n`), and the new cut on `b` is saturated by the
supplied sibling closure. -/
theorem leftCut_row_of_inner_of_covers {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) (hcov : CoversSub S b)
    (H : MergeStepUpTo k n) (hs1 : ssize (leftCutCut₁ u R) ≤ n)
    (hs2 : ssize (leftCutCut₂ v R) ≤ n) :
    RowReduct S k Γ Δ :=
  leftCut_row_of_inner_of_subB hc u v R hS hL hR hrank huse
    (leftCut_sibling_of_covers hS.2 hcov) H hs1 hs2

/-- **The right `Cut` row at rank `k` from a covering component list.** -/
theorem rightCut_row_of_inner_of_covers {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) (hcov : CoversSub S b)
    (H : MergeStepUpTo k n) (hs1 : ssize (rightCutCut₁ L u) ≤ n)
    (hs2 : ssize (rightCutCut₂ L v) ≤ n) :
    RowReduct S k Γ Δ :=
  rightCut_row_of_inner_of_subB hc u v L hS hL hR hrank huse
    (rightCut_sibling_of_covers hS.2 hcov) H hs1 hs2

/-- **The left `Cut` row at rank `k` with no extra component hypothesis, whenever
the inner cut formula lies in the eliminated formula's subformula closure.** -/
theorem leftCut_row_of_inner_of_mem_sub {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) (hba : b ∈ sub a)
    (H : MergeStepUpTo k n) (hs1 : ssize (leftCutCut₁ u R) ≤ n)
    (hs2 : ssize (leftCutCut₂ v R) ≤ n) :
    RowReduct S k Γ Δ :=
  leftCut_row_of_inner_of_subB hc u v R hS hL hR hrank huse
    (leftCut_sibling_of_mem_sub hS hba) H hs1 hs2

/-- **The right `Cut` row at rank `k` whenever `b ∈ sub a`.** -/
theorem rightCut_row_of_inner_of_mem_sub {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) (hba : b ∈ sub a)
    (H : MergeStepUpTo k n) (hs1 : ssize (rightCutCut₁ L u) ≤ n)
    (hs2 : ssize (rightCutCut₂ L v) ≤ n) :
    RowReduct S k Γ Δ :=
  rightCut_row_of_inner_of_subB hc u v L hS hL hR hrank huse
    (rightCut_sibling_of_mem_sub hS hba) H hs1 hs2

/-- **The left `Cut` row at rank `k` under the trace certificate.** -/
theorem leftCut_row_of_inner_of_trace {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (H : MergeStepUpTo k n) (hs1 : ssize (leftCutCut₁ u R) ≤ n)
    (hs2 : ssize (leftCutCut₂ v R) ≤ n) :
    RowReduct S k Γ Δ :=
  leftCut_row_of_inner_of_subB hc u v R hS hL hR hrank huse
    (leftCut_sibling_of_trace hS.2 htr) H hs1 hs2

/-- **The right `Cut` row at rank `k` under the trace certificate.** -/
theorem rightCut_row_of_inner_of_trace {S : List Formula} {k n : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (htr : TraceOK S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v)
    (H : MergeStepUpTo k n) (hs1 : ssize (rightCutCut₁ L u) ≤ n)
    (hs2 : ssize (rightCutCut₂ L v) ≤ n) :
    RowReduct S k Γ Δ :=
  rightCut_row_of_inner_of_subB hc u v L hS hL hR hrank huse
    (rightCut_sibling_of_trace hS.2 htr) H hs1 hs2

/-- **The left `Cut` row at one rank step, `b ∈ sub a`.** -/
theorem leftCut_row_at_succ_of_mem_sub {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) (hba : b ∈ sub a) :
    RowReductSucc S k Γ Δ :=
  leftCut_row_at_succ_of_subB hc u v R hS hL hR hrank huse
    (leftCut_sibling_of_mem_sub hS hba)

/-- **The left `Cut` row at one rank step, under the trace certificate.** -/
theorem leftCut_row_at_succ_of_trace {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true Γ (b :: a :: Δ)) (v : SDer true (b :: Γ) (a :: Δ))
    (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (htr : TraceOK S (SDer.sCut rfl (SDer.sCut hc u v) R))
    (hL : scrk (SDer.sCut hc u v) ≤ k) (hR : scrk R ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) :
    RowReductSucc S k Γ Δ :=
  leftCut_row_at_succ_of_subB hc u v R hS hL hR hrank huse
    (leftCut_sibling_of_trace hS.2 htr)

/-- **The right `Cut` row at one rank step, `b ∈ sub a`.** -/
theorem rightCut_row_at_succ_of_mem_sub {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) (hba : b ∈ sub a) :
    RowReductSucc S k Γ Δ :=
  rightCut_row_at_succ_of_subB hc u v L hS hL hR hrank huse
    (rightCut_sibling_of_mem_sub hS hba)

/-- **The right `Cut` row at one rank step, under the trace certificate.** -/
theorem rightCut_row_at_succ_of_trace {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {a b : Formula} (hc : (true : Bool) = true)
    (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
    (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (htr : TraceOK S (SDer.sCut rfl L (SDer.sCut hc u v)))
    (hL : scrk L ≤ k) (hR : scrk (SDer.sCut hc u v) ≤ k)
    (hrank : rank a = k + 1) (huse : Uses a u ∨ Uses a v) :
    RowReductSucc S k Γ Δ :=
  rightCut_row_at_succ_of_subB hc u v L hS hL hR hrank huse
    (rightCut_sibling_of_trace hS.2 htr)

/-! ## 5. The exact conditional of the canonical nested reduct -/

/-- **The left canonical nested reduct is saturated exactly when the sibling
closure holds**, given the row data.  The forward direction is
`nestedLReduct_satCl_imp_sibling`; the backward direction is the componentwise
merge closure `nestedLReduct_satCl_of_components`, with every component read off
`leftCutRow_invariants`. -/
theorem leftCutComm_satCl_iff_sibling_of_row {S : List Formula} {Γ Δ : List Formula}
    {a b : Formula} (hc : (true : Bool) = true) (u : SDer true Γ (b :: a :: Δ))
    (v : SDer true (b :: Γ) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (hS : SatClS S (SDer.sCut rfl (SDer.sCut hc u v) R)) :
    SatCl (leftCutComm hc u v R) ↔ NoCopyAll (sub b) R := by
  obtain ⟨huS, hvS, hRS, -, -, -, hsubA, hsubB⟩ := leftCutRow_invariants hS
  have hc' : hc = rfl := Subsingleton.elim hc rfl
  subst hc'
  have h := nestedLReduct_satCl_iff_sibling u v R
    (fun c hc'' => (hsubA c hc'').1) (fun c hc'' => (hsubA c hc'').2.1)
    (fun c hc'' => (hsubA c hc'').2.2)
    (fun c hc'' => (hsubB c hc'').1) (fun c hc'' => (hsubB c hc'').2)
    huS hvS hRS
  simpa only [leftCutComm, leftCutCut₁, leftCutCut₂, nestedLReduct] using h

/-- **The right canonical nested reduct is saturated exactly when the sibling
closure holds**, given the row data. -/
theorem rightCutComm_satCl_iff_sibling_of_row {S : List Formula} {Γ Δ : List Formula}
    {a b : Formula} (hc : (true : Bool) = true) (u : SDer true (a :: Γ) (b :: Δ))
    (v : SDer true (b :: a :: Γ) Δ) (L : SDer true Γ (a :: Δ))
    (hS : SatClS S (SDer.sCut rfl L (SDer.sCut hc u v))) :
    SatCl (rightCutComm hc u v L) ↔ NoCopyAll (sub b) L := by
  obtain ⟨hLS, huS, hvS, -, -, -, hsubA, hsubB⟩ := rightCutRow_invariants hS
  have hc' : hc = rfl := Subsingleton.elim hc rfl
  subst hc'
  have h := nestedRReduct_satCl_iff_sibling u v L
    (fun c hc'' => (hsubA c hc'').2.1) (fun c hc'' => (hsubA c hc'').2.2)
    (fun c hc'' => (hsubA c hc'').1)
    (fun c hc'' => (hsubB c hc'').1) (fun c hc'' => (hsubB c hc'').2)
    huS hvS hLS
  simpa only [rightCutComm, rightCutCut₁, rightCutCut₂, nestedRReduct] using h

/-- **Necessity, left `Cut`** — the mirror of
`GbMDLCopyRows.rightCut_sibling_necessary`: saturation of the canonical left
nested reduct forces the sibling closure with no row-data, rank or tail
hypothesis at all, because the reduct's first `b`-cut premise is
`leftCutCut₁ u R`. -/
theorem leftCutComm_satCl_imp_sibling {Γ Δ : List Formula} {a b : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (b :: a :: Δ))
    (v : SDer true (b :: Γ) (a :: Δ)) (R : SDer true (a :: Γ) Δ)
    (h : SatCl (leftCutComm hc u v R)) : NoCopyAll (sub b) R := by
  have hc' : hc = rfl := Subsingleton.elim hc rfl
  subst hc'
  exact nestedLReduct_satCl_imp_sibling u v R
    (by simpa only [leftCutComm, leftCutCut₁, leftCutCut₂, nestedLReduct] using h)

/-! ## 6. The deficit is not an artefact of the canonical choice -/

/-- **Family lower bound, left shape.**  Any reduct whose `b`-cut has as its first
premise *any* `a`-merge against the sibling `R` — not necessarily the canonical
`leftCutCut₁` — is saturated only if the sibling closure holds: the `b`-clause of
`SatCl` reads `NoCopy b` of both premises, and `NoCopy` distributes over the
merge.  Hence no choice of the first elimination reduct escapes the component at
this shape. -/
theorem bCutMerge_satCl_imp_sibling_left {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (s1 : SDer true Γ₁ (a :: b :: Δ₁)) (R : SDer true (a :: Γ₂) Δ₂)
    {V : SDer true (b :: (Γ₁ ++ Γ₂)) (Δ₁ ++ Δ₂)} (hc : (true : Bool) = true)
    (h : SatCl (SDer.sCut hc (SDer.merge s1 R) V)) : NoCopyAll (sub b) R := by
  intro c hc'
  exact ((noCopy_merge_iff s1 R).mp
    (((satCl_cut hc (SDer.merge s1 R) V).mp h).1 c hc').1).2

/-- **Family lower bound, right shape.**  Any reduct whose `b`-cut has as its
second premise *any* `a`-merge against the sibling `L` — congruenced on the left
context so that the inner cut formula `b` is at the head, as the canonical
`rightCutCut₂` does — is saturated only if the sibling closure holds. -/
theorem bCutMerge_satCl_imp_sibling_right {Γ₁ Δ₁ Γ₂ Δ₂ : List Formula} {a b : Formula}
    (L : SDer true Γ₁ (a :: Δ₁)) (s2 : SDer true (a :: b :: Γ₂) Δ₂)
    {U : SDer true (Γ₁ ++ Γ₂) (b :: (Δ₁ ++ Δ₂))}
    (hΓ : ∀ z, z ∈ Γ₁ ++ (b :: Γ₂) ↔ z ∈ b :: (Γ₁ ++ Γ₂))
    (h : SatCl (SDer.sCut rfl U
      (SDer.congr (SDer.merge L s2) hΓ (fun _ => Iff.rfl)))) :
    NoCopyAll (sub b) L := by
  intro c hc'
  have h2 : NoCopy c (SDer.merge L s2) :=
    (noCopy_congr_iff (SDer.merge L s2) hΓ (fun _ => Iff.rfl)).mp
      (((satCl_cut rfl U (SDer.congr (SDer.merge L s2) hΓ (fun _ => Iff.rfl))).mp h).1
        c hc').2
  exact ((noCopy_merge_iff L s2).mp h2).1

/-- **The canonical left `b`-cut's first premise is the family shape**: every
reduct whose first `b`-cut premise is `leftCutCut₁ u R` (whatever the second
premise) is saturated only with the sibling closure. -/
theorem leftCutCut₁_sibling_of_satCl {Γ Δ : List Formula} {a b : Formula}
    (u : SDer true Γ (b :: a :: Δ)) (R : SDer true (a :: Γ) Δ)
    {V : SDer true (b :: (Γ ++ Γ)) (Δ ++ Δ)}
    (h : SatCl (SDer.sCut rfl (leftCutCut₁ u R) V)) : NoCopyAll (sub b) R :=
  bCutMerge_satCl_imp_sibling_left
    (s1 := SDer.congr u (fun _ => Iff.rfl) (fun z => mem_cons_swap b a Δ z))
    (R := R) (V := V) (hc := rfl) (h := h)

/-- **The canonical right `b`-cut's second premise is the family shape**: every
reduct whose second `b`-cut premise is `rightCutCut₂ L v` (whatever the first
premise) is saturated only with the sibling closure. -/
theorem rightCutCut₂_sibling_of_satCl {Γ Δ : List Formula} {a b : Formula}
    (v : SDer true (b :: a :: Γ) Δ) (L : SDer true Γ (a :: Δ))
    {U : SDer true (Γ ++ Γ) (b :: (Δ ++ Δ))}
    (h : SatCl (SDer.sCut rfl U (rightCutCut₂ L v))) : NoCopyAll (sub b) L :=
  bCutMerge_satCl_imp_sibling_right (L := L)
    (s2 := SDer.congr v (fun z => mem_cons_swap b a Γ z) (fun _ => Iff.rfl))
    (U := U) (hΓ := fun z => mem_append_cons (A := Γ) (B := Γ) (c := b))
    (h := h)

/-! ## 7. The right witness: the sibling closure is not implied

The mirror of `GbMDLNestedCut`'s left configuration.  The sibling premise
`L : Γ ⊢ a :: Δ` is a `→R` whose explicit tail is `[atom 0]`: it copies the inner
cut formula `atom 0` while avoiding `sub (atom 2 → atom 3)`.  Both inner premises
are initial sequents, so the inner cut and the parent are saturated and all cut
ranks are `0`. -/

/-- The right witness's ambient left context. -/
abbrev sibΓ : List Formula :=
  [Formula.atom 0, Formula.atom 1, Formula.atom 2, Formula.atom 3,
    Formula.box (Formula.atom 0)]

/-- The right witness's conclusion right context. -/
abbrev sibΔ : List Formula := [Formula.atom 0, Formula.atom 1, Formula.atom 3]

/-- The right witness's parent cut formula. -/
abbrev sibA : Formula := Formula.imp (Formula.atom 2) (Formula.atom 3)

/-- The right witness's inner cut formula (the copied component). -/
abbrev sibB : Formula := Formula.atom 0

/-- The sibling premise: `Γ ⊢ a :: Δ` by `→R` with explicit tail `[atom 0]` —
it copies the inner cut formula and avoids the parent formula's closure. -/
def sibL : SDer true sibΓ (sibA :: sibΔ) :=
  SDer.sImpR (x := Formula.atom 2) (y := Formula.atom 3)
    (Γ := sibΓ) (Δ := sibA :: sibΔ) (Δ₁ := [Formula.atom 0])
    (by simp [sibA, sibΔ]) (by simp [sibA, sibΔ])
    (SDer.ax (p := 3) (by simp [sibΓ]) (by simp))

/-- The first inner premise: an initial sequent. -/
def sibU : SDer true (sibA :: sibΓ) (sibB :: sibΔ) :=
  SDer.ax (p := 0) (by simp [sibA, sibΓ]) (by simp [sibB, sibΔ])

/-- The second inner premise: `→L` at the parent cut formula, with explicit tail
`[atom 1]` avoiding both closures. -/
def sibV : SDer true (sibB :: sibA :: sibΓ) sibΔ :=
  SDer.sImpL (x := Formula.atom 2) (y := Formula.atom 3)
    (Γ := sibB :: sibA :: sibΓ) (Δ := sibΔ) (Γ₁ := [Formula.atom 1])
    (by simp [sibA, sibB, sibΓ]) (by simp [sibA, sibB, sibΓ])
    (SDer.ax (p := 1) (by simp) (by simp [sibΔ]))
    (SDer.ax (p := 3) (by simp) (by simp [sibΔ]))

/-- Every member of `sub sibA` is `sibA`, `atom 2` or `atom 3`. -/
theorem mem_sub_sibA {c : Formula} (hc : c ∈ sub sibA) :
    c = sibA ∨ c = Formula.atom 2 ∨ c = Formula.atom 3 := by
  simp only [sibA] at hc
  rcases mem_sub_imp hc with rfl | hc | hc
  · exact Or.inl rfl
  · rcases mem_sub_atom hc with rfl
    exact Or.inr (Or.inl rfl)
  · rcases mem_sub_atom hc with rfl
    exact Or.inr (Or.inr rfl)

theorem sibA_mem_sub : sibA ∈ sub sibA := self_mem_sub sibA

theorem atom2_mem_sub_sibA : Formula.atom 2 ∈ sub sibA := by
  simp only [sibA]
  exact mem_sub_imp_left (self_mem_sub (Formula.atom 2))

theorem atom3_mem_sub_sibA : Formula.atom 3 ∈ sub sibA := by
  simp only [sibA]
  exact mem_sub_imp_right (self_mem_sub (Formula.atom 3))

theorem sibU_satCl : SatCl sibU := by
  unfold sibU
  simp [SatCl]

theorem sibV_satCl : SatCl sibV := by
  unfold sibV
  simp [SatCl]

theorem sibL_satCl : SatCl sibL := by
  unfold sibL
  simp [SatCl]

theorem sibU_noCopy_a : NoCopyAll (sub sibA) sibU := by
  intro c hc
  unfold sibU
  simp only [NoCopy]

theorem sibU_noCopy_b : NoCopyAll (sub sibB) sibU := by
  intro c hc
  unfold sibU
  simp only [NoCopy]

theorem sibV_noCopy_a : NoCopyAll (sub sibA) sibV := by
  intro c hc
  have hne : c ∉ [Formula.atom 1] := by
    rcases mem_sub_sibA hc with rfl | rfl | rfl <;> simp [sibA]
  unfold sibV
  simp only [NoCopy]
  exact ⟨hne, trivial, trivial⟩

theorem sibV_noCopy_b : NoCopyAll (sub sibB) sibV := by
  intro c hc
  have hne : c ∉ [Formula.atom 1] := by
    simp only [sibB] at hc
    rw [mem_sub_atom hc]
    simp
  unfold sibV
  simp only [NoCopy]
  exact ⟨hne, trivial, trivial⟩

theorem sibL_noCopy_a : NoCopyAll (sub sibA) sibL := by
  intro c hc
  have hne : c ∉ [Formula.atom 0] := by
    rcases mem_sub_sibA hc with rfl | rfl | rfl <;> simp [sibA]
  unfold sibL
  simp only [NoCopy]
  exact ⟨hne, trivial⟩

theorem sibL_not_noCopyAll_b : ¬ NoCopyAll (sub sibB) sibL := by
  intro h
  have h0 : NoCopy sibB sibL := h sibB (self_mem_sub sibB)
  unfold sibL at h0
  simp only [NoCopy, sibB] at h0
  exact h0.1 List.mem_cons_self

/-- The parent derivation of the right witness is saturated: both inner premises
and the sibling are, and the parent-side `sub sibA` closure holds at all three. -/
theorem sib_parent_satCl :
    SatCl (SDer.sCut rfl sibL (SDer.sCut rfl sibU sibV)) := by
  rw [satCl_cut]
  refine ⟨?_, sibL_satCl, ?_⟩
  · intro c hc
    rcases mem_sub_sibA hc with rfl | rfl | rfl
    · exact ⟨sibL_noCopy_a sibA sibA_mem_sub,
        (noCopy_sCut_iff rfl sibU sibV).mpr
          ⟨sibU_noCopy_a sibA sibA_mem_sub, sibV_noCopy_a sibA sibA_mem_sub⟩⟩
    · exact ⟨sibL_noCopy_a _ atom2_mem_sub_sibA,
        (noCopy_sCut_iff rfl sibU sibV).mpr
          ⟨sibU_noCopy_a _ atom2_mem_sub_sibA, sibV_noCopy_a _ atom2_mem_sub_sibA⟩⟩
    · exact ⟨sibL_noCopy_a _ atom3_mem_sub_sibA,
        (noCopy_sCut_iff rfl sibU sibV).mpr
          ⟨sibU_noCopy_a _ atom3_mem_sub_sibA, sibV_noCopy_a _ atom3_mem_sub_sibA⟩⟩
  · rw [satCl_cut]
    refine ⟨?_, sibU_satCl, sibV_satCl⟩
    intro c hc
    have hcB : c = sibB := by
      simp only [sibB] at hc
      exact mem_sub_atom hc
    rw [hcB]
    exact ⟨sibU_noCopy_b sibB (self_mem_sub sibB),
      sibV_noCopy_b sibB (self_mem_sub sibB)⟩

/-- The right witness's `v` roots at `→L` at the parent cut formula, so the row
is a live-use copying row. -/
theorem sibV_uses_a : Uses sibA sibV := by
  unfold sibV
  simp only [Uses]
  exact Or.inl trivial

theorem sibA_rank : rank sibA = 0 + 1 := by
  simp [sibA, rank_imp, rank_atom]

theorem sibB_rank : rank sibB ≤ 0 := by
  simp [sibB, rank_atom]

theorem sibU_scrk : scrk sibU ≤ 0 := by
  unfold sibU
  simp

theorem sibV_scrk : scrk sibV ≤ 0 := by
  unfold sibV
  simp

theorem sibL_scrk : scrk sibL ≤ 0 := by
  unfold sibL
  simp

/-- **The right sibling closure is not implied** — the exact mirror of
`GbMDLCopyRows.leftCut_sibling_needed`.  The row is a live-use copying row
(`Uses a v`, rooted at `→L` at the cut formula), all ranks are within budget at
`k = 0`, both the sibling premise and the inner cut are saturated, the parent is
saturated, and yet the sibling closure fails and the canonical nested reduct is
not saturated. -/
theorem rightCut_sibling_needed :
    ∃ (a b : Formula) (Γ Δ : List Formula)
      (u : SDer true (a :: Γ) (b :: Δ)) (v : SDer true (b :: a :: Γ) Δ)
      (L : SDer true Γ (a :: Δ)),
      rank a = 0 + 1 ∧ rank b ≤ 0 ∧ scrk u ≤ 0 ∧ scrk v ≤ 0 ∧ scrk L ≤ 0 ∧
      SatCl (SDer.sCut rfl L (SDer.sCut rfl u v)) ∧ SatCl L ∧
      SatCl (SDer.sCut rfl u v) ∧ (Uses a u ∨ Uses a v) ∧
      ¬ NoCopyAll (sub b) L ∧ ¬ SatCl (rightCutComm rfl u v L) :=
  ⟨sibA, sibB, sibΓ, sibΔ, sibU, sibV, sibL,
    sibA_rank, sibB_rank, sibU_scrk, sibV_scrk, sibL_scrk,
    sib_parent_satCl, sibL_satCl,
    ((satCl_cut rfl sibL (SDer.sCut rfl sibU sibV)).mp sib_parent_satCl).2.2,
    Or.inr sibV_uses_a, sibL_not_noCopyAll_b,
    fun h => sibL_not_noCopyAll_b (rightCut_sibling_necessary rfl sibU sibV sibL h)⟩

/-- The right witness's parent carries the empty component list. -/
theorem sib_parent_satClS :
    SatClS ([] : List Formula) (SDer.sCut rfl sibL (SDer.sCut rfl sibU sibV)) :=
  ⟨sib_parent_satCl, fun a ha => by simp at ha⟩

/-- The right witness's row obligation holds outright: its conclusion has an
initial-sequent derivation. -/
theorem sib_rowReduct : RowReduct ([] : List Formula) 0 sibΓ sibΔ :=
  ⟨SDer.ax (p := 0) (by simp [sibΓ]) (by simp [sibΔ]), by simp,
    ⟨by simp only [SatCl], fun a ha => by simp at ha⟩⟩

/-- **The right row's deficit is the canonical shape's, not the row's**: the
parent is `SatClS` at the empty component, the sibling closure fails, the
canonical nested reduct is not saturated, and yet the row's reduct obligation
holds. -/
theorem right_witness_deficit :
    SatClS ([] : List Formula) (SDer.sCut rfl sibL (SDer.sCut rfl sibU sibV)) ∧
      ¬ NoCopyAll (sub sibB) sibL ∧
      ¬ SatCl (rightCutComm rfl sibU sibV sibL) ∧
      RowReduct ([] : List Formula) 0 sibΓ sibΔ :=
  ⟨sib_parent_satClS, sibL_not_noCopyAll_b,
    fun h => sibL_not_noCopyAll_b (rightCut_sibling_necessary rfl sibU sibV sibL h),
    sib_rowReduct⟩

/-! ## 8. The left witness, and the row/canonical contrast on both sides -/

/-- The left witness's parent carries the empty component list. -/
theorem nested_parent_satClS :
    SatClS ([] : List Formula) (SDer.sCut rfl (SDer.sCut rfl nestedU nestedV) nestedR) :=
  ⟨nested_parent_satCl, fun a ha => by simp at ha⟩

/-- The left witness's row obligation holds outright: its conclusion has an
initial-sequent derivation. -/
theorem nested_rowReduct :
    RowReduct ([] : List Formula) 0
      [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)] [Formula.atom 0] :=
  ⟨SDer.ax (p := 0) (by simp) (by simp), by simp,
    ⟨by simp only [SatCl], fun a ha => by simp at ha⟩⟩

/-- **The left row's deficit is the canonical shape's, not the row's** — the exact
mirror of `right_witness_deficit`, on `GbMDLNestedCut`'s left configuration:
`leftCutComm_satCl_imp_sibling` is the left necessity, and the row obligation is
discharged by a cut-free derivation although the canonical nested reduct is not
saturated. -/
theorem left_witness_deficit :
    SatClS ([] : List Formula)
        (SDer.sCut rfl (SDer.sCut rfl nestedU nestedV) nestedR) ∧
      ¬ NoCopyAll (sub (Formula.atom 0)) nestedR ∧
      ¬ SatCl (leftCutComm rfl nestedU nestedV nestedR) ∧
      RowReduct ([] : List Formula) 0
        [Formula.atom 0, Formula.atom 2, Formula.box (Formula.atom 0)] [Formula.atom 0] :=
  ⟨nested_parent_satClS, nestedR_not_noCopyAll_zero,
    fun h => nestedR_not_noCopyAll_zero
      (leftCutComm_satCl_imp_sibling rfl nestedU nestedV nestedR h),
    nested_rowReduct⟩

end Scripture.Vedic.GbMDLSibling
