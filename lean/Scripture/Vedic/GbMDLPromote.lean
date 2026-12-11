import Scripture.Vedic.GbMDLInputSat

/-!
# Layer 3 — GbMDL: promoting the context-carrying children of a relocation step

`Scripture.Vedic.GbMDLInputSat` mechanizes the promotion of the **context-abstract**
children of a relocated rule — `D₁`, `D₂`, `Mon`, `Four` (`RelocStep.promote_d1`,
`RelocStep.promote_d2`, `RelocStep.promote_mon`, `RelocStep.promote_four`) — and
records the exact gap: an `→R` / `→L` / `T` / `Cut` premise of a relocated rule
carries its **own** context, built from the child's conclusion contexts
`Γ_p Δ_p`, and re-rooting it at the parent's conclusion contexts `Γ Δ` requires
weakening the child's premises *down to the parent's conclusion*.  This module
mechanizes that promotion for all four context-carrying children, states the
weakening hypothesis under which it is a `RelocStep`, and pins down by
kernel-checked theorems exactly where the hypothesis fails.

## What is proved

### §1. The weakening relation and its direction

`CtxLe Γ' Δ' Γ Δ` is the membership relation "`Γ Δ` is obtained from `Γ' Δ'`
by context addition" (`CtxLe.left`, `CtxLe.right`), with the algebra
`CtxLe.refl`, `CtxLe.trans`.  It is the *only* direction a promotion may take.
The reverse direction would delete the parent's own material from the child's
premise context, i.e. a trim of the copied principal, which is refuted in
`GbMDLInput` (`left_tail_trim_false`, `right_tail_trim_false`); and enlarging a
tail cannot help either, because a tail that contains `a` fails `NoCopy a`
outright (`noCopy_sImpL_not_of_mem`, `noCopy_sImpR_not_of_mem`,
`noCopy_sT_not_of_mem`, `noCopy_sFour_not_of_mem`, ...).  The promotion below
therefore adds context to the *conclusion* and keeps every explicit tail
verbatim; `noCopyAll_reloc_*` is an equivalence, so nothing is trimmed.

### §2. Measure and closed-conclusion transport

`cutCount_mono` (not exported by the imports) together with the imported
`ssize_mono` / `scrk_mono` shows that the relocant has the child's cut count,
size and cut rank.  `discharge_mono` shows that `Discharge` — the
closed-conclusion class on which `RelocStep.cutDischarge` completes a cut — is
closed *upward* under weakening, and `not_discharge_of_ctxLe` is the
contrapositive: a promotion cannot manufacture a discharge obligation, so it
cannot turn a cut whose conclusion is not closed into a discharged one.

### §3. The four promotions

Each context-carrying child is re-fired at the parent's conclusion with its
premises weakened by `SDer.mono` and its explicit tail unchanged:

* `reloc_sImpL`, `reloc_sImpR`, `reloc_sT`, `reloc_sCut` — the relocants;
* `cutCount_reloc_*`, `ssize_reloc_*`, `scrk_reloc_*` — the measures equal the
  child's;
* `satCl_reloc_*`, `noCopyAll_reloc_*` — the invariant is transported in *both*
  directions (promotion neither invents nor loses a tail obligation);
* `RelocStep.promote_sImpL`, `RelocStep.promote_sImpR`, `RelocStep.promote_sT`,
  `RelocStep.promote_sCut` — under `CtxLe` each is a genuine `RelocStep`: the
  same conclusion, strictly smaller `weight`, `SatCl` and every `NoCopyAll`
  transported.

### §4. The exact boundary: `CtxLe` is the redundancy of the parent shell

The promotion needs `CtxLe` at the parent shell, and `ParentWrap` does not
supply it.  For each of the four one-premise shells of GbMDL, `CtxLe` is
*equivalent* to the shell's principal already occurring in its conclusion
context:

* `ctxLe_parentWrap_sImpR` — `CtxLe (x :: Γ) (y :: Δ₁) Γ Δ ↔ x ∈ Γ ∧ y ∈ Δ`
  (given `Δ₁ ⊆ Δ`);
* `ctxLe_parentWrap_sT` — `CtxLe (b :: Γ₁) Δ Γ Δ ↔ b ∈ Γ` (given `Γ₁ ⊆ Γ`);
* `ctxLe_parentWrap_sD1` — `CtxLe (φ :: Γ₁) [] Γ Δ ↔ φ ∈ Γ` (given
  `Γ₁ ⊆ boxes Γ`);
* `ctxLe_parentWrap_sFour` — `CtxLe Γ₁ [b] Γ Δ ↔ b ∈ Δ` (given
  `Γ₁ ⊆ boxes Γ`).

So the promotion applies exactly when the parent rule is *redundant*, and the
introduction cases are kernel-refuted: `not_ctxLe_sImpR`, `not_ctxLe_sT`,
`not_ctxLe_sD1`, `not_ctxLe_sFour`, and the cut's premise shape
`not_ctxLe_cut`.  The trim direction fails as well (`not_ctxLe_reverse`).
`ctxLe_sImpR_example` shows `CtxLe` is not vacuous: an `→R` whose antecedent is
already on the left and whose consequent already on the right *is* a promoting
parent.  Every rule of GbMDL introduces its principal into its premise context,
so **each of the four one-premise shells is a promoting parent exactly when its
principal is redundant**, and at the introduction of the principal `CtxLe`
fails.  The weakening-based promotion is therefore closed at every introduction:
what fails is not the construction but its hypothesis, and no rule shell supplies
it.  (Whether some *other* `RelocStep` exists for a given witness is a different
question: §5's `openCut_relocStep` shows one does for the open cut, by
reconstruction.)

### §5. The status of `derOpenCut`

`GbMDLInputSat.derOpenCut` is the `Der`-level open cut `⊢ p → p`; its cut
conclusion `[] ⊢ [p → p]` has no `Discharge` (`not_discharge_open`, restated as
`not_discharge_openCut`) — at the `SDer` level the class must live on
derivation nodes, and the `Der`-level `BadCutFree` transports (see
`GbMDLOpenCut.badCutFree_openCut`).  Its `SDer` proxy is
`sderOpenCut`.  Two kernel-checked facts settle its status:

* `not_parentWrap_cut` (with `not_parentWrap_openCut` as its open-cut
  instance) — the parent of the cut's premises is a **binary** node, and a cut
  shell is never a `ParentWrap` (`ssize_succ` fails: a cut shell adds the fixed
  premise's size as well).  The `RelocStep.promote_*` apparatus can therefore
  never sit above a cut, whatever the context relation;
* `not_ctxLe_cut` / `not_ctxLe_sImpR` — even below a hypothetical unary cut
  shell, the needed `CtxLe [] [p, p → p] [] [p → p]` (the cut's premise shape)
  and `CtxLe [p] [p] [] [p → p]` (the `→R` child) fail.

The conjunction `openCut_boundary` records the four refutations together with
the positive side (a `SatCl` derivation of the sequent), in the shape of
`relocation_gap`.

What does hold is `openCut_relocStep`: the `SDer` open cut is relocatable in one
step, but by **reconstruction** — `derOpenCutSat` re-proves `⊢ p → p` from
scratch by `→R` over `ax` — not by promotion.  Hence the exact new boundary: the
promotion of every context-carrying child is a theorem *relative to* `CtxLe`;
`CtxLe` is exactly what no rule shell supplies, and the open-cut shape remains
outside the promotion family (binary parent plus a failing `CtxLe`).  The
`BadCutFree` class and `relocation_gap` are unchanged, and
`InputSatClDerClosedCuts` remains the same class as in `GbMDLInputSat`.

## Build order

1. `CtxLe` and its algebra, `boxes_subset_self` (§1).
2. `cutCount_mono`, `discharge_mono`, `nonempty_discharge_mono`,
   `not_discharge_of_ctxLe` (§2).
3. `reloc_sImpL` / `reloc_sImpR` / `reloc_sT` / `reloc_sCut` and their
   `cutCount` / `ssize` / `scrk` / `SatCl` / `NoCopyAll` transport lemmas (§3).
4. `RelocStep.promote_sImpL` / `_sImpR` / `_sT` / `_sCut` (§3).
5. The boundary equivalences `ctxLe_parentWrap_*`, the refutations
   `not_ctxLe_*`, and the non-vacuity witness `ctxLe_sImpR_example` (§4).
6. `sderOpenCut` with `sderOpenCutLeft` / `sderOpenCutRight`, `derOpenCutSat`,
   `weight_sderOpenCut` / `weight_derOpenCutSat`, `not_discharge_openCut`,
   `not_parentWrap_cut` / `not_parentWrap_openCut`, `openCut_relocStep`,
   `openCut_boundary` (§5).

## What remains, exactly

1. **The `CtxLe` hypothesis.**  The promotion is complete relative to `CtxLe`;
   the weakening-based unconditional version is impossible, kernel-checked at the
   four shells (`not_ctxLe_*`) and at the cut (`not_ctxLe_cut`).  A uniform
   promotion would need a rule whose premise context is a sub-context of its
   conclusion context, which none of `→R`, `→L`, `T`, `4`, `D₁`, `D₂`, `Mon`,
   `Cut` is at its principal.  Closing the open-cut class therefore needs a
   different device: a position-sensitive invariant that does not identify the
   premise context with the conclusion context, or a reduction that first
   eliminates the cut below the principal (the `GbMDLCbB`/`GbMDLNestedCut`
   route), not this promotion.
2. **`derOpenCut`.**  Still open at the `Der` level: its cut conclusion is not
   closed (`not_discharge_open`), no promotion applies (binary parent,
   `not_parentWrap_openCut`; and `CtxLe` fails, `not_ctxLe_cut`), and its
   `SDer` proxy's `RelocStep` is `openCut_relocStep`, which is a reconstruction
   and not a promotion.  The remaining shape for this promotion family is
   therefore the cut node itself at a non-closed conclusion, named
   kernel-checked by `openCut_boundary`.
3. **`SatClSStep` and `InputSatCl` in full.**  Untouched here, as in the
   imports.

## Axiom profile

Every declaration uses only a subset of `[propext, Quot.sound]`: no
`Classical.choice`, no semantic ingredient, no `cut_admissible`.  No
`sorry`/`admit`/`axiom`/`native_decide` occurs; the witness computations use
`decide` on concrete formulas only.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLPromote

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLInput
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLInputSat

/-! ## 1. The weakening relation and its direction -/

/-- `CtxLe Γ' Δ' Γ Δ`: `Γ` contains `Γ'` and `Δ` contains `Δ'`, i.e. the parent's
conclusion contexts are obtained from the child's by context **addition**
(weakening).  This is the only direction a promotion may take: the reverse would
delete the parent's material from the child's premise context, a tail trim
refuted in `GbMDLInput` (`left_tail_trim_false`, `right_tail_trim_false`). -/
structure CtxLe (Γ' Δ' Γ Δ : List Formula) : Prop where
  /-- The left context is kept. -/
  left : ∀ x ∈ Γ', x ∈ Γ
  /-- The right context is kept. -/
  right : ∀ x ∈ Δ', x ∈ Δ

theorem CtxLe.refl (Γ Δ : List Formula) : CtxLe Γ Δ Γ Δ :=
  ⟨fun _ hx => hx, fun _ hx => hx⟩

theorem CtxLe.trans {Γ₁ Δ₁ Γ₂ Δ₂ Γ₃ Δ₃ : List Formula}
    (h₁ : CtxLe Γ₁ Δ₁ Γ₂ Δ₂) (h₂ : CtxLe Γ₂ Δ₂ Γ₃ Δ₃) : CtxLe Γ₁ Δ₁ Γ₃ Δ₃ :=
  ⟨fun x hx => h₂.left x (h₁.left x hx), fun x hx => h₂.right x (h₁.right x hx)⟩

/-- The boxed formulas of a context are formulas of the context.  This is what
turns `Γ₁ ⊆ boxes Γ` into `Γ₁ ⊆ Γ` at the `4` shell. -/
theorem boxes_subset_self {Γ : List Formula} : ∀ x ∈ boxes Γ, x ∈ Γ :=
  fun _ hx => (mem_boxes.mp hx).1

/-! ## 2. Measures and the closed-conclusion class -/

/-- The cut clause of `cutCount` at a general `c`.  `GbMDLInputSat.cutCount_sCut`
is stated only for `SDer true`; the recursion needs the parametric form. -/
@[simp] theorem cutCount_sCut_of_eq {c : Bool} {Γ Δ : List Formula} {a : Formula}
    (hc : c = true) {s1 : SDer c Γ (a :: Δ)} {s2 : SDer c (a :: Γ) Δ} :
    cutCount (SDer.sCut hc s1 s2) = cutCount s1 + cutCount s2 + 1 := rfl

/-- Weakening does not change the number of cut nodes.  (`GbMDLSatVariant`
exports the corresponding statement for `ssize` and `scrk`, but not for
`cutCount`.) -/
theorem cutCount_mono : ∀ {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
    cutCount (SDer.mono t hΓ hΔ) = cutCount t := by
  intro c Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ; rfl
  | botL hb => intro Γ' Δ' hΓ hΔ; rfl
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sImpL]
      rw [ih1 (fun z hz => hz) (sub_cons hΔ), ih2 (sub_cons (fun z hz => hz)) hΔ]
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sImpR]
      rw [ih (sub_cons hΓ) (fun z hz => hz)]
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sFour]
      rw [ih (fun z hz => hz) (fun z hz => hz)]
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sT]
      rw [ih (sub_cons (fun z hz => hz)) hΔ]
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sMon]
      rw [ih1 (fun z hz => hz) (fun z hz => hz),
        ih2 (fun z hz => hz) (fun z hz => hz),
        ih3 (fun z hz => hz) (fun z hz => hz)]
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sD1]
      rw [ih (fun z hz => hz) (fun z hz => hz)]
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sD2]
      rw [ih1 (fun z hz => hz) (fun z hz => hz),
        ih2 (fun z hz => hz) (fun z hz => hz),
        ih3 (fun z hz => hz) (fun z hz => hz)]
  | sCut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ
      simp only [SDer.mono, cutCount_sCut_of_eq hc]
      rw [ih1 hΓ (sub_cons hΔ), ih2 (sub_cons hΓ) hΔ]

/-- The closed-conclusion class is closed *upward* under weakening: a canonical
tail-free derivation survives context addition.  (`Discharge` is a `Type`, so
this is a `def`, not a theorem.) -/
def discharge_mono {c : Bool} {Γ' Δ' Γ Δ : List Formula} (h : CtxLe Γ' Δ' Γ Δ)
    (d : Discharge c Γ' Δ') : Discharge c Γ Δ := by
  cases d with
  | ax hp hq => exact .ax (h.left _ hp) (h.right _ hq)
  | botL hb => exact .botL (h.left _ hb)
  | d1bot hm => exact .d1bot (h.left _ hm)
  | tbot hm => exact .tbot (ψ := Formula.bot) (h.left _ hm)
  | monbot h1 h2 => exact .monbot (h.left _ h1) (h.right _ h2)
  | d2bot h1 h2 => exact .d2bot (h.left _ h1) (h.left _ h2)

theorem nonempty_discharge_mono {c : Bool} {Γ' Δ' Γ Δ : List Formula}
    (h : CtxLe Γ' Δ' Γ Δ) (hd : Nonempty (Discharge c Γ' Δ')) :
    Nonempty (Discharge c Γ Δ) :=
  hd.elim fun d => ⟨discharge_mono h d⟩

/-- A promotion cannot close a cut that the discharge calculus does not already
close: closedness is preserved in the weakening direction, so its absence
descends.  This is the precise sense in which the promotions preserve the
discharge obligations. -/
theorem not_discharge_of_ctxLe {c : Bool} {Γ' Δ' Γ Δ : List Formula}
    (h : CtxLe Γ' Δ' Γ Δ) (hn : ¬ Nonempty (Discharge c Γ Δ)) :
    ¬ Nonempty (Discharge c Γ' Δ') :=
  fun hd => hn (nonempty_discharge_mono h hd)

/-! ## 3. The four context-carrying children -/

/-! ### 3.1 The `→L` child -/

/-- The relocated `→L`: the two premises are weakened from the child's
conclusion contexts `Γ_p Δ_p` to the parent's `Γ Δ`; the explicit tail `Γ₁` is
kept verbatim. -/
def reloc_sImpL {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s1 : SDer c Γ₁ (x :: Δ_p)) (s2 : SDer c (y :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) : SDer c Γ Δ :=
  SDer.sImpL hm (fun z hz => h.left z (hsubp z hz))
    (SDer.mono s1 (fun _ hz => hz) (sub_cons h.right))
    (SDer.mono s2 (fun _ hz => hz) h.right)

theorem cutCount_reloc_sImpL {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hmp : Formula.imp x y ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s1 : SDer c Γ₁ (x :: Δ_p)) (s2 : SDer c (y :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    cutCount (reloc_sImpL hm hsubp s1 s2 h) =
      cutCount (SDer.sImpL hmp hsubp s1 s2) := by
  simp only [reloc_sImpL, cutCount_sImpL, cutCount_mono]

theorem ssize_reloc_sImpL {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hmp : Formula.imp x y ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s1 : SDer c Γ₁ (x :: Δ_p)) (s2 : SDer c (y :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    ssize (reloc_sImpL hm hsubp s1 s2 h) =
      ssize (SDer.sImpL hmp hsubp s1 s2) := by
  simp only [reloc_sImpL, ssize_sImpL, ssize_mono]

theorem scrk_reloc_sImpL {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hmp : Formula.imp x y ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s1 : SDer true Γ₁ (x :: Δ_p)) (s2 : SDer true (y :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    scrk (reloc_sImpL hm hsubp s1 s2 h) =
      scrk (SDer.sImpL hmp hsubp s1 s2) := by
  simp only [reloc_sImpL, scrk_sImpL, scrk_mono]

theorem satCl_reloc_sImpL {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hmp : Formula.imp x y ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s1 : SDer c Γ₁ (x :: Δ_p)) (s2 : SDer c (y :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    (SatCl (reloc_sImpL hm hsubp s1 s2 h) ↔
      SatCl (SDer.sImpL hmp hsubp s1 s2)) := by
  simp only [reloc_sImpL, SatCl, satCl_mono_iff]

theorem noCopyAll_reloc_sImpL {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (hmp : Formula.imp x y ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s1 : SDer c Γ₁ (x :: Δ_p)) (s2 : SDer c (y :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) (S : List Formula) :
    (NoCopyAll S (reloc_sImpL hm hsubp s1 s2 h) ↔
      NoCopyAll S (SDer.sImpL hmp hsubp s1 s2)) := by
  simp only [NoCopyAll, reloc_sImpL, noCopy_sImpL_iff, noCopy_mono_iff]

/-- **The `→L` promotion.**  Under `CtxLe` a context-carrying `→L` child is
re-fired at the parent's conclusion, with its premises weakened and its tail
kept: a genuine `RelocStep` of the parent. -/
def RelocStep.promote_sImpL {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {x y : Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    (hmp : Formula.imp x y ∈ Γ_p) (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s1 : SDer c Γ₁ (x :: Δ_p)) (s2 : SDer c (y :: Γ₁) Δ_p)
    (hm : Formula.imp x y ∈ Γ) (h : CtxLe Γ_p Δ_p Γ Δ) :
    RelocStep (F (SDer.sImpL hmp hsubp s1 s2)) :=
  RelocStep.promote W (s := SDer.sImpL hmp hsubp s1 s2)
    (r := reloc_sImpL hm hsubp s1 s2 h)
    (by have hc := cutCount_reloc_sImpL hm hmp hsubp s1 s2 h; omega)
    (by have hs := ssize_reloc_sImpL hm hmp hsubp s1 s2 h; omega)
    (fun hcl => (satCl_reloc_sImpL hm hmp hsubp s1 s2 h).mpr hcl)
    (fun S hnc => (noCopyAll_reloc_sImpL hm hmp hsubp s1 s2 h S).mpr hnc)

/-! ### 3.2 The `→R` child -/

/-- The relocated `→R`: the premise is weakened from `x :: Γ_p` to `x :: Γ`;
the explicit tail `Δ₁` is kept verbatim. -/
def reloc_sImpR {c : Bool} {Γ Δ Γ_p Δ_p Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hsubp : ∀ z ∈ Δ₁, z ∈ Δ_p)
    (s : SDer c (x :: Γ_p) (y :: Δ₁))
    (h : CtxLe Γ_p Δ_p Γ Δ) : SDer c Γ Δ :=
  SDer.sImpR hm (fun z hz => h.right z (hsubp z hz))
    (SDer.mono s (sub_cons h.left) (fun _ hz => hz))

theorem cutCount_reloc_sImpR {c : Bool} {Γ Δ Γ_p Δ_p Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hmp : Formula.imp x y ∈ Δ_p)
    (hsubp : ∀ z ∈ Δ₁, z ∈ Δ_p)
    (s : SDer c (x :: Γ_p) (y :: Δ₁))
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    cutCount (reloc_sImpR hm hsubp s h) =
      cutCount (SDer.sImpR hmp hsubp s) := by
  simp only [reloc_sImpR, cutCount_sImpR, cutCount_mono]

theorem ssize_reloc_sImpR {c : Bool} {Γ Δ Γ_p Δ_p Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hmp : Formula.imp x y ∈ Δ_p)
    (hsubp : ∀ z ∈ Δ₁, z ∈ Δ_p)
    (s : SDer c (x :: Γ_p) (y :: Δ₁))
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    ssize (reloc_sImpR hm hsubp s h) =
      ssize (SDer.sImpR hmp hsubp s) := by
  simp only [reloc_sImpR, ssize_sImpR, ssize_mono]

theorem scrk_reloc_sImpR {Γ Δ Γ_p Δ_p Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hmp : Formula.imp x y ∈ Δ_p)
    (hsubp : ∀ z ∈ Δ₁, z ∈ Δ_p)
    (s : SDer true (x :: Γ_p) (y :: Δ₁))
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    scrk (reloc_sImpR hm hsubp s h) = scrk (SDer.sImpR hmp hsubp s) := by
  simp only [reloc_sImpR, scrk_sImpR, scrk_mono]

theorem satCl_reloc_sImpR {c : Bool} {Γ Δ Γ_p Δ_p Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hmp : Formula.imp x y ∈ Δ_p)
    (hsubp : ∀ z ∈ Δ₁, z ∈ Δ_p)
    (s : SDer c (x :: Γ_p) (y :: Δ₁))
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    (SatCl (reloc_sImpR hm hsubp s h) ↔ SatCl (SDer.sImpR hmp hsubp s)) := by
  simp only [reloc_sImpR, SatCl, satCl_mono_iff]

theorem noCopyAll_reloc_sImpR {c : Bool} {Γ Δ Γ_p Δ_p Δ₁ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (hmp : Formula.imp x y ∈ Δ_p)
    (hsubp : ∀ z ∈ Δ₁, z ∈ Δ_p)
    (s : SDer c (x :: Γ_p) (y :: Δ₁))
    (h : CtxLe Γ_p Δ_p Γ Δ) (S : List Formula) :
    (NoCopyAll S (reloc_sImpR hm hsubp s h) ↔ NoCopyAll S (SDer.sImpR hmp hsubp s)) := by
  simp only [NoCopyAll, reloc_sImpR, noCopy_sImpR_iff, noCopy_mono_iff]

/-- **The `→R` promotion.** -/
def RelocStep.promote_sImpR {c : Bool} {Γ Δ Γ_p Δ_p Δ₁ : List Formula} {x y : Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    (hmp : Formula.imp x y ∈ Δ_p) (hsubp : ∀ z ∈ Δ₁, z ∈ Δ_p)
    (s : SDer c (x :: Γ_p) (y :: Δ₁))
    (hm : Formula.imp x y ∈ Δ) (h : CtxLe Γ_p Δ_p Γ Δ) :
    RelocStep (F (SDer.sImpR hmp hsubp s)) :=
  RelocStep.promote W (s := SDer.sImpR hmp hsubp s)
    (r := reloc_sImpR hm hsubp s h)
    (by have hc := cutCount_reloc_sImpR hm hmp hsubp s h; omega)
    (by have hs := ssize_reloc_sImpR hm hmp hsubp s h; omega)
    (fun hcl => (satCl_reloc_sImpR hm hmp hsubp s h).mpr hcl)
    (fun S hnc => (noCopyAll_reloc_sImpR hm hmp hsubp s h S).mpr hnc)

/-! ### 3.3 The `T` child -/

/-- The relocated `T`: the premise's left context `b :: Γ₁` is unchanged, its
right context is weakened from `Δ_p` to `Δ`; the explicit tail `Γ₁` is kept. -/
def reloc_sT {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s : SDer c (b :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) : SDer c Γ Δ :=
  SDer.sT hm (fun z hz => h.left z (hsubp z hz))
    (SDer.mono s (fun _ hz => hz) h.right)

theorem cutCount_reloc_sT {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hmp : Formula.box b ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s : SDer c (b :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    cutCount (reloc_sT hm hsubp s h) = cutCount (SDer.sT hmp hsubp s) := by
  simp only [reloc_sT, cutCount_sT, cutCount_mono]

theorem ssize_reloc_sT {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hmp : Formula.box b ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s : SDer c (b :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    ssize (reloc_sT hm hsubp s h) = ssize (SDer.sT hmp hsubp s) := by
  simp only [reloc_sT, ssize_sT, ssize_mono]

theorem scrk_reloc_sT {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hmp : Formula.box b ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s : SDer true (b :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    scrk (reloc_sT hm hsubp s h) = scrk (SDer.sT hmp hsubp s) := by
  simp only [reloc_sT, scrk_sT, scrk_mono]

theorem satCl_reloc_sT {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hmp : Formula.box b ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s : SDer c (b :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    (SatCl (reloc_sT hm hsubp s h) ↔ SatCl (SDer.sT hmp hsubp s)) := by
  simp only [reloc_sT, SatCl, satCl_mono_iff]

theorem noCopyAll_reloc_sT {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (hmp : Formula.box b ∈ Γ_p)
    (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s : SDer c (b :: Γ₁) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) (S : List Formula) :
    (NoCopyAll S (reloc_sT hm hsubp s h) ↔ NoCopyAll S (SDer.sT hmp hsubp s)) := by
  simp only [NoCopyAll, reloc_sT, noCopy_sT_iff, noCopy_mono_iff]

/-- **The `T` promotion.** -/
def RelocStep.promote_sT {c : Bool} {Γ Δ Γ_p Δ_p Γ₁ : List Formula} {b : Formula}
    {F : SDer c Γ_p Δ_p → SDer c Γ Δ} (W : ParentWrap F)
    (hmp : Formula.box b ∈ Γ_p) (hsubp : ∀ z ∈ Γ₁, z ∈ Γ_p)
    (s : SDer c (b :: Γ₁) Δ_p)
    (hm : Formula.box b ∈ Γ) (h : CtxLe Γ_p Δ_p Γ Δ) :
    RelocStep (F (SDer.sT hmp hsubp s)) :=
  RelocStep.promote W (s := SDer.sT hmp hsubp s)
    (r := reloc_sT hm hsubp s h)
    (by have hc := cutCount_reloc_sT hm hmp hsubp s h; omega)
    (by have hs := ssize_reloc_sT hm hmp hsubp s h; omega)
    (fun hcl => (satCl_reloc_sT hm hmp hsubp s h).mpr hcl)
    (fun S hnc => (noCopyAll_reloc_sT hm hmp hsubp s h S).mpr hnc)

/-! ### 3.4 The `Cut` child -/

/-- The relocated `Cut`: both premises are weakened from `Γ_p (a :: Δ_p)` and
`(a :: Γ_p) Δ_p` to `Γ (a :: Δ)` and `(a :: Γ) Δ`; the cut formula and both
covered formulas are verbatim. -/
def reloc_sCut {Γ Δ Γ_p Δ_p : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ_p (a :: Δ_p)) (v : SDer true (a :: Γ_p) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) : SDer true Γ Δ :=
  SDer.sCut hc (SDer.mono u h.left (sub_cons h.right))
    (SDer.mono v (sub_cons h.left) h.right)

theorem cutCount_reloc_sCut {Γ Δ Γ_p Δ_p : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ_p (a :: Δ_p)) (v : SDer true (a :: Γ_p) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    cutCount (reloc_sCut hc u v h) = cutCount (SDer.sCut hc u v) := by
  simp only [reloc_sCut, cutCount_sCut, cutCount_mono]

theorem ssize_reloc_sCut {Γ Δ Γ_p Δ_p : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ_p (a :: Δ_p)) (v : SDer true (a :: Γ_p) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    ssize (reloc_sCut hc u v h) = ssize (SDer.sCut hc u v) := by
  simp only [reloc_sCut, ssize_sCut, ssize_mono]

theorem scrk_reloc_sCut {Γ Δ Γ_p Δ_p : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ_p (a :: Δ_p)) (v : SDer true (a :: Γ_p) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    scrk (reloc_sCut hc u v h) = scrk (SDer.sCut hc u v) := by
  simp only [reloc_sCut, scrk_sCut, scrk_mono]

theorem satCl_reloc_sCut {Γ Δ Γ_p Δ_p : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ_p (a :: Δ_p)) (v : SDer true (a :: Γ_p) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) :
    (SatCl (reloc_sCut hc u v h) ↔ SatCl (SDer.sCut hc u v)) := by
  simp only [reloc_sCut, SatCl, satCl_mono_iff, noCopy_mono_iff]

theorem noCopyAll_reloc_sCut {Γ Δ Γ_p Δ_p : List Formula} {a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ_p (a :: Δ_p)) (v : SDer true (a :: Γ_p) Δ_p)
    (h : CtxLe Γ_p Δ_p Γ Δ) (S : List Formula) :
    (NoCopyAll S (reloc_sCut hc u v h) ↔ NoCopyAll S (SDer.sCut hc u v)) := by
  simp only [NoCopyAll, reloc_sCut, noCopy_sCut_iff, noCopy_mono_iff]

/-- **The `Cut` promotion.**  A cut child is re-fired at the parent's conclusion;
the cut formula and both discharge obligations are unchanged. -/
def RelocStep.promote_sCut {Γ Δ Γ_p Δ_p : List Formula} {a : Formula}
    {F : SDer true Γ_p Δ_p → SDer true Γ Δ} (W : ParentWrap F)
    (hc : (true : Bool) = true) (u : SDer true Γ_p (a :: Δ_p))
    (v : SDer true (a :: Γ_p) Δ_p) (h : CtxLe Γ_p Δ_p Γ Δ) :
    RelocStep (F (SDer.sCut hc u v)) :=
  RelocStep.promote W (s := SDer.sCut hc u v)
    (r := reloc_sCut hc u v h)
    (by have hc := cutCount_reloc_sCut hc u v h; omega)
    (by have hs := ssize_reloc_sCut hc u v h; omega)
    (fun hcl => (satCl_reloc_sCut hc u v h).mpr hcl)
    (fun S hnc => (noCopyAll_reloc_sCut hc u v h S).mpr hnc)

/-! ## 4. The exact boundary: `CtxLe` is the redundancy of the parent shell -/

/-- At the `→R` shell, `CtxLe` holds exactly when the antecedent is already on
the left and the consequent already on the right: the rule is redundant at its
principal. -/
theorem ctxLe_parentWrap_sImpR {Γ Δ Δ₁ : List Formula} {x y : Formula}
    (hsub : ∀ z ∈ Δ₁, z ∈ Δ) :
    CtxLe (x :: Γ) (y :: Δ₁) Γ Δ ↔ (x ∈ Γ ∧ y ∈ Δ) := by
  constructor
  · intro h
    exact ⟨h.left x (by simp), h.right y (by simp)⟩
  · rintro ⟨hx, hy⟩
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hz
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact hsub z hz

/-- At the `T` shell, `CtxLe` holds exactly when the `T` principal is already on
the left. -/
theorem ctxLe_parentWrap_sT {Γ Δ Γ₁ : List Formula} {b : Formula}
    (hsub : ∀ z ∈ Γ₁, z ∈ Γ) :
    CtxLe (b :: Γ₁) Δ Γ Δ ↔ b ∈ Γ := by
  constructor
  · intro h
    exact h.left b (by simp)
  · intro hb
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      · exact hsub z hz
    · intro z hz
      exact hz

/-- At the `D₁` shell, `CtxLe` holds exactly when the `D₁` principal is already
on the left. -/
theorem ctxLe_parentWrap_sD1 {Γ Δ Γ₁ : List Formula} {φ ψ : Formula}
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) :
    CtxLe (φ :: Γ₁) [] Γ Δ ↔ φ ∈ Γ := by
  constructor
  · intro h
    exact h.left φ (by simp)
  · intro hφ
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hφ
      · exact boxes_subset_self z (hsub z hz)
    · intro z hz
      simp at hz

/-- At the `4` shell, `CtxLe` holds exactly when the boxed principal's content is
already on the right. -/
theorem ctxLe_parentWrap_sFour {Γ Δ Γ₁ : List Formula} {b : Formula}
    (hsub : ∀ z ∈ Γ₁, z ∈ boxes Γ) :
    CtxLe Γ₁ [b] Γ Δ ↔ b ∈ Δ := by
  constructor
  · intro h
    exact h.right b (by simp)
  · intro hb
    refine ⟨?_, ?_⟩
    · intro z hz
      exact boxes_subset_self z (hsub z hz)
    · intro z hz
      rcases List.mem_singleton.mp hz with rfl
      exact hb

/-- `CtxLe` is not vacuous: an `→R` shell whose antecedent is already on the
left and whose consequent is already on the right is a promoting parent. -/
theorem ctxLe_sImpR_example :
    CtxLe [Formula.atom 0, Formula.atom 0] [Formula.atom 1]
      [Formula.atom 0] [Formula.imp (Formula.atom 0) (Formula.atom 1), Formula.atom 1] :=
  ⟨fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · simp at hz,
    fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · simp at hz⟩

/-- The `→R` introduction case: the promotion would need `atom 0 ∈ []`. -/
theorem not_ctxLe_sImpR :
    ¬ CtxLe [Formula.atom 0] [Formula.atom 0] []
      [Formula.imp (Formula.atom 0) (Formula.atom 0)] := by
  intro h
  have hx := h.left (Formula.atom 0) (by simp)
  simp at hx

/-- The `T` introduction case: the promotion would need `atom 0 ∈ [□(atom 0)]`. -/
theorem not_ctxLe_sT :
    ¬ CtxLe [Formula.atom 0] [] [Formula.box (Formula.atom 0)] [] := by
  intro h
  have hx := h.left (Formula.atom 0) (by simp)
  simp at hx

/-- The `D₁` introduction case: the promotion would need `⊥ ∈ [○⊥p]`. -/
theorem not_ctxLe_sD1 :
    ¬ CtxLe [Formula.bot] [] [Formula.ob Formula.bot (Formula.atom 0)] [] := by
  intro h
  have hx := h.left Formula.bot (by simp)
  simp at hx

/-- The `4` introduction case: the promotion would need `atom 0 ∈ [atom 1]`. -/
theorem not_ctxLe_sFour : ¬ CtxLe [] [Formula.atom 0] [] [Formula.atom 1] := by
  intro h
  have hx := h.right (Formula.atom 0) (by simp)
  simp at hx

/-- The cut's premise shape: a cut on `atom 0` at conclusion `[] ⊢ [p → p]`
takes its left premise over `[] ⊢ [atom 0, p → p]`; the promotion would need
`atom 0 ∈ [p → p]`.  This is the `sderOpenCut` instance. -/
theorem not_ctxLe_cut :
    ¬ CtxLe [] [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] []
      [Formula.imp (Formula.atom 0) (Formula.atom 0)] := by
  intro h
  have hx := h.right (Formula.atom 0) (by simp)
  simp at hx

/-- The trim direction is refuted at the same instance: dropping the parent's
material from the child's premise context is not available. -/
theorem not_ctxLe_reverse :
    ¬ CtxLe [] [Formula.imp (Formula.atom 0) (Formula.atom 0)]
      [Formula.atom 0] [Formula.atom 0] := by
  intro h
  have hx := h.right (Formula.imp (Formula.atom 0) (Formula.atom 0)) (by simp)
  simp at hx

/-! ## 5. The status of `derOpenCut` -/

/-- The left premise of the `SDer` open cut: `⊢ p, p → p` by `→R` over `ax`. -/
abbrev sderOpenCutLeft :
    SDer true [] [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  .sImpR (Δ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)])
    (x := Formula.atom 0) (y := Formula.atom 0) (by decide)
    (fun z hz => by simp at hz)
    (.ax (p := 0) (Γ := [Formula.atom 0]) (Δ := [Formula.atom 0]) (by decide) (by decide))

/-- The right premise: `p ⊢ p → p` by `→R` over `ax`. -/
abbrev sderOpenCutRight :
    SDer true [Formula.atom 0] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  .sImpR (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
    (x := Formula.atom 0) (y := Formula.atom 0) (by decide)
    (fun z hz => by simp at hz)
    (.ax (p := 0) (Γ := [Formula.atom 0, Formula.atom 0]) (Δ := [Formula.atom 0])
      (by decide) (by decide))

/-- The `SDer`-level open cut: `⊢ p → p` cut against itself on `p`.  Its cut
conclusion `[] ⊢ [p → p]` is not closed, so it is the variant-level proxy of
`GbMDLInputSat.derOpenCut`. -/
abbrev sderOpenCut : SDer true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  .sCut (Γ := []) (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)]) (a := Formula.atom 0)
    rfl sderOpenCutLeft sderOpenCutRight

/-- The short saturated reconstruction of the open cut's sequent. -/
abbrev derOpenCutSat : SDer true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  .sImpR (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
    (x := Formula.atom 0) (y := Formula.atom 0) (by decide)
    (fun z hz => by simp at hz)
    (.ax (p := 0) (Γ := [Formula.atom 0]) (Δ := [Formula.atom 0]) (by decide) (by decide))

/-- The open cut's conclusion is not closed (restatement of
`GbMDLInputSat.not_discharge_open` at `sderOpenCut`'s type). -/
theorem not_discharge_openCut :
    ¬ Nonempty (Discharge true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)]) :=
  not_discharge_open

theorem weight_sderOpenCut : weight sderOpenCut = 10 := by
  simp [weight, sderOpenCut, sderOpenCutLeft, sderOpenCutRight]

theorem weight_derOpenCutSat : weight derOpenCutSat = 2 := by
  simp [weight, derOpenCutSat]

/-- **No cut is a one-premise parent shell.**  A cut shell adds the fixed
premise's size as well as the variable one's, so `ParentWrap.ssize_succ` fails
whenever the fixed premise is inhabited: the promotion apparatus can never sit
above a cut, whatever the context relation. -/
theorem not_parentWrap_cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    (v : SDer true (a :: Γ) Δ) (hne : Nonempty (SDer true Γ (a :: Δ))) :
    ¬ ParentWrap (fun u : SDer true Γ (a :: Δ) => SDer.sCut hc u v) := by
  obtain ⟨s⟩ := hne
  intro W
  have h := W.ssize_succ s
  rw [ssize_sCut] at h
  have hv := ssize_pos v
  omega

/-- The open cut's parent is the cut node, hence not a `ParentWrap`. -/
theorem not_parentWrap_openCut :
    ¬ ParentWrap (fun u : SDer true []
        [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] =>
      SDer.sCut (Γ := []) (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
        (a := Formula.atom 0) rfl u sderOpenCutRight) :=
  not_parentWrap_cut rfl sderOpenCutRight ⟨sderOpenCutLeft⟩

/-- **The `SDer` open cut is relocatable in one step — by reconstruction, not by
promotion.**  Its sequent has an independent two-node saturated proof, which is
strictly smaller than the cut. -/
def openCut_relocStep : RelocStep sderOpenCut where
  der := derOpenCutSat
  weight_lt := by
    rw [weight_sderOpenCut, weight_derOpenCutSat]
    omega
  satCl := fun _ => by simp only [derOpenCutSat, SatCl]
  noCopyAll := fun _ _ a _ => by simp [derOpenCutSat, NoCopy]

/-- **The exact boundary, kernel-checked.**  The `derOpenCut` shape is untouched
by promotion: its cut conclusion is not closed, its parent is the binary cut node
(hence not a `ParentWrap`), and both context hypotheses a unary promotion would
need fail — at the cut's premise shape and at the `→R` child.  The sequent still
has a `SatCl` derivation, so what is missing is not this promotion. -/
theorem openCut_boundary :
    (¬ Nonempty (Discharge true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)])) ∧
      (¬ ParentWrap (fun u : SDer true []
          [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] =>
        SDer.sCut (Γ := []) (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)])
          (a := Formula.atom 0) rfl u sderOpenCutRight)) ∧
      (¬ CtxLe [] [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 0)] []
        [Formula.imp (Formula.atom 0) (Formula.atom 0)]) ∧
      (¬ CtxLe [Formula.atom 0] [Formula.atom 0] []
        [Formula.imp (Formula.atom 0) (Formula.atom 0)]) ∧
      (∃ s : SDer true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)], SatCl s) :=
  ⟨not_discharge_openCut, not_parentWrap_openCut, not_ctxLe_cut, not_ctxLe_sImpR,
    ⟨derOpenCutSat, by simp only [derOpenCutSat, SatCl]⟩⟩

end Scripture.Vedic.GbMDLPromote
