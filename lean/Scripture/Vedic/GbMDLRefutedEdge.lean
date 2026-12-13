import Scripture.Vedic.GbMDLStrictDeep

/-!
# Layer 3 — GbMDL: the refuted transfer target is uninhabited

`GbMDLStrictDeep` pinned `RankedStrictDeepFoldResidual` to one explicit
refuting edge: strictly-deep row data at the refuted fold target
`Sref = [escPrin, p]`, `Γref = [p]`, `Δref = [escPrin]`, `esc = p → q`, `q`
would refute the residual (`rankedStrictDeep_forbids_refuted`), and the two named
open inputs refute that inhabitation
(`not_row_at_refuted_of_satClSStep_of_inputSatCl`).  Its docstring recorded the
structural obstruction suggested by the target's shape — the escape principal
`escPrin ∈ Sref` forces the premise's tail to be empty, and a `→L` at the cut
formula would need a premise over an `esc`-only context — but the semantic
invariant needed to turn that into a proof was not formalized.

This module formalizes it, and thereby settles the dichotomy: **there is no
strictly-deep row data at the refuted target**.  The refuting edge is eliminated.

## What is proved

### §1. The atom-only sequent lemma

* `atom_deriv` — a rank-zero derivation of a sequent whose two contexts contain
  only atoms and `⊥` must have a shared atom or `⊥` on the left.  Only `ax`,
  `botL` and `Cut` can occur (every other principal is an implication, box or
  obligation, none of which such a context can contain).
* `not_derivable_p_p_q` is the instance `[p, p] ⊢ [q]` (no shared atom, no
  `⊥` on the left).

### §2. The semantic refutation of an `esc`-only premise

`false_of_sder_esc_left`: a derivation whose left context consists of `esc` only
and whose right context is atom-or-`⊥` is impossible.  In the one-world
all-atoms-false m-frame `esc = p → q` is true while every atom and `⊥` is false,
so `Holds` fails and soundness (`SDer.sound`) refutes the derivation.  This is
the "un-sound premise" of `GbMDLStrictDeep`'s frontier note, fully formalized.

### §3. The strict-deep use cannot exist

The two shape predicates `CtxL`/`CtxR` describe the refuted target's contexts
(`esc`, the cut formula, atoms, `⊥` on the left; atoms and `⊥` on the right).

* `not_uses_no_a_left` — if the cut formula does not occur in the left context,
  it is never used: with `a ∉ Γ` the only rules that survive on such contexts are
  `ax`, `botL`, a `→L` at `esc` (whose premise tail again avoids `a`) and `Cut`
  (on a rank-zero formula, hence not `a`).  So `Uses a u` is false.
* `not_uses_row_shape` — **the row-shape theorem**: on any derivation satisfying
  the row invariants (`SatCl`, `NoCopyAll` for a component containing `a`, every
  atom of the left context in that component, `⊥` likewise), the cut formula is
  never used.  `a` can only enter the left context of a node through a `Cut`
  spine, and `SatCl` extends the avoided component by every cut formula along
  that spine; hence a `→L` at `a` (the only form of use, the other principal
  shapes being box/obligation ones absent from both contexts) can only occur
  where its premise tail is a subset of `{esc}`.  Its first premise
  `Γ₁ ⊢ x :: Δ` then has an `esc`-only left context and atom-or-`⊥` right
  context, so §2 refutes it.  Note the hypothesis is only `Uses`, not `DeepUse`:
  the argument also excludes root uses.

### §4. The target

* `not_uses_row_data` — the data-level no-use theorem: **no** row data at the
  refuted target (the four contexts, the escape principal, both derivations,
  `SatClS Sref` at the row cut, both rank bounds, `a ∉ Γref`, `a ∉ Δref`) has a
  right premise that uses the cut formula.  The escape principal in `Sref`
  empties the right premise's tail (`escPrin ∉ Δ'`) and, with `a ∉ Δ₁`, the
  left premise's tail; the row's `SatCl` supplies the `NoCopy` component
  `sub a ++ Sref`; the two context shapes are as in §3; and the cut formula is
  not `esc` (§1).
* `refuted_row_data_false`, `not_row_at_refuted` — the contradictory-data
  corollaries.  `not_row_at_refuted` has exactly the binder list of
  `GbMDLStrictDeep.not_row_at_refuted_of_satClSStep_of_inputSatCl`, minus the two
  named inputs: the same hypotheses now close without them.
* `not_strictDeepInhabited_refuted` — **the decision**: `StrictDeepInhabited
  Sref 0 Γref Δref esc q` is false.  The strictly-deep dichotomy at the refuted
  transfer target is decided on the non-inhabitation side.
* `strictDeepInhabited_refuted_iff_false`, `refuted_edge_eliminated` — the
  dichotomy and the elimination of the edge in the form of the residual: no
  strictly-deep row data sits at the only located refuting shape, so
  `RankedStrictDeepFoldResidual` has no counterexample of that shape and the
  edge theorem `rankedStrictDeep_forbids_refuted` is vacuous rather than
  restrictive.  Hence `RankedStrictDeepFoldResidual` survives at its only known
  candidate; what remains of it is exactly the two genuinely open inputs
  (`SatClSStep`, `InputSatClUniform`) and strictly-deep shapes other than the
  refuted target, and at this target the deep-use side of `RootImpRRow` is
  refuted outright, not merely open.

## What remains, exactly

1. **`RankedStrictDeepFoldResidual` is not decided, and is not refuted at the
   refuted target.**  §4 removes the only located counterexample shape: no
   strictly-deep row data exists at `(Sref, Γref, Δref, esc → q)`.  Hence the
   edge `not_rankedStrictDeep_of_strictDeepInhabited` has no instances, and the
   residual is not refuted by the target.  The residual therefore survives at
   its only known candidate, and its remaining content is the two named open
   inputs plus strictly-deep row data at *other* shapes — no such shape is known
   to exist or to be refutable.
2. **`RootImpRRow`'s deep-use side at the refuted target is refuted**, not
   merely open: `not_uses_row_shape` excludes even root uses there, so no row
   instance at that shape can supply the `Hdeep` hypothesis.  The row theorem
   itself is unchanged: it follows from `RankedStrictDeepFoldResidual` and
   `CutFoldObligation` (`rootImpRRow_of_cutFold_rankedStrict`), or from the two
   open inputs (`rootImpRRow_of_satClSStep_of_inputSatCl`).
3. **The strictly-deep surface elsewhere is untouched.**  `GbMDLStrictDeep` §1's
   census (a strictly-deep use descends through every rule form) and §2's
   inhabited, fold-positive instance stand; this module says nothing about any
   strictly-deep shape other than the refuted transfer target.
4. **Precisely what §4 refutes.**  The theorem refutes *use-bearing* row data at
   the target: `not_uses_row_data` excludes both strictly-deep and root uses of
   the cut formula (`Uses`, not `DeepUse`, is the conclusion), and
   `not_strictDeepInhabited_refuted` reads that off the `DeepUse` component.
   Whether the target admits *passive* row data (`¬ Uses a R'`, with the root
   `→R` node's implication killed in advance) is not addressed — such data
   would not refute the residual, whose instances (`ResidualInhabited`,
   `RankedStrictDeepFoldResidual`) all carry the `Uses`/`DeepUse` hypothesis.

**Frontier sentence.**  The strictly-deep dichotomy at the refuted transfer
target is decided on the non-inhabitation side: no strictly-deep row data sits
at `Sref`/`Γref`/`Δref`/`esc → q` (`not_strictDeepInhabited_refuted`), because
the cut formula's only possible use is a `→L` node reached along a `Cut` spine
whose `SatCl` obligations force its premise tail into `{esc}`, and such a premise
is unsound in the one-world all-atoms-false m-frame
(`not_uses_row_shape`, `false_of_sder_esc_left`); hence the residual's only
located refuting edge is eliminated (`refuted_edge_eliminated`) and
`RankedStrictDeepFoldResidual` survives at that candidate, leaving the residual
open exactly at the two named inputs `SatClSStep` and `InputSatClUniform` and at
strictly-deep shapes other than the refuted target, with no known counterexample
anywhere.

## Build order

1. §1's `atom_deriv` and `not_derivable_p_p_q`.
2. §2's frame evaluation lemmas and `false_of_sder_esc_left`.
3. §3's `CtxL`/`CtxR`, `not_uses_no_a_left`, and `not_uses_row_shape`.
4. §4's `not_uses_row_data`, the target theorem, and the corollaries.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Every declaration's axiom
set is a subset of `[propext, Classical.choice, Quot.sound]`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLRefutedEdge

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCbB
open Scripture.Vedic.GbMDLDeepUse
open Scripture.Vedic.GbMDLDeepUseFold
open Scripture.Vedic.GbMDLDeepUseTransfer
open Scripture.Vedic.GbMDLResidualRoot
open Scripture.Vedic.GbMDLDeepBranch
open Scripture.Vedic.GbMDLTargetRank
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLStrictDeep

/-! ## 1. The atom-only sequent lemma -/

/-- **Atom availability.**  A rank-zero derivation of a sequent whose contexts
contain only atoms and `⊥` must have a shared atom or `⊥` on the left: every
other rule requires an implication, box or obligation principal, none of which
such a context can contain. -/
theorem atom_deriv {Γ Δ : List Formula} (u : SDer true Γ Δ)
    (hscrk : scrk u = 0)
    (hΓ : ∀ z ∈ Γ, (∃ n, z = Formula.atom n) ∨ z = Formula.bot)
    (hΔ : ∀ z ∈ Δ, (∃ n, z = Formula.atom n) ∨ z = Formula.bot) :
    (∃ n, Formula.atom n ∈ Γ ∧ Formula.atom n ∈ Δ) ∨ Formula.bot ∈ Γ := by
  induction u with
  | ax hp hq => exact Or.inl ⟨_, hp, hq⟩
  | botL hb => exact Or.inr hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      rcases hΓ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sImpR hm hsub s ih =>
      rcases hΔ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sFour hm hsub s ih =>
      rcases hΔ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sT hm hsub s ih =>
      rcases hΓ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rcases hΓ _ h1 with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sD1 h1 hsub s ih =>
      rcases hΓ _ h1 with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      rcases hΓ _ h1 with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i c
      have hrc : rank c = 0 := by rw [scrk_sCut] at hscrk; omega
      have hs1 : scrk s1 = 0 := by rw [scrk_sCut] at hscrk; omega
      have hs2 : scrk s2 = 0 := by rw [scrk_sCut] at hscrk; omega
      have hcR : (∃ n, c = Formula.atom n) ∨ c = Formula.bot := by
        rcases (rank_eq_zero_iff c).mp hrc with h | h
        · exact Or.inr h
        · exact Or.inl h
      rcases ih1 hs1 hΓ (fun z hz => by
          rcases List.mem_cons.mp hz with h | hz
          · rw [h]; exact hcR
          · exact hΔ z hz) with ⟨n, hn1, hn2⟩ | hb
      · rcases List.mem_cons.mp hn2 with hnc | hnΔ
        · rcases ih2 hs2 (fun z hz => by
              rcases List.mem_cons.mp hz with h | hz
              · rw [h]; exact hcR
              · exact hΓ z hz) hΔ with ⟨m, hm1, hm2⟩ | hb2
          · rcases List.mem_cons.mp hm1 with hmc | hmΓ
            · exact Or.inl ⟨n, hn1, by rw [hnc.trans hmc.symm]; exact hm2⟩
            · exact Or.inl ⟨m, hmΓ, hm2⟩
          · rcases List.mem_cons.mp hb2 with hbc | hbΓ
            · exact absurd (hbc.trans hnc.symm) (by intro h; cases h)
            · exact Or.inr hbΓ
        · exact Or.inl ⟨n, hn1, hnΔ⟩
      · exact Or.inr hb

/-- `[p, p] ⊢ [q]` has no shared atom and no `⊥` on the left, so it is not
derivable at rank zero: this is what excludes the case `a = esc`. -/
theorem not_derivable_p_p_q {Γ Δ : List Formula} (u : SDer true Γ Δ)
    (hΓ : ∀ z ∈ Γ, z = p)
    (hΔ : ∀ z ∈ Δ, z = q) (hscrk : scrk u = 0) : False := by
  have hΓ' : ∀ z ∈ Γ, (∃ n, z = Formula.atom n) ∨ z = Formula.bot := by
    intro z hz
    rw [hΓ z hz]
    exact Or.inl ⟨0, rfl⟩
  have hΔ' : ∀ z ∈ Δ, (∃ n, z = Formula.atom n) ∨ z = Formula.bot := by
    intro z hz
    rw [hΔ z hz]
    exact Or.inl ⟨1, rfl⟩
  rcases atom_deriv u hscrk hΓ' hΔ' with ⟨n, hn1, hn2⟩ | hb
  · have h1 : n = 0 := Formula.atom.inj (by simpa [p] using hΓ _ hn1)
    have h2 : n = 1 := Formula.atom.inj (by simpa [q] using hΔ _ hn2)
    omega
  · exact absurd (hΓ _ hb) (by intro h; cases h)

/-! ## 2. The semantic refutation of an `esc`-only premise -/

/-- In the one-world all-atoms-false m-frame, the escape antecedent `p → q` is
true. -/
theorem eval_esc_false_frame :
    (oneWorld).eval (fun _ _ => false) esc 0 = true := by
  simp [Frame.eval, esc, p, q]

/-- Atoms and `⊥` are false in that frame. -/
theorem eval_atom_or_bot_false {z : Formula}
    (hz : (∃ n, z = Formula.atom n) ∨ z = Formula.bot) :
    (oneWorld).eval (fun _ _ => false) z 0 = false := by
  rcases hz with ⟨n, rfl⟩ | rfl
  · simp [Frame.eval]
  · simp [Frame.eval]

/-- **No derivation over an `esc`-only left context and an atom-or-`⊥` right
context.**  Soundness in the one-world all-atoms-false m-frame refutes it. -/
theorem false_of_sder_esc_left {Γ Δ : List Formula} (u : SDer true Γ Δ)
    (hΓ : ∀ z ∈ Γ, z = esc)
    (hΔ : ∀ z ∈ Δ, (∃ n, z = Formula.atom n) ∨ z = Formula.bot) : False := by
  have h := SDer.sound u 1 oneWorld oneWorld_mframe (fun _ _ => false) 0
    (fun z hz => by
      rw [hΓ z hz]
      exact eval_esc_false_frame)
  obtain ⟨δ, hδ, hδt⟩ := h
  have hf : (oneWorld).eval (fun _ _ => false) δ 0 = false :=
    eval_atom_or_bot_false (hΔ δ hδ)
  rw [hf] at hδt
  cases hδt

/-! ## 3. The row-shape no-use theorems -/

/-- The refuted target's left-context shape: `esc`, the cut formula, atoms and
`⊥`. -/
def CtxL (a : Formula) (Γ : List Formula) : Prop :=
  ∀ z ∈ Γ, z = esc ∨ z = a ∨ (∃ n, z = Formula.atom n) ∨ z = Formula.bot

/-- The refuted target's right-context shape: atoms and `⊥`. -/
def CtxR (Δ : List Formula) : Prop :=
  ∀ z ∈ Δ, (∃ n, z = Formula.atom n) ∨ z = Formula.bot

/-- **No use of a formula absent from the left context.**  On the target's
context shapes, a derivation with `a ∉ Γ` never uses `a`: the surviving rules are
`ax`/`botL` (whose `Uses` clause is a constructor mismatch), a `→L` at `esc`
(whose premise contexts again omit `a`), and `Cut` on a rank-zero formula (which
is never `a`, of positive rank). -/
theorem not_uses_no_a_left {x y a : Formula} (ha : a = Formula.imp x y)
    (hae : a ≠ esc) (hrank : rank a = 1) :
    ∀ {Γ Δ : List Formula} (u : SDer true Γ Δ),
      CtxL a Γ → CtxR Δ → a ∉ Γ → scrk u = 0 → ¬ Uses a u := by
  intro Γ Δ u
  induction u with
  | ax hp hq =>
      intro hΓ hΔ haΓ hscrk hu
      simp only [Uses] at hu
      exact absurd hu (fun h => imp_ne_atom x y _ (ha ▸ h))
  | botL hb =>
      intro hΓ hΔ haΓ hscrk hu
      simp only [Uses] at hu
      exact absurd hu (fun h => imp_ne_bot x y (ha ▸ h))
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ Γ₁ xc yc
      intro hΓ hΔ haΓ hscrk hu
      simp only [Uses] at hu
      have hscrk1 : scrk s1 = 0 := by rw [scrk_sImpL] at hscrk; omega
      have hscrk2 : scrk s2 = 0 := by rw [scrk_sImpL] at hscrk; omega
      have hnot1 : a ∉ Γ₁ := fun hin => haΓ (hsub _ hin)
      rcases hΓ _ hm with h | h | ⟨n, hn⟩ | hb
      · obtain ⟨rfl, rfl⟩ := Formula.imp.inj h
        rcases hu with hu | hu1 | hu2
        · exact hae hu
        · exact ih1 (fun z hz => hΓ z (hsub z hz))
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact Or.inl ⟨0, rfl⟩
              · exact hΔ z hz)
            hnot1 hscrk1 hu1
        · exact ih2 (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
              · exact hΓ z (hsub z hz))
            (fun z hz => hΔ z hz)
            (fun hin => by
              rcases List.mem_cons.mp hin with hq | hin
              · exact absurd (ha ▸ hq) (imp_ne_atom x y 1)
              · exact hnot1 hin)
            hscrk2 hu2
      · exact haΓ (h ▸ hm)
      · cases hn
      · cases hb
  | sImpR hm hsub s ih =>
      intro hΓ hΔ haΓ hscrk hu
      rcases hΔ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sFour hm hsub s ih =>
      intro hΓ hΔ haΓ hscrk hu
      rcases hΔ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sT hm hsub s ih =>
      intro hΓ hΔ haΓ hscrk hu
      rcases hΓ _ hm with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ haΓ hscrk hu
      rcases hΓ _ h1 with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sD1 h1 hsub s ih =>
      intro hΓ hΔ haΓ hscrk hu
      rcases hΓ _ h1 with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro hΓ hΔ haΓ hscrk hu
      rcases hΓ _ h1 with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ c
      intro hΓ hΔ haΓ hscrk hu
      simp only [Uses] at hu
      have hrc : rank c = 0 := by rw [scrk_sCut] at hscrk; omega
      have hscrk1 : scrk s1 = 0 := by rw [scrk_sCut] at hscrk; omega
      have hscrk2 : scrk s2 = 0 := by rw [scrk_sCut] at hscrk; omega
      have hcR : (∃ n, c = Formula.atom n) ∨ c = Formula.bot := by
        rcases (rank_eq_zero_iff c).mp hrc with h | h
        · exact Or.inr h
        · exact Or.inl h
      have haΓ' : a ∉ c :: Γ₀ := by
        intro hin
        rcases List.mem_cons.mp hin with h | hin
        · rcases hcR with ⟨n, hn⟩ | hb
          · exact absurd (ha ▸ h.trans hn) (imp_ne_atom x y n)
          · exact absurd (ha ▸ h.trans hb) (imp_ne_bot x y)
        · exact haΓ hin
      rcases hu with hu1 | hu2
      · exact ih1 hΓ (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hcR
          · exact hΔ z hz) haΓ hscrk1 hu1
      · exact ih2 (fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · rcases hcR with ⟨n, hn⟩ | hb
            · exact Or.inr (Or.inr (Or.inl ⟨n, hn⟩))
            · exact Or.inr (Or.inr (Or.inr hb))
          · exact hΓ z hz) hΔ haΓ' hscrk2 hu2

/-- **The row-shape no-use theorem.**  On the refuted target's context shapes,
under `SatCl`, `NoCopyAll S` (with `a ∈ S`, every atom of the left context in
`S`, and `⊥` in `S` whenever it occurs on the left), the cut formula is never
used.  A use of `a` can only be a `→L` at `a`; such nodes are reached along a
`Cut` spine (every other rule removes `a` from the premise contexts), and `SatCl`
puts every cut formula of the spine into the avoided component, so the node's
premise tail is `esc`-only and its first premise is refuted by §2. -/
theorem not_uses_row_shape {x y a : Formula} (ha : a = Formula.imp x y)
    (hae : a ≠ esc) (hx0 : rank x = 0) (hrank : rank a = 1) :
    ∀ {Γ Δ : List Formula} (u : SDer true Γ Δ) {S : List Formula},
      CtxL a Γ → CtxR Δ → scrk u = 0 → SatCl u → NoCopyAll S u → a ∈ S →
      (∀ n, Formula.atom n ∈ Γ → Formula.atom n ∈ S) →
      (Formula.bot ∈ Γ → Formula.bot ∈ S) → ¬ Uses a u := by
  intro Γ Δ u
  induction u with
  | ax hp hq =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      simp only [Uses] at hu
      exact absurd hu (fun h => imp_ne_atom x y _ (ha ▸ h))
  | botL hb =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      simp only [Uses] at hu
      exact absurd hu (fun h => imp_ne_bot x y (ha ▸ h))
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      rename_i Γ₀ Δ₀ Γ₁ xc yc
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      simp only [Uses] at hu
      have hscrk1 : scrk s1 = 0 := by rw [scrk_sImpL] at hscrk; omega
      have hscrk2 : scrk s2 = 0 := by rw [scrk_sImpL] at hscrk; omega
      have hcl' := (satCl_sImpL (s1 := s1) (s2 := s2)).mp hcl
      have hn : ∀ b ∈ S, b ∉ Γ₁ ∧ NoCopy b s1 ∧ NoCopy b s2 := by
        intro b hb
        have h := hS b hb
        simpa only [NoCopy] using h
      have hnot1 : a ∉ Γ₁ := (hn a haS).1
      rcases hΓ _ hm with h | h | ⟨n, hn'⟩ | hb'
      · obtain ⟨rfl, rfl⟩ := Formula.imp.inj h
        rcases hu with hu | hu1 | hu2
        · exact hae hu
        · exact ih1 (S := S) (fun z hz => hΓ z (hsub z hz))
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact Or.inl ⟨0, rfl⟩
              · exact hΔ z hz)
            hscrk1 hcl'.1 (fun b hb => (hn b hb).2.1) haS
            (fun m hm' => hAtoms m (hsub _ hm'))
            (fun hb => hBot (hsub _ hb)) hu1
        · exact not_uses_no_a_left ha hae hrank s2
            (fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hz
              · exact Or.inr (Or.inr (Or.inl ⟨1, rfl⟩))
              · exact hΓ z (hsub z hz))
            hΔ
            (fun hin => by
              rcases List.mem_cons.mp hin with hq | hin
              · exact absurd (ha ▸ hq) (imp_ne_atom x y 1)
              · exact hnot1 hin)
            hscrk2 hu2
      · -- principal is `a`: the tail is `esc`-only and the first premise is unsound
        have hxc : xc = x := (Formula.imp.inj (h.trans ha)).1
        have hxc0 : rank xc = 0 := by rw [hxc]; exact hx0
        have htail : ∀ z ∈ Γ₁, z = esc := by
          intro z hz
          have hzΓ : z ∈ Γ₀ := hsub _ hz
          rcases hΓ _ hzΓ with h1 | h2 | ⟨m, hm2⟩ | hb2
          · exact h1
          · exact absurd (h2 ▸ hz) (hn a haS).1
          · exact absurd (hm2 ▸ hz) (hn _ (hAtoms m (hm2 ▸ hzΓ))).1
          · exact absurd (hb2 ▸ hz) (hn _ (hBot (hb2 ▸ hzΓ))).1
        apply false_of_sder_esc_left s1 htail
        intro z hzz
        rcases List.mem_cons.mp hzz with hzx | hzz
        · rcases (rank_eq_zero_iff xc).mp hxc0 with hxb | ⟨m, hm3⟩
          · exact Or.inr (by rw [hzx]; exact hxb)
          · exact Or.inl ⟨m, by rw [hzx]; exact hm3⟩
        · exact hΔ z hzz
      · cases hn'
      · cases hb'
  | sImpR hm hsub s ih =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      rcases hΔ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sFour hm hsub s ih =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      rcases hΔ _ hm with ⟨n, hn⟩ | hb
      · cases hn
      · cases hb
  | sT hm hsub s ih =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      rcases hΓ _ hm with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      rcases hΓ _ h1 with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sD1 h1 hsub s ih =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      rcases hΓ _ h1 with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      rcases hΓ _ h1 with h | h | ⟨n, hn⟩ | hb
      · cases h
      · cases (ha ▸ h)
      · cases hn
      · cases hb
  | sCut hc s1 s2 ih1 ih2 =>
      rename_i c
      intro S hΓ hΔ hscrk hcl hS haS hAtoms hBot hu
      simp only [Uses] at hu
      have hrc : rank c = 0 := by rw [scrk_sCut] at hscrk; omega
      have hscrk1 : scrk s1 = 0 := by rw [scrk_sCut] at hscrk; omega
      have hscrk2 : scrk s2 = 0 := by rw [scrk_sCut] at hscrk; omega
      have hcR : (∃ n, c = Formula.atom n) ∨ c = Formula.bot := by
        rcases (rank_eq_zero_iff c).mp hrc with h | h
        · exact Or.inr h
        · exact Or.inl h
      obtain ⟨hSub, hcl1, hcl2⟩ := (satCl_cut hc s1 s2).mp hcl
      obtain ⟨hn1, hn2⟩ := (noCopyAll_cut_iff hc s1 s2).mp hS
      have hS1 : NoCopyAll (c :: S) s1 := by
        intro b hb
        rcases List.mem_cons.mp hb with hbc | hb
        · exact hbc ▸ (hSub c (self_mem_sub c)).1
        · exact hn1 b hb
      have hS2 : NoCopyAll (c :: S) s2 := by
        intro b hb
        rcases List.mem_cons.mp hb with hbc | hb
        · exact hbc ▸ (hSub c (self_mem_sub c)).2
        · exact hn2 b hb
      have hcS : a ∈ c :: S := List.mem_cons_of_mem c haS
      rcases hu with hu1 | hu2
      · exact ih1 (S := c :: S) hΓ (fun z hz => by
          rcases List.mem_cons.mp hz with hc | hz
          · exact hc ▸ hcR
          · exact hΔ z hz) hscrk1 hcl1 hS1 hcS
          (fun n hn => List.mem_cons_of_mem c (hAtoms n hn))
          (fun hb => List.mem_cons_of_mem c (hBot hb)) hu1
      · exact ih2 (S := c :: S) (fun z hz => by
          rcases List.mem_cons.mp hz with hc | hz
          · exact hc ▸ (by
              rcases hcR with ⟨n, hn⟩ | hb
              · exact Or.inr (Or.inr (Or.inl ⟨n, hn⟩))
              · exact Or.inr (Or.inr (Or.inr hb)))
          · exact hΓ z hz) hΔ hscrk2 hcl2 hS2 hcS
          (fun n hn => by
            rcases List.mem_cons.mp hn with h | hn
            · exact h ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem c (hAtoms n hn))
          (fun hb => by
            rcases List.mem_cons.mp hb with h | hb
            · exact h ▸ List.mem_cons_self
            · exact List.mem_cons_of_mem c (hBot hb)) hu2

/-! ## 4. The refuted target -/

/-- **The data-level no-use theorem for the refuted target.**  Any row data at
the refuted transfer target (the four contexts, the escape principal, both
derivations, `SatClS Sref` at the row cut and the two rank bounds, `a ∉ Γref`,
`a ∉ Δref`) has a right premise that never uses the cut formula.  The proof
unpacks the closure, derives the two forced tail facts (`Δ₁ = []` and
`Δ' = []`) and `a ≠ esc`, then applies §3. -/
theorem not_uses_row_data {Δ₁ Δ' : List Formula} {a x y : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δref)
    (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δref)
    (Q : SDer true (x :: Γref) (y :: Δ₁))
    (hm' : Formula.imp esc q ∈ Δref)
    (hsub' : ∀ v ∈ Δ', v ∈ Δref)
    (R' : SDer true (esc :: a :: Γref) (q :: Δ'))
    (hS : SatClS Sref (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δref) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')))
    (hL : scrk (SDer.sImpR (Δ := a :: Δref) hm hsub Q) ≤ 0)
    (hR : scrk (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')
      ≤ 0)
    (hrank : rank a = 0 + 1) (hΓ : a ∉ Γref) (hΔ : a ∉ Δref) :
    ¬ Uses a R' := by
  have hsQ : scrk Q = 0 := by
    have h := hL
    rw [scrk_sImpR] at h
    omega
  have hsR : scrk R' = 0 := by
    have h := hR
    rw [scrk_sImpR] at h
    omega
  have hx0 : rank x = 0 := by
    have h := hrank
    rw [ha, rank_imp] at h
    have hmx : max (rank x) (rank y) = 0 := by omega
    have hle := Nat.le_max_left (rank x) (rank y)
    omega
  -- the row's closure invariants
  obtain ⟨-, hclR, -, hnR, havΔ₁, -, -, haΔ₁⟩ := rootImpR_invariants hS
  have hΔ₁nil : Δ₁ = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    rcases List.mem_cons.mp (hsub v hv) with h | h
    · exact haΔ₁ (h ▸ hv)
    · have hv' : v = escPrin := by simpa [Δref] using h
      exact havΔ₁ escPrin (by simp [Sref]) (hv' ▸ hv)
  have hnotEscPrinΔ' : escPrin ∉ Δ' := fun hmem =>
    ((noCopy_sImpR_iff).mp (hnR escPrin (by simp [Sref]))).1 hmem
  have hΔ'nil : Δ' = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    have hv' : v = escPrin := by
      have := hsub' v hv
      simpa [Δref] using this
    exact hnotEscPrinΔ' (hv' ▸ hv)
  -- the cut formula is not `esc`: the left premise over `[p, p]` would derive
  -- `[q]`, which §1 excludes
  have hae : a ≠ esc := by
    intro hae
    have hxy : x = p ∧ y = q := Formula.imp.inj (by rw [← ha]; exact hae)
    obtain ⟨rfl, rfl⟩ := hxy
    have hΓp : ∀ z ∈ p :: Γref, z = p := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · rw [Γref] at hz
        rw [List.mem_singleton] at hz
        exact hz
    have hΔq : ∀ z ∈ q :: Δ₁, z = q := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · rw [hΔ₁nil] at hz
        simp at hz
    exact not_derivable_p_p_q Q hΓp hΔq hsQ
  -- the `→R` premise's closure and context shape
  obtain ⟨hSubAll, -, hclR'⟩ :=
    (satCl_cut rfl (SDer.sImpR (Δ := a :: Δref) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')).mp hS.1
  obtain ⟨-, hnR'⟩ :=
    (noCopyAll_cut_iff rfl (SDer.sImpR (Δ := a :: Δref) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')).mp hS.2
  have hclR'' : SatCl R' := (satCl_sImpR).mp hclR'
  have hSR' : NoCopyAll (sub a ++ Sref) R' := by
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ((noCopy_sImpR_iff).mp (hSubAll b hb).2).2
    · exact ((noCopy_sImpR_iff).mp (hnR' b hb)).2
  have hCtxL : CtxL a (esc :: a :: Γref) := by
    intro z hz
    rcases List.mem_cons.mp hz with h | hz
    · exact Or.inl h
    rcases List.mem_cons.mp hz with h | hz
    · exact Or.inr (Or.inl h)
    · have hzp : z = p := by
        rw [Γref] at hz
        simpa using hz
      exact Or.inr (Or.inr (Or.inl ⟨0, hzp⟩))
  have hCtxR : CtxR (q :: Δ') := by
    intro z hz
    rcases List.mem_cons.mp hz with h | hz
    · exact Or.inl ⟨1, h⟩
    · rw [hΔ'nil] at hz
      simp at hz
  have hAtoms : ∀ n, Formula.atom n ∈ esc :: a :: Γref →
      Formula.atom n ∈ sub a ++ Sref := by
    intro n hn
    rcases List.mem_cons.mp hn with h | hn
    · exact absurd h.symm (imp_ne_atom p q n)
    rcases List.mem_cons.mp hn with h | hn
    · exact absurd (ha ▸ h.symm) (imp_ne_atom x y n)
    · have hnp : Formula.atom n = p := by
        rw [Γref] at hn
        simpa using hn
      rw [hnp]
      exact List.mem_append_right _ (by simp [Sref])
  have hBot : Formula.bot ∈ esc :: a :: Γref → Formula.bot ∈ sub a ++ Sref := by
    intro hb
    rcases List.mem_cons.mp hb with h | hb
    · cases h
    rcases List.mem_cons.mp hb with h | hb
    · cases (ha ▸ h)
    · rw [Γref] at hb
      simp at hb
  exact not_uses_row_shape ha hae hx0 hrank R' hCtxL hCtxR hsR hclR'' hSR'
    (List.mem_append_left _ (self_mem_sub a)) hAtoms hBot

/-- **The refuted transfer target carries no strictly-deep row data.**  The
strictly-deep dichotomy at `Sref`/`Γref`/`Δref`/`esc → q` is decided on the
non-inhabitation side. -/
theorem not_strictDeepInhabited_refuted :
    ¬ StrictDeepInhabited Sref 0 Γref Δref esc q := by
  rintro ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, hL, hR, hrank, hdeep,
    hΓ, hΔ⟩
  exact not_uses_row_data ha hm hsub Q hm' hsub' R' hS hL hR hrank hΓ hΔ hdeep.1

/-- **The dichotomy, as an equivalence.**  There is no strictly-deep row data at
the refuted transfer target. -/
theorem strictDeepInhabited_refuted_iff_false :
    StrictDeepInhabited Sref 0 Γref Δref esc q ↔ False :=
  ⟨not_strictDeepInhabited_refuted, False.elim⟩

/-- **The refuting edge is eliminated.**  The only located counterexample shape
of `RankedStrictDeepFoldResidual` cannot be realized: inhabitation at the refuted
target is impossible, so the residual has no counterexample there. -/
theorem refuted_edge_eliminated :
    ¬ (StrictDeepInhabited Sref 0 Γref Δref esc q ∧ ¬ RankedStrictDeepFoldResidual) :=
  fun h => not_strictDeepInhabited_refuted h.1

/-- **The data-level refutation.**  Row data at the refuted transfer target whose
right premise uses the cut formula is contradictory (the use hypothesis is
supplied by `not_uses_row_data`; this corollary states it in the form of the
already-known refuting edge). -/
theorem refuted_row_data_false {Δ₁ Δ' : List Formula} {a x y : Formula}
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δref)
    (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δref)
    (Q : SDer true (x :: Γref) (y :: Δ₁))
    (hm' : Formula.imp esc q ∈ Δref)
    (hsub' : ∀ v ∈ Δ', v ∈ Δref)
    (R' : SDer true (esc :: a :: Γref) (q :: Δ'))
    (hS : SatClS Sref (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δref) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')))
    (hL : scrk (SDer.sImpR (Δ := a :: Δref) hm hsub Q) ≤ 0)
    (hR : scrk (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')
      ≤ 0)
    (hrank : rank a = 0 + 1)
    (hU : Uses a R') (hΓ : a ∉ Γref) (hΔ : a ∉ Δref) :
    False :=
  not_uses_row_data ha hm hsub Q hm' hsub' R' hS hL hR hrank hΓ hΔ hU

/-- **The two-input corollary, unconditionally.**  The conclusion that
`GbMDLStrictDeep.not_row_at_refuted_of_satClSStep_of_inputSatCl` drew from the
two named open inputs is now a theorem with those inputs removed — and with
`Uses` rather than the strictly-deep refinement. -/
theorem not_row_at_refuted {Δ₁ Δ' : List Formula} {a x y : Formula}
    (hm' : Formula.imp esc q ∈ Δref)
    (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δref)
    (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δref)
    (Q : SDer true (x :: Γref) (y :: Δ₁))
    (hsub' : ∀ v ∈ Δ', v ∈ Δref)
    (R' : SDer true (esc :: a :: Γref) (q :: Δ'))
    (hS : SatClS Sref (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δref) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')))
    (hL : scrk (SDer.sImpR (Δ := a :: Δref) hm hsub Q) ≤ 0)
    (hR : scrk (SDer.sImpR (Γ := a :: Γref) (Δ := Δref) (Δ₁ := Δ') hm' hsub' R')
      ≤ 0)
    (hrank : rank a = 0 + 1)
    (hU : Uses a R') (hΓ : a ∉ Γref) (hΔ : a ∉ Δref) :
    False :=
  refuted_row_data_false ha hm hsub Q hm' hsub' R' hS hL hR hrank hU hΓ hΔ

end Scripture.Vedic.GbMDLRefutedEdge
