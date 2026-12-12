import Scripture.Vedic.GbMDLDeepBranch

/-!
# Layer 3 — GbMDL: the strictly-deep surface — inhabited, censused, and its refuting edge

`GbMDLDeepBranch` reduced the `→R`-root row to its *strictly*-deep part
(`rankedDeepUseFoldResidual_iff_rankedStrict`): the residual
`RankedStrictDeepFoldResidual` asks, at row data whose `→R` premise
`R' : z :: a :: Γ ⊢ w :: Δ'` uses `a = x → y` **not** at its root
(`DeepUse a R'`), for the escape fold `ImpRFold S k Γ Δ z w`.  The library's only
exhibited inhabited row instance (`GbMDLEscapeFold` §6) is a root-use instance,
so the strictly-deep surface had no exhibited inhabitant.  This module settles
that: it *inhabits* the surface with a kernel-checked instance, censuses exactly
where a strictly-deep use can sit, and pins the residual's refutation to a single
already-refuted fold target.

## What is proved

### §1. The root census: a strictly-deep use descends

`DeepUse a t` splits as `Uses a t ∧ ¬ UsesRoot a t` (`GbMDLDeepUse.deepUse_iff`).
Read on the last rule of `t`, the two halves give the complete census:

* `deepUse_sImpL_iff`, `deepUse_sImpR_iff` — at a `→L`/`→R` root the use is
  strictly deep exactly when the root's principal is **not** `a` *and* `a` is
  used in a premise.
* `deepUse_sCut_iff` — a `Cut` root never uses its own formula (`UsesRoot` is
  `False` there), so *every* premise use at a cut root is strictly deep.
* `deepUse_sFour_iff`, `deepUse_sT_iff`, `deepUse_sMon_iff`, `deepUse_sD1_iff`,
  `deepUse_sD2_iff` — at a boxed root the principal equation `a = box b`
  (respectively `ob`) is *false* for an implication `a`, so the use is strictly
  deep exactly when it is used in a premise.
* `not_deepUse_ax`, `not_deepUse_botL` — and `imp_ne_box`/`imp_ne_ob`/... the
  leaf rules cannot host one: their `Uses` clause *is* their `UsesRoot` clause.
* `deepUse_root_shape` — **the descent**: the last rule of a strictly-deep use is
  never a leaf; it is one of the seven rule forms, and §1's iffs then read the
  use off an immediate premise.  So the strictly-deep surface is *not* localised
  to a proper class of rule shapes; it is carried by every rule form, which is
  why the residual cannot be closed by a root-level decomposition.

**Why `GbMDLDeepUse`'s case matrix does not force root use.**  Its `RectLeft`/
`RectRight` classification deletes a cut at a premise that is passive in the cut
formula; at the `→R`-root shape the right-premise row is
`deep_right_sImpR_of_passive`, so it applies only under passivity — the `¬ Uses`
case already discharged by `GbMDLEscapeFold.impRFold_of_notUses`.  Nothing there
forbids a *live* strictly-deep use: `deepUse_sCut_iff` exhibits one at every cut
root with a used premise, and the boxed iffs exhibit one at every boxed root, with
no passivity hypothesis.  So the matrix does not close `DeepUseFoldResidual`, and
the strictly-deep surface is the exact boundary.

### §2. The surface is inhabited

The instance nests `GbMDLEscapeFold`'s §6 witness one level deeper, so that the
`→L` node at the cut formula sits *below* the `→R` root premise instead of at it:

* `sdΓ`, `sdA`, `sdC`, `sdE`, `sdΔ'`, `sdΔ` — `Γ = [atom 2]`, `a = atom 1 → atom 2`,
  the reflexivity principal `sdC = atom 1 → atom 1`, the escape principal
  `sdE = atom 0 → sdC`, `Δ' = [sdC]`, `Δ = [sdE, sdC]`.
* `sdQ`, `sdL` — the row's left premise `→R` at `a` over an initial sequent.
* `sdP1`, `sdP2`, `sdRp`, `sdR'` — the escape premise is `→R` at the escape
  principal `sdC` over `sdRp = →L` **at `a`**; so `a` is used at the *root of the
  premise* `sdRp` and nowhere else, hence strictly deeply in `sdR'`.
* `sdR`, `sdRow` — the row's right premise and the row cut.
* `satClS_sdRow` — the row is `SatClS [sdA]`.
* `uses_sdRp`, `uses_sdR'`, `usesBelow_sdR'`, `not_usesRoot_sdR'`, `deepUse_sdR'` —
  **`DeepUse sdA sdR'`**, with the strictly-below witness exhibited.
* `inst_impRFold`, `inst_rowReduct` — the fold and the row reduct both exist at
  the instance (rank `0`), so the instance is *fold-positive*: it is not a
  counterexample and does not decide the residual.
* `StrictDeepInhabited` — the row data of `RankedStrictDeepFoldResidual` (the
  four contexts, the escape principal, both derivations, `SatClS`, both rank
  bounds, the rank equation, and a strictly-deep use) bundled as one predicate;
  it is the strictly-deep counterpart of `GbMDLDeepUseTransfer.ResidualInhabited`.
* `sd_strictDeepInhabited`, `strictDeepInhabited_exists` — the residual's **entire
  hypothesis list** is satisfiable at this instance (`S = [sdA]`, `k = 0`,
  `rank sdA = 0 + 1`), so `RankedStrictDeepFoldResidual` is not vacuous.
* `residualInhabited_of_strictDeepInhabited` — and the instance is an inhabited
  row in the library's own `ResidualInhabited` sense.

### §3. The refuting edge

`GbMDLDeepUseTransfer` exhibits a fold target that is refuted at rank zero
(`not_foldTransfer_refutedSegment`): `S = [escPrin, atom 0]`, `Γ = [atom 0]`,
`Δ = [escPrin]`, `z = esc = atom 0 → atom 1`, `w = atom 1`.

* `not_impRFold_refuted` — the fold fails there at rank zero
  (`FoldTargetTransfer` is `ImpRFold`, `foldTargetTransfer_zero_iff_foldTransfer`).
* `not_usesRoot_of_row_at_refuted` — consequently **no** row data at that target
  can use `a` at the root of `R'` (the root-use theorem
  `GbMDLDeepBranch.impRFold_of_usesRoot` would produce the refuted fold).
* `not_rankedStrictDeep_of_row_at_refuted` — **the refuting edge**: strictly-deep
  row data at that one target refute `RankedStrictDeepFoldResidual` outright.  So
  the residual's truth value is exactly the (non-)inhabitation of a single
  explicit fold target by strictly-deep row data.
* `rankedStrictDeep_forbids_refuted` — the same edge in the form of the exact
  dichotomy: the residual *forbids* `StrictDeepInhabited Sref 0 Γref Δref esc q`.
* `not_rankedStrictDeep_of_strictDeepInhabited` — and dually, inhabitation there
  refutes the residual.  The edge is one-way: non-inhabitation there does not
  prove the residual, which quantifies over every target.
* `not_row_at_refuted_of_satClSStep_of_inputSatCl` — the mirror image: the
  program's two named open inputs (`∀ k, SatClSStep k` and `InputSatClUniform`)
  *refute the inhabitation* of that target.  So any proof of the two inputs also
  settles the residual's refuting edge.

## What remains, exactly

1. **The residual is not decided.**  §2 inhabits the strictly-deep surface with a
   fold-positive instance (so the residual is non-vacuous), and §3 shows that a
   single inhabited instance at the refuted target would refute it.  Neither the
   inhabitation of that target nor its non-inhabitation is established here: the
   strict case is exactly that dichotomy, and no other strictly-deep shape is
   known to be refutable.  In particular the strict surface is *not* reduced to
   the refuted target: §3's edge is one-way (inhabitation there refutes the
   residual, non-inhabitation there does not prove it).  The attempted direct
   refutation of the target fails for a structural reason worth recording: at the
   refuted target `a ∉ Δref` forces the witness tail of any fold to be empty, and
   `NoCopy` at `sub a` forces *every* explicit tail of a row derivation to avoid
   `esc`, `p`, `q` and the escape principal, so a `→L` at `a` inside `R'` would
   need its first premise `Γ₁ ⊢ x :: Δc` with `Γ₁ ⊆ [esc]`; with `rank a = 1`
   (`x` an atom or `⊥`) that premise derives a formula with no occurring atom,
   which is un-sound in the one-world all-atoms-false m-frame.  Turning that
   argument into a kernel proof needs a semantic invariant over the derivation
   (no `box`/`ob` principal occurs, consequents stay inside the false fragment),
   which is not attempted here.
2. **`RootImpRRow`'s deep-use side** is therefore still conditional.  By
   `GbMDLDeepBranch.rootImpRRow_of_cutFold_rankedStrict` it follows from
   `RankedStrictDeepFoldResidual` and `CutFoldObligation`; §3 shows that the
   `Hdeep` hypothesis cannot be established by a proof that also proves the two
   named inputs *and* inhabits the refuted target (those three would be
   inconsistent), and §2 shows it is not vacuous.
3. **The census does not decide the residual.**  §1 shows a strictly-deep use
   descends through every rule form, so no root-level decomposition can replace
   the residual by a `Cut`-root obligation; the descent terminates only at a
   leaf, where no strictly-deep use exists.

**Frontier sentence.**  The strictly-deep surface is inhabited
(`uses_sdR'`, `deepUse_sdR'`, `sd_strictDeepInhabited` — the whole residual
hypothesis list at `S = [sdA]`, `k = 0` — with the fold-positive witnesses
`inst_impRFold`, `inst_rowReduct`), and it is censused exactly: a strictly-deep use
is always carried by a non-leaf root and read off an immediate premise
(`deepUse_root_shape` plus the seven root iffs `deepUse_sImpL_iff`,
`deepUse_sImpR_iff`, `deepUse_sCut_iff`, `deepUse_sFour_iff`, `deepUse_sT_iff`,
`deepUse_sMon_iff`, `deepUse_sD1_iff`, `deepUse_sD2_iff`), so no root-level
decomposition closes the residual; the residual's only located refuting edge is the
already refuted fold target of `GbMDLDeepUseTransfer`
(`not_impRFold_refuted`), where strict-deep row data would refute it
(`not_rankedStrictDeep_of_row_at_refuted`, `rankedStrictDeep_forbids_refuted`)
while the two named open inputs refute that inhabitation
(`not_row_at_refuted_of_satClSStep_of_inputSatCl`), leaving the residual exactly
the open dichotomy: strictly-deep row data at `Sref`/`Γref`/`Δref`/`esc → q`, or
none — with the target's fold obstruction (`Δ₁' = []` forced by `escPrin ∈ Sref`,
and a `→L` at `a` needing `Γ₁ ⊆ [esc]` while `rank a = 1`) suggesting
non-inhabitation, though that is not formalised here.

## Build order

1. §1's arithmetic of `imp_ne_*`, the two leaf no-gos, the seven root iffs, and
   `deepUse_root_shape`.
2. §2's instance: the abbreviations, the `SatCl`/`NoCopy` facts, `DeepUse`, the
   fold, the row reduct, and the packed hypothesis list.
3. §3's refuted target, the `UsesRoot` no-go, the refuting edge, and the
   two-inputs corollary.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLStrictDeep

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

/-! ## 1. The root census -/

/-- An implication is never a box. -/
theorem imp_ne_box (p q b : Formula) : Formula.imp p q ≠ Formula.box b :=
  fun h => by cases h

/-- An implication is never an obligation. -/
theorem imp_ne_ob (p q φ ψ : Formula) : Formula.imp p q ≠ Formula.ob φ ψ :=
  fun h => by cases h

/-- An implication is never an atom. -/
theorem imp_ne_atom (p q : Formula) (n : Nat) : Formula.imp p q ≠ Formula.atom n :=
  fun h => by cases h

/-- An implication is never `⊥`. -/
theorem imp_ne_bot (p q : Formula) : Formula.imp p q ≠ Formula.bot :=
  fun h => by cases h

/-- **`→L` root.**  A strictly-deep use at a `→L` root is exactly a use in a
premise, with the root's principal different from `a`. -/
theorem deepUse_sImpL_iff {Γ Δ Γ₁ : List Formula} {p q : Formula}
    {hm : Formula.imp p q ∈ Γ} {hsub : ∀ v ∈ Γ₁, v ∈ Γ}
    {s1 : SDer true Γ₁ (p :: Δ)} {s2 : SDer true (q :: Γ₁) Δ} {a : Formula} :
    DeepUse a (SDer.sImpL hm hsub s1 s2) ↔
      a ≠ Formula.imp p q ∧ (Uses a s1 ∨ Uses a s2) := by
  simp only [DeepUse, Uses, UsesRoot]
  constructor
  · rintro ⟨he | hu, hr⟩
    · exact absurd he hr
    · exact ⟨hr, hu⟩
  · rintro ⟨hne, hu⟩
    exact ⟨Or.inr hu, hne⟩

/-- **`→R` root.**  A strictly-deep use at a `→R` root is exactly a use in the
premise, with the root's principal different from `a`. -/
theorem deepUse_sImpR_iff {Γ Δ Δ₁ : List Formula} {p q : Formula}
    {hm : Formula.imp p q ∈ Δ} {hsub : ∀ v ∈ Δ₁, v ∈ Δ}
    {s : SDer true (p :: Γ) (q :: Δ₁)} {a : Formula} :
    DeepUse a (SDer.sImpR hm hsub s) ↔ a ≠ Formula.imp p q ∧ Uses a s := by
  simp only [DeepUse, Uses, UsesRoot]
  constructor
  · rintro ⟨he | hu, hr⟩
    · exact absurd he hr
    · exact ⟨hr, hu⟩
  · rintro ⟨hne, hu⟩
    exact ⟨Or.inr hu, hne⟩

/-- **`Cut` root.**  A cut root never uses its own formula at the root, so a
premise use at a cut root is always strictly deep. -/
theorem deepUse_sCut_iff {Γ Δ : List Formula} {c a : Formula}
    (hc : (true : Bool) = true) (u : SDer true Γ (c :: Δ))
    (v : SDer true (c :: Γ) Δ) :
    DeepUse a (SDer.sCut hc u v) ↔ (Uses a u ∨ Uses a v) := by
  simp only [DeepUse, Uses, UsesRoot]
  constructor
  · rintro ⟨hu, -⟩
    exact hu
  · intro hu
    exact ⟨hu, by simp⟩

/-- **Rule `4` root.**  Rule `4`'s principal is a box, so for an implication `a`
the root use is impossible and a strictly-deep use is exactly a premise use. -/
theorem deepUse_sFour_iff {Γ Δ Γ₁ : List Formula} {p q b : Formula}
    {hm : Formula.box b ∈ Δ} {hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ}
    {s : SDer true Γ₁ [b]} :
    DeepUse (Formula.imp p q) (SDer.sFour hm hsub s) ↔ Uses (Formula.imp p q) s := by
  simp only [DeepUse, Uses, UsesRoot]
  constructor
  · rintro ⟨he | hu, hr⟩
    · exact absurd he hr
    · exact hu
  · intro hu
    exact ⟨Or.inr hu, imp_ne_box p q b⟩

/-- **Rule `T` root.**  `T`'s principal is a box: the dual of `deepUse_sFour_iff`
at the antecedent side. -/
theorem deepUse_sT_iff {Γ Δ Γ₁ : List Formula} {p q b : Formula}
    {hm : Formula.box b ∈ Γ} {hsub : ∀ v ∈ Γ₁, v ∈ Γ}
    {s : SDer true (b :: Γ₁) Δ} :
    DeepUse (Formula.imp p q) (SDer.sT hm hsub s) ↔ Uses (Formula.imp p q) s := by
  simp only [DeepUse, Uses, UsesRoot]
  constructor
  · rintro ⟨he | hu, hr⟩
    · exact absurd he hr
    · exact hu
  · intro hu
    exact ⟨Or.inr hu, imp_ne_box p q b⟩

/-- **`Mon` root.**  `Mon`'s principals are obligations: for an implication `a` a
strictly-deep use is exactly a premise use. -/
theorem deepUse_sMon_iff {Γ Δ Γ₁ : List Formula} {p q φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ}
    {s1 : SDer true (φ :: Γ₁) [θ]} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    DeepUse (Formula.imp p q) (SDer.sMon h1 h2 hsub s1 s2 s3) ↔
      (Uses (Formula.imp p q) s1 ∨ Uses (Formula.imp p q) s2 ∨
        Uses (Formula.imp p q) s3) := by
  constructor
  · rintro ⟨hu, hr⟩
    simp only [Uses, UsesRoot] at hu hr
    rcases hu with he | he | h1' | h2' | h3'
    · exact absurd he (fun h => hr (Or.inl h))
    · exact absurd he (fun h => hr (Or.inr h))
    · exact Or.inl h1'
    · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr h3')
  · rintro (h1' | h2' | h3')
    · refine ⟨Or.inr (Or.inr (Or.inl h1')), ?_⟩
      rintro (he | he)
      · exact imp_ne_ob p q φ ψ he
      · exact imp_ne_ob p q θ χ he
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl h2'))), ?_⟩
      rintro (he | he)
      · exact imp_ne_ob p q φ ψ he
      · exact imp_ne_ob p q θ χ he
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr h3'))), ?_⟩
      rintro (he | he)
      · exact imp_ne_ob p q φ ψ he
      · exact imp_ne_ob p q θ χ he

/-- **`D₁` root.**  `D₁`'s principal is an obligation. -/
theorem deepUse_sD1_iff {Γ Δ Γ₁ : List Formula} {p q φ ψ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ}
    {s : SDer true (φ :: Γ₁) []} :
    DeepUse (Formula.imp p q) (SDer.sD1 (Δ := Δ) h1 hsub s) ↔
      Uses (Formula.imp p q) s := by
  simp only [DeepUse, Uses, UsesRoot]
  constructor
  · rintro ⟨he | hu, hr⟩
    · exact absurd he hr
    · exact hu
  · intro hu
    exact ⟨Or.inr hu, imp_ne_ob p q φ ψ⟩

/-- **`D₂` root.**  `D₂`'s principals are obligations. -/
theorem deepUse_sD2_iff {Γ Δ Γ₁ : List Formula} {p q φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ}
    {s1 : SDer true (φ :: θ :: Γ₁) []} {s2 : SDer true (ψ :: Γ₁) [χ]}
    {s3 : SDer true (χ :: Γ₁) [ψ]} :
    DeepUse (Formula.imp p q) (SDer.sD2 (Δ := Δ) h1 h2 hsub s1 s2 s3) ↔
      (Uses (Formula.imp p q) s1 ∨ Uses (Formula.imp p q) s2 ∨
        Uses (Formula.imp p q) s3) := by
  constructor
  · rintro ⟨hu, hr⟩
    simp only [Uses, UsesRoot] at hu hr
    rcases hu with he | he | h1' | h2' | h3'
    · exact absurd he (fun h => hr (Or.inl h))
    · exact absurd he (fun h => hr (Or.inr h))
    · exact Or.inl h1'
    · exact Or.inr (Or.inl h2')
    · exact Or.inr (Or.inr h3')
  · rintro (h1' | h2' | h3')
    · refine ⟨Or.inr (Or.inr (Or.inl h1')), ?_⟩
      rintro (he | he)
      · exact imp_ne_ob p q φ ψ he
      · exact imp_ne_ob p q θ χ he
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl h2'))), ?_⟩
      rintro (he | he)
      · exact imp_ne_ob p q φ ψ he
      · exact imp_ne_ob p q θ χ he
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr h3'))), ?_⟩
      rintro (he | he)
      · exact imp_ne_ob p q φ ψ he
      · exact imp_ne_ob p q θ χ he

/-- **The `ax` root carries no strictly-deep use**: `Uses` and `UsesRoot` are the
same clause there. -/
theorem not_deepUse_ax {Γ Δ : List Formula} {a : Formula} {p : Nat}
    (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ) :
    ¬ DeepUse a (SDer.ax hp hq : SDer true Γ Δ) := by
  rintro ⟨hu, hr⟩
  exact absurd hu hr

/-- **The `⊥L` root carries no strictly-deep use.** -/
theorem not_deepUse_botL {Γ Δ : List Formula} {a : Formula}
    (hb : Formula.bot ∈ Γ) : ¬ DeepUse a (SDer.botL hb : SDer true Γ Δ) := by
  rintro ⟨hu, hr⟩
  exact absurd hu hr

/-- **The descent.**  The last rule under a strictly-deep use is never a leaf: it
is one of the seven rule forms.  Combined with §1's iffs this says the use is
always read off an immediate premise, so the strictly-deep surface is carried by
every rule form. -/
theorem deepUse_root_shape {Γ Δ : List Formula} {a : Formula} {t : SDer true Γ Δ}
    (h : DeepUse a t) :
    (∃ (Γ₁ : List Formula) (p q : Formula) (hm : Formula.imp p q ∈ Γ)
      (hsub : ∀ v ∈ Γ₁, v ∈ Γ) (s1 : SDer true Γ₁ (p :: Δ))
      (s2 : SDer true (q :: Γ₁) Δ), t = SDer.sImpL hm hsub s1 s2) ∨
    (∃ (Δ₁ : List Formula) (p q : Formula) (hm : Formula.imp p q ∈ Δ)
      (hsub : ∀ v ∈ Δ₁, v ∈ Δ) (s : SDer true (p :: Γ) (q :: Δ₁)),
      t = SDer.sImpR hm hsub s) ∨
    (∃ (c : Formula) (hc : (true : Bool) = true) (u : SDer true Γ (c :: Δ))
      (v : SDer true (c :: Γ) Δ), t = SDer.sCut hc u v) ∨
    (∃ (Γ₁ : List Formula) (b : Formula) (hm : Formula.box b ∈ Δ)
      (hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ) (s : SDer true Γ₁ [b]),
      t = SDer.sFour hm hsub s) ∨
    (∃ (Γ₁ : List Formula) (b : Formula) (hm : Formula.box b ∈ Γ)
      (hsub : ∀ v ∈ Γ₁, v ∈ Γ) (s : SDer true (b :: Γ₁) Δ),
      t = SDer.sT hm hsub s) ∨
    (∃ (Γ₁ : List Formula) (φ ψ θ χ : Formula) (h1 : Formula.ob φ ψ ∈ Γ)
      (h2 : Formula.ob θ χ ∈ Δ) (hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ)
      (s1 : SDer true (φ :: Γ₁) [θ]) (s2 : SDer true (ψ :: Γ₁) [χ])
      (s3 : SDer true (χ :: Γ₁) [ψ]), t = SDer.sMon h1 h2 hsub s1 s2 s3) ∨
    (∃ (Γ₁ : List Formula) (φ ψ : Formula) (h1 : Formula.ob φ ψ ∈ Γ)
      (hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ) (s : SDer true (φ :: Γ₁) []),
      t = SDer.sD1 h1 hsub s) ∨
    (∃ (Γ₁ : List Formula) (φ ψ θ χ : Formula) (h1 : Formula.ob φ ψ ∈ Γ)
      (h2 : Formula.ob θ χ ∈ Γ) (hsub : ∀ v ∈ Γ₁, v ∈ boxes Γ)
      (s1 : SDer true (φ :: θ :: Γ₁) []) (s2 : SDer true (ψ :: Γ₁) [χ])
      (s3 : SDer true (χ :: Γ₁) [ψ]), t = SDer.sD2 h1 h2 hsub s1 s2 s3) := by
  rcases h with ⟨hu, hr⟩
  cases t with
  | ax hp hq => exact absurd hu hr
  | botL hb => exact absurd hu hr
  | sImpL hm hsub s1 s2 => exact Or.inl ⟨_, _, _, hm, hsub, s1, s2, rfl⟩
  | sImpR hm hsub s => exact Or.inr (Or.inl ⟨_, _, _, hm, hsub, s, rfl⟩)
  | sCut hc u v => exact Or.inr (Or.inr (Or.inl ⟨_, hc, u, v, rfl⟩))
  | sFour hm hsub s => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hm, hsub, s, rfl⟩)))
  | sT hm hsub s => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hm, hsub, s, rfl⟩))))
  | sMon h1 h2 hsub s1 s2 s3 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨_, _, _, _, _, h1, h2, hsub, s1, s2, s3, rfl⟩)))))
  | sD1 h1 hsub s =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, h1, hsub, s, rfl⟩))))))
  | sD2 h1 h2 hsub s1 s2 s3 =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨_, _, _, _, _, h1, h2, hsub, s1, s2, s3, rfl⟩))))))


/-! ## 2. The inhabited strictly-deep instance -/

/-- The instance's left context. -/
abbrev sdΓ : List Formula := [Formula.atom 2]

/-- The instance's cut formula `atom 1 → atom 2`. -/
abbrev sdA : Formula := Formula.imp (Formula.atom 1) (Formula.atom 2)

/-- The reflexivity principal `atom 1 → atom 1`, used as the escape principal's
consequent. -/
abbrev sdC : Formula := Formula.imp (Formula.atom 1) (Formula.atom 1)

/-- The instance's escape principal `atom 0 → sdC`; the row's `→R` node fires at it. -/
abbrev sdE : Formula := Formula.imp (Formula.atom 0) sdC

/-- The `→R` premise's tail. -/
abbrev sdΔ' : List Formula := [sdC]

/-- The instance's right context. -/
abbrev sdΔ : List Formula := [sdE, sdC]

/-- The left `→R` premise at the empty tail: `atom 1 :: Γ ⊢ atom 2`, initial. -/
abbrev sdQ : SDer true (Formula.atom 1 :: sdΓ) (Formula.atom 2 :: ([] : List Formula)) :=
  SDer.ax (p := 2) (Γ := Formula.atom 1 :: sdΓ) (Δ := [Formula.atom 2])
    (by simp [sdΓ]) (by simp)

/-- The row's left premise: `→R` at the cut formula. -/
abbrev sdL : SDer true sdΓ (sdA :: sdΔ) :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 2)
    (Γ := sdΓ) (Δ := sdA :: sdΔ) (Δ₁ := ([] : List Formula))
    (by simp [sdA]) (by simp) sdQ

/-- The first `→L` premise: `[] ⊢ atom 1, atom 1, sdC`, by `→R` at the reflexivity
principal. -/
abbrev sdP1 : SDer true ([] : List Formula) (Formula.atom 1 :: Formula.atom 1 :: sdΔ') :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
    (Γ := ([] : List Formula)) (Δ := Formula.atom 1 :: Formula.atom 1 :: sdΔ')
    (Δ₁ := ([] : List Formula)) (by simp [sdΔ']) (by simp)
    (SDer.ax (p := 1) (Γ := [Formula.atom 1]) (Δ := [Formula.atom 1]) (by simp) (by simp))

/-- The second `→L` premise: `atom 2 ⊢ atom 1, sdC`, by `→R` at the reflexivity
principal over an initial sequent. -/
abbrev sdP2 : SDer true (Formula.atom 2 :: ([] : List Formula)) (Formula.atom 1 :: sdΔ') :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
    (Γ := Formula.atom 2 :: ([] : List Formula)) (Δ := Formula.atom 1 :: sdΔ')
    (Δ₁ := ([] : List Formula)) (by simp [sdΔ']) (by simp)
    (SDer.ax (p := 1) (Γ := Formula.atom 1 :: Formula.atom 2 :: ([] : List Formula))
      (Δ := [Formula.atom 1]) (by simp) (by simp))

/-- The premise of the escape `→R` node: `→L` **at the cut formula**, over the two
preceding derivations.  The cut formula is used at this node's root, hence strictly
below the root of the escape premise `sdR'`. -/
abbrev sdRp : SDer true (Formula.atom 1 :: Formula.atom 0 :: sdA :: sdΓ)
    (Formula.atom 1 :: sdΔ') :=
  SDer.sImpL (x := Formula.atom 1) (y := Formula.atom 2)
    (Γ := Formula.atom 1 :: Formula.atom 0 :: sdA :: sdΓ)
    (Δ := Formula.atom 1 :: sdΔ') (Γ₁ := ([] : List Formula))
    (by simp [sdA]) (by simp) sdP1 sdP2

/-- The escape premise: `→R` at the reflexivity principal `sdC` over `sdRp`.  Its
root's principal is not the cut formula, so `sdA` is used strictly deeply. -/
abbrev sdR' : SDer true (Formula.atom 0 :: sdA :: sdΓ) (sdC :: sdΔ') :=
  SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
    (Γ := Formula.atom 0 :: sdA :: sdΓ) (Δ := sdC :: sdΔ') (Δ₁ := sdΔ')
    (by simp [sdΔ']) (by simp [sdΔ']) sdRp

/-- The row's right premise: `→R` at the escape principal `sdE`. -/
abbrev sdR : SDer true (sdA :: sdΓ) sdΔ :=
  SDer.sImpR (x := Formula.atom 0) (y := sdC)
    (Γ := sdA :: sdΓ) (Δ := sdΔ) (Δ₁ := sdΔ')
    (by simp [sdE, sdΔ]) (by simp [sdΔ', sdΔ]) sdR'

/-- The row cut of the instance. -/
abbrev sdRow : SDer true sdΓ sdΔ := SDer.sCut rfl sdL sdR

theorem satCl_sdQ : SatCl sdQ := by simp [sdQ, SatCl]

theorem satCl_sdP1 : SatCl sdP1 := by simp [sdP1, SatCl]

theorem satCl_sdP2 : SatCl sdP2 := by simp [sdP2, SatCl]

theorem satCl_sdRp : SatCl sdRp :=
  (satCl_sImpL (s1 := sdP1) (s2 := sdP2)).mpr ⟨satCl_sdP1, satCl_sdP2⟩

theorem satCl_sdR' : SatCl sdR' := (satCl_sImpR (s := sdRp)).mpr satCl_sdRp

theorem satCl_sdR : SatCl sdR := (satCl_sImpR (s := sdR')).mpr satCl_sdR'

theorem satCl_sdL : SatCl sdL := (satCl_sImpR (s := sdQ)).mpr satCl_sdQ

theorem noCopy_sdQ {b : Formula} : NoCopy b sdQ := by simp [sdQ, NoCopy]

theorem noCopy_sdP1 {b : Formula} : NoCopy b sdP1 := by simp [sdP1, NoCopy]

theorem noCopy_sdP2 {b : Formula} : NoCopy b sdP2 := by simp [sdP2, NoCopy]

theorem noCopy_sdRp {b : Formula} : NoCopy b sdRp :=
  (noCopy_sImpL_iff (s1 := sdP1) (s2 := sdP2)).mpr
    ⟨by simp, noCopy_sdP1, noCopy_sdP2⟩

theorem noCopy_sdR' {b : Formula} (hb : b ∉ sdΔ') : NoCopy b sdR' :=
  (noCopy_sImpR_iff (s := sdRp)).mpr ⟨hb, noCopy_sdRp⟩

theorem noCopy_sdR {b : Formula} (hb : b ∉ sdΔ') : NoCopy b sdR :=
  (noCopy_sImpR_iff (s := sdR')).mpr ⟨hb, noCopy_sdR' hb⟩

theorem noCopy_sdL {b : Formula} : NoCopy b sdL :=
  (noCopy_sImpR_iff (s := sdQ)).mpr ⟨by simp, noCopy_sdQ⟩

/-- The subformula list of the cut formula, explicitly. -/
theorem sub_sdA_eq : sub sdA = [sdA, Formula.atom 1, Formula.atom 2] := rfl

/-- The reflexivity principal is not a subformula of the cut formula. -/
theorem not_sdC_mem_sub_sdA {b : Formula} (hb : b ∈ sub sdA) : b ≠ sdC := by
  rw [sub_sdA_eq] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;> decide

/-- So no component of the cut's `SatCl` obligation is blocked by the `→R` tail. -/
theorem not_mem_sdΔ' {b : Formula} (hb : b ∈ sub sdA) : b ∉ sdΔ' := by
  intro h
  rw [sdΔ'] at h
  simp only [List.mem_singleton] at h
  exact not_sdC_mem_sub_sdA hb h

theorem satCl_sdRow : SatCl sdRow := by
  refine (satCl_cut rfl sdL sdR).mpr ⟨?_, satCl_sdL, satCl_sdR⟩
  intro b hb
  exact ⟨noCopy_sdL, noCopy_sdR (not_mem_sdΔ' hb)⟩

/-- **The row is saturated with the nonempty component `[sdA]`.** -/
theorem satClS_sdRow : SatClS [sdA] sdRow := by
  refine ⟨satCl_sdRow, ?_⟩
  intro b hb
  rw [List.mem_singleton] at hb
  subst hb
  exact (noCopy_sCut_iff rfl sdL sdR).mpr ⟨noCopy_sdL, noCopy_sdR (by decide)⟩

/-- The cut formula is used at the root of the escape premise's premise. -/
theorem uses_sdRp : Uses sdA sdRp := Or.inl rfl

/-- Hence it is used in the escape premise (not at its root). -/
theorem uses_sdR' : Uses sdA sdR' := Or.inr uses_sdRp

/-- The use is strictly below the escape premise's root. -/
theorem usesBelow_sdR' : UsesBelow sdA sdR' := uses_sdRp

/-- The escape premise's root fires at the reflexivity principal, not at the cut
formula, so the use is not a root use. -/
theorem not_usesRoot_sdR' : ¬ UsesRoot sdA sdR' := by
  have h : UsesRoot sdA sdR' = (sdA = sdC) := rfl
  rw [h]
  decide

/-- **The cut formula is used strictly deeply in the escape premise.** -/
theorem deepUse_sdR' : DeepUse sdA sdR' := ⟨uses_sdR', not_usesRoot_sdR'⟩

theorem sd_scrk_L : scrk sdL ≤ 0 := by
  have h : scrk sdQ = 0 := scrk_ax
  show scrk sdQ ≤ 0
  rw [h]
  omega

theorem sd_scrk_R : scrk sdR ≤ 0 := by
  have h1 : scrk sdP1 = 0 := scrk_ax
  have h2 : scrk sdP2 = 0 := scrk_ax
  show max (scrk sdP1) (scrk sdP2) ≤ 0
  rw [h1, h2]
  omega

theorem sd_rank : rank sdA = 0 + 1 := by
  simp [sdA]

theorem sdA_not_mem_sdΓ : sdA ∉ sdΓ := by decide

theorem sdA_not_mem_sdΔ : sdA ∉ sdΔ := by decide

/-- **The fold exists at the instance**: `→R` at the reflexivity principal over an
initial sequent, at the empty tail.  So the instance is fold-positive. -/
theorem inst_impRFold : ImpRFold [sdA] 0 sdΓ sdΔ (Formula.atom 0) sdC := by
  let U : SDer true (Formula.atom 0 :: sdΓ) (sdC :: ([] : List Formula)) :=
    SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
      (Γ := Formula.atom 0 :: sdΓ) (Δ := sdC :: ([] : List Formula))
      (Δ₁ := ([] : List Formula)) (by simp) (by simp)
      (SDer.ax (p := 1) (Γ := Formula.atom 1 :: Formula.atom 0 :: sdΓ)
        (Δ := [Formula.atom 1]) (by simp [sdΓ]) (by simp))
  refine ⟨[], U, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp [U]
  · simp [U, SatCl]
  · intro b hb
    rw [List.mem_singleton] at hb
    subst hb
    simp [U, NoCopy]

/-- **The row reduct exists at the instance**: `→R` at the escape principal over the
same initial premise. -/
theorem inst_rowReduct : RowReduct [sdA] 0 sdΓ sdΔ := by
  let U : SDer true (Formula.atom 0 :: sdΓ) (sdC :: ([] : List Formula)) :=
    SDer.sImpR (x := Formula.atom 1) (y := Formula.atom 1)
      (Γ := Formula.atom 0 :: sdΓ) (Δ := sdC :: ([] : List Formula))
      (Δ₁ := ([] : List Formula)) (by simp) (by simp)
      (SDer.ax (p := 1) (Γ := Formula.atom 1 :: Formula.atom 0 :: sdΓ)
        (Δ := [Formula.atom 1]) (by simp [sdΓ]) (by simp))
  let t : SDer true sdΓ sdΔ :=
    SDer.sImpR (x := Formula.atom 0) (y := sdC)
      (Γ := sdΓ) (Δ := sdΔ) (Δ₁ := ([] : List Formula))
      (by simp [sdE, sdΔ]) (by simp) U
  refine ⟨t, ?_, ?_⟩
  · simp [t, U]
  · refine ⟨?_, ?_⟩
    · exact (satCl_sImpR (s := U)).mpr (by simp [U, SatCl])
    · intro b hb
      rw [List.mem_singleton] at hb
      subst hb
      exact (noCopy_sImpR_iff (s := U)).mpr ⟨by simp, by simp [U, NoCopy]⟩

/-! ### The residual's hypothesis list, satisfied

`StrictDeepInhabited` is the row data of `RankedStrictDeepFoldResidual` (`S`, `k`,
the four contexts, the escape principal `z → w`, and the two derivations) with a
strictly-deep use of the cut formula in the escape premise. -/

/-- The strictly-deep counterpart of `GbMDLDeepUseTransfer.ResidualInhabited`: the
full hypothesis list of `RankedStrictDeepFoldResidual` at a strictly-deep use. -/
def StrictDeepInhabited (S : List Formula) (k : Nat) (Γ Δ : List Formula)
    (z w : Formula) : Prop :=
  ∃ (Δ₁ Δ' : List Formula) (a x y : Formula) (ha : a = Formula.imp x y)
    (hm : Formula.imp x y ∈ a :: Δ) (hsub : ∀ v ∈ Δ₁, v ∈ a :: Δ)
    (Q : SDer true (x :: Γ) (y :: Δ₁))
    (hm' : Formula.imp z w ∈ Δ) (hsub' : ∀ v ∈ Δ', v ∈ Δ)
    (R' : SDer true (z :: a :: Γ) (w :: Δ')),
    SatClS S (SDer.sCut rfl (SDer.sImpR (Δ := a :: Δ) hm hsub Q)
      (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R')) ∧
    scrk (SDer.sImpR (Δ := a :: Δ) hm hsub Q) ≤ k ∧
    scrk (SDer.sImpR (Γ := a :: Γ) (Δ := Δ) (Δ₁ := Δ') hm' hsub' R') ≤ k ∧
    rank a = k + 1 ∧ DeepUse a R' ∧ a ∉ Γ ∧ a ∉ Δ

/-- **The strictly-deep surface is inhabited**: `StrictDeepInhabited` holds at the
instance, with the nonempty component `[sdA]` and rank `0`. -/
theorem sd_strictDeepInhabited : StrictDeepInhabited [sdA] 0 sdΓ sdΔ (Formula.atom 0) sdC :=
  ⟨[], sdΔ', sdA, Formula.atom 1, Formula.atom 2, rfl, by simp [sdA], by simp, sdQ,
    by simp [sdE, sdΔ],
    (by
      intro v hv
      rw [sdΔ'] at hv
      simp only [List.mem_singleton] at hv
      subst hv
      simp [sdΔ]),
    sdR', satClS_sdRow, sd_scrk_L, sd_scrk_R, sd_rank, deepUse_sdR',
    sdA_not_mem_sdΓ, sdA_not_mem_sdΔ⟩

/-- **Non-vacuity**: there are `S, k, Γ, Δ, z, w` with strictly-deep row data, so
`RankedStrictDeepFoldResidual` has a nonempty domain. -/
theorem strictDeepInhabited_exists :
    ∃ (S : List Formula) (k : Nat) (Γ Δ : List Formula) (z w : Formula),
      StrictDeepInhabited S k Γ Δ z w :=
  ⟨_, _, _, _, _, _, sd_strictDeepInhabited⟩

/-- **The inhabited instance is an inhabited row in the library's sense**: dropping
the strictly-deep refinement and the rank data gives `ResidualInhabited`. -/
theorem residualInhabited_of_strictDeepInhabited {S : List Formula} {k : Nat}
    {Γ Δ : List Formula} {z w : Formula} (H : StrictDeepInhabited S k Γ Δ z w) :
    ResidualInhabited S k Γ Δ z w := by
  obtain ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, -, hR, -, hdeep,
    hΓ, hΔ⟩ := H
  exact ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, hR, hdeep.1, hΓ, hΔ⟩

/-! ## 3. The refuting edge -/

/-- The escape principal of the refuted target is a member of its right context. -/
theorem rf_hm' : Formula.imp esc q ∈ Δref := by simp [Δref, escPrin]

/-- **The fold fails at the refuted target**, at rank zero: this is
`GbMDLDeepUseTransfer.not_foldTransfer_refutedSegment` read through
`foldTargetTransfer_zero_iff_foldTransfer` and `foldTargetTransfer_iff_impRFold`. -/
theorem not_impRFold_refuted : ¬ ImpRFold Sref 0 Γref Δref esc q := fun H =>
  not_foldTransfer_refutedSegment
    ((foldTargetTransfer_zero_iff_foldTransfer).mp ((foldTargetTransfer_iff_impRFold).mpr H))

/-- **The refuted target admits no root-use row data**: at its rank the root-use
theorem `GbMDLDeepBranch.impRFold_of_usesRoot` would produce the refuted fold. -/
theorem not_usesRoot_of_row_at_refuted {Δ₁ Δ' : List Formula} {a x y : Formula}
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
    ¬ UsesRoot a R' := by
  intro hroot
  exact not_impRFold_refuted
    (impRFold_of_usesRoot ha hm hsub Q hm' hsub' R' hL hS hR hrank hroot hΔ)

/-- **The refuting edge.**  Strictly-deep row data at the single refuted fold target
refute `RankedStrictDeepFoldResidual` outright — the residual's truth value is the
inhabitation question for that target. -/
theorem not_rankedStrictDeep_of_row_at_refuted {Δ₁ Δ' : List Formula} {a x y : Formula}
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
    (hdeep : DeepUse a R') (hΓ : a ∉ Γref) (hΔ : a ∉ Δref) :
    ¬ RankedStrictDeepFoldResidual := by
  intro H
  exact not_impRFold_refuted
    (H Sref 0 ha hm hsub Q hm' hsub' R' hL hS hR hrank hdeep hΓ hΔ)

/-- **The mirror image**: the program's two named open inputs (`SatClSStep` at every
rank and `InputSatClUniform`) refute the inhabitation of the refuted target by row
data that uses the cut formula at all.  So a proof of the two inputs settles the
residual's refuting edge. -/
theorem not_row_at_refuted_of_satClSStep_of_inputSatCl
    (HS : ∀ k, SatClSStep k) (HI : InputSatClUniform)
    {Δ₁ Δ' : List Formula} {a x y : Formula}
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
    (hU : Uses a R') (hΓ : a ∉ Γref) (hΔ : a ∉ Δref) : False :=
  not_rankedStrictDeep_of_row_at_refuted rf_hm' ha hm hsub Q hsub' R' hS hL hR hrank
    ⟨hU, not_usesRoot_of_row_at_refuted rf_hm' ha hm hsub Q hsub' R' hS hL hR hrank hU hΓ hΔ⟩
    hΓ hΔ
    (strictDeep_of_deepUseFoldResidual
      (deepUseFoldResidual_of_satClSStep_of_inputSatCl HS HI))

/-- **The residual forbids the refuted target's inhabitation.**  This is
`not_rankedStrictDeep_of_row_at_refuted` in the form of the exact dichotomy: the
strictly-deep residual implies that no strictly-deep row data sit at the refuted
fold target `Sref`/`Γref`/`Δref` at the escape principal `esc → q`. -/
theorem rankedStrictDeep_forbids_refuted (H : RankedStrictDeepFoldResidual) :
    ¬ StrictDeepInhabited Sref 0 Γref Δref esc q := by
  rintro ⟨Δ₁, Δ', a, x, y, ha, hm, hsub, Q, hm', hsub', R', hS, hL, hR, hrank, hdeep,
    hΓ, hΔ⟩
  exact not_rankedStrictDeep_of_row_at_refuted hm' ha hm hsub Q hsub' R' hS hL hR hrank
    hdeep hΓ hΔ H

/-- **Inhabitation of the refuted target refutes the residual** — the converse
reading of `rankedStrictDeep_forbids_refuted`.  The edge is one-way: the residual
quantifies over every fold target, so neither this corollary nor its converse
decides it. -/
theorem not_rankedStrictDeep_of_strictDeepInhabited
    (H : StrictDeepInhabited Sref 0 Γref Δref esc q) : ¬ RankedStrictDeepFoldResidual :=
  fun Hr => rankedStrictDeep_forbids_refuted Hr H

end Scripture.Vedic.GbMDLStrictDeep
