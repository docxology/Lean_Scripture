import Scripture.Vedic.GbMDLOpenCut

/-!
# Layer 3 — GbMDL: the residual cut — lower-bound certificates and a fragment where the dichotomy closes

`Scripture.Vedic.GbMDLOpenCut` isolates the residual shape `CutResidual` at a cut
node: the conclusion is not closed (`¬ Nonempty (Discharge true Γ Δ)`) and **no**
same-conclusion relocation step reaches a settled derivation
(`∀ R : RelocStep (SDer.sCut hc u v), ¬ Settled R.der`).  Its dichotomy
`settled_iff_not_residual` says the class `Settled` is exactly the complement of
the residual at cut nodes.  This module decides the inhabitation question as far
as the calculus allows and pins down exactly what an inhabitant would have to
be.

The key observation is that `Settled` contains the whole cut-free fragment
(`Settled.sCut_rebuilt` only needs *some* relocation step, and a cut-free
derivation can always be packaged as one when it carries no explicit tails);
hence a residual cut node forces its conclusion to have **no light cut-free
empty-tailed proof**, and conversely such a proof rules residuality out.  This
turns `CutResidual` into a proof-complexity lower bound, and yields the
kernel-checked outcomes below.

## What is proved

### §1. Measure floors

* `weight_ge_one` — every derivation has weight at least one;
* `weight_sCut_ge_eight` — every cut node has weight at least `8`
  (`u` and `v` each contribute at least `1`, plus the fixed `6`);
* `cutCount_eq_zero_of_weight_one` — a weight-one derivation is cut-free.

### §2. The lower-bound certificate

* `not_cutResidual_of_cutfree` — **a light cut-free empty-tailed proof of the
  conclusion refutes residuality**: it is a `RelocStep` (its `satCl` is
  `satCl_of_cutfree`, its `noCopyAll` is `emptyTails_noCopyAll`) whose target is
  settled by `settled_of_cutfree`.  This is the exact content of `no_rebuild`.
* `cutResidual_lower_bound` — an inhabited residual implies that **every**
  cut-free empty-tailed derivation of its conclusion is at least as heavy as the
  cut node.  This is the sense in which a residual is a lower bound on cut-free
  proofs, a strengthening of cut elimination.
* `cutResidual_ssize_bound` — the same statement in rule counts:
  `5 * cutCount + ssize` of the cut node is bounded by the size of every
  cut-free empty-tailed proof of the conclusion.

### §3. A fragment where the dichotomy closes: small conclusions

`DerBounded n Γ Δ` — the conclusion has a cut-free derivation with **empty
explicit tails** and `weight ≤ n`.  The fragment is closed under every rule
(`derBounded_ax`, `derBounded_botL`, `derBounded_sImpL`, `derBounded_sImpR`,
`derBounded_sFour`, `derBounded_sT`, `derBounded_sD1`), is monotone in `n`
(`derBounded_mono`) and is closed under weakening (`derBounded_weaken`).  It has
non-closed members: `derBounded_atomSelfImp` (`x → x` on the right) contains the
open cut's conclusion, `derBounded_boxAtom` reaches `T`-shaped sequents, and
`derBounded_boxAtomImp` (`□p ⊢ p → p`) gives a second, non-open-cut non-closed
member.

* `cutResidual_not_derBounded` — **no residual at a `DerBounded 7` conclusion**:
  the cut floor `8` exceeds the available cut-free weight `7`;
* `settled_of_derBounded` — equivalently, **every cut node at such a conclusion
  is settled** (`Settled.sCut_rebuilt` with the displayed cut-free proof);
* `derBounded_seven_nonclosed` — the fragment strictly exceeds the closed class:
  the open cut's conclusion `[] ⊢ [p → p]` lies in it and is not closed.

### §4. The exact boundary at weight eight

* `closed_of_leaf_leaf` — a cut node both of whose premises are leaves is closed;
* `settled_of_weight_le_eight` — hence every cut node of weight at most `8` is
  settled;
* `cutResidual_weight_ge_nine` — **the residual threshold**: an inhabited
  residual must have weight at least `9`.

## What remains, exactly

1. **No residual inhabitant is constructed, and the module proves why it cannot
   be cheap.**  By `cutResidual_lower_bound`, an inhabitant at `Γ ⊢ Δ` requires
   *every* cut-free empty-tailed derivation of `Γ ⊢ Δ` to be at least as heavy as
   the cut node, i.e. a genuine lower bound on cut-free proof size.  No such
   lower bound is mechanized: the calculus has no size-preserving cut
   elimination, and the sibling modules (`GbMDLCbB`, `GbMDLDeepUse`,
   `GbMDLNestedCut`) leave the essential deep-use/principal rows open.
2. **The weight-nine stripe is not closed.**  `settled_of_weight_le_eight`
   covers the two-leaf cut; the next stripe has one unary-over-leaf premise
   (`weight = 2`) and one leaf (`weight = 1`), or dually.  Closing it requires a
   case split over the four unary rules and their leaf subcases, constructing a
   same-conclusion cut-free proof of weight at most `3` (or transporting the
   cut node's `NoCopy` obligations into the rebuilt tail); that case split is
   not mechanized here.  What is mechanized is the sharpened floor
   `cutResidual_weight_ge_nine`: no residual of weight `8`, and the open cut of
   weight `10` is already rebuilt (`settled_sderOpenCut`), so the first possible
   residual has weight at least `9`.
3. **The clean sufficient condition is one-sided.**  A *light cut-free
   empty-tailed* proof is sufficient to destroy residuality; a light *settled*
   proof is not necessarily packageable as a `RelocStep` because the
   `noCopyAll`/`satCl` transport must be proved from the cut node's own
   invariants.  `derBounded` builds the transport into the shape.
4. **`CutResidual` remains the exact dual boundary.**  Nothing here refutes its
   consistency: §2 characterizes its content, §3 excludes it on a named
   fragment, §4 raises its weight floor.  An inhabitant would exhibit a
   derivable sequent whose cut-free proofs are all strictly heavier than a cut
   proof — a lower bound that this calculus does not yet supply.

## Build order

1. §1's floors.
2. §2's reconstruction lemma and its lower-bound corollaries.
3. §3's `DerBounded`, its rule algebra, its non-closed member, and the
   dichotomy `cutResidual_not_derBounded` / `settled_of_derBounded`.
4. §4's leaf/leaf closedness and the weight-eight boundary.

No `sorry`/`admit`/`native_decide` occurs; every declaration uses only the
permitted axioms.

Layer: **L3**.
-/

set_option linter.unusedVariables false

namespace Scripture.Vedic.GbMDLCutResidual

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLPromote
open Scripture.Vedic.GbMDLOpenCut

/-! ## 1. Measure floors -/

theorem weight_ge_one {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ) :
    1 ≤ weight t := by
  have h := ssize_pos t
  simp only [weight]
  omega

/-- Every cut node has weight at least eight: both premises are inhabited, and a
cut adds the fixed `6` on top of the two premise weights. -/
theorem weight_sCut_ge_eight {Γ Δ : List Formula} {a : Formula}
    (hc : (true : Bool) = true) {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} :
    8 ≤ weight (SDer.sCut hc u v) := by
  rw [weight_sCut]
  have h1 := weight_ge_one u
  have h2 := weight_ge_one v
  omega

theorem cutCount_eq_zero_of_weight_one {c : Bool} {Γ Δ : List Formula} {t : SDer c Γ Δ}
    (h : weight t = 1) : cutCount t = 0 := by
  have hp := ssize_pos t
  simp only [weight] at h
  omega

/-! ## 2. The lower-bound certificate -/

/-- **A light cut-free empty-tailed proof of the conclusion refutes
residuality.**  It is a relocation step (`satCl_of_cutfree` for the transported
invariant, `emptyTails_noCopyAll` for the component), and its target is settled
by `settled_of_cutfree`.  This is exactly what `CutResidual.no_rebuild` forbids. -/
theorem not_cutResidual_of_cutfree {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (s : SDer true Γ Δ) (hcut : cutCount s = 0) (htails : EmptyTails s)
    (hw : weight s < weight (SDer.sCut hc u v)) :
    ¬ CutResidual hc u v := by
  intro hR
  exact hR.no_rebuild
    { der := s
      weight_lt := hw
      satCl := fun _ => satCl_of_cutfree s hcut
      noCopyAll := fun S _ => emptyTails_noCopyAll s htails }
    (settled_of_cutfree s hcut)

/-- **The residual is a lower bound on cut-free proofs.**  If a cut node is
residual, then every cut-free derivation of its conclusion with empty explicit
tails is at least as heavy as the cut node itself. -/
theorem cutResidual_lower_bound {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (s : SDer true Γ Δ) (hcut : cutCount s = 0)
    (htails : EmptyTails s) :
    weight (SDer.sCut hc u v) ≤ weight s :=
  Nat.le_of_not_lt fun hlt => not_cutResidual_of_cutfree s hcut htails hlt hR

/-- The same bound in rule counts: a residual cut node's `5 * cutCount + ssize`
is bounded by the size of every cut-free empty-tailed proof of its conclusion. -/
theorem cutResidual_ssize_bound {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (s : SDer true Γ Δ) (hcut : cutCount s = 0)
    (htails : EmptyTails s) :
    5 * cutCount (SDer.sCut hc u v) + ssize (SDer.sCut hc u v) ≤ ssize s := by
  have h := cutResidual_lower_bound hR s hcut htails
  simp only [weight, hcut, Nat.mul_zero, Nat.zero_add] at h
  exact h

/-! ## 3. The fragment of small conclusions -/

/-- `DerBounded n Γ Δ`: the conclusion has a cut-free derivation with empty
explicit tails and weight at most `n`.  The empty tails are what make such a
derivation packageable as a relocation step without further `NoCopy` transport. -/
def DerBounded (n : Nat) (Γ Δ : List Formula) : Prop :=
  ∃ s : SDer true Γ Δ, cutCount s = 0 ∧ EmptyTails s ∧ weight s ≤ n

theorem derBounded_mono {n m : Nat} {Γ Δ : List Formula} (hnm : n ≤ m)
    (h : DerBounded n Γ Δ) : DerBounded m Γ Δ := by
  obtain ⟨s, hcut, htails, hw⟩ := h
  exact ⟨s, hcut, htails, Nat.le_trans hw hnm⟩

/-- Explicit tails are transparent to weakening. -/
theorem emptyTails_mono {c : Bool} : ∀ {Γ Δ : List Formula} (t : SDer c Γ Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ'),
    EmptyTails t → EmptyTails (SDer.mono t hΓ hΔ) := by
  intro Γ Δ t
  induction t with
  | ax hp hq => intro Γ' Δ' hΓ hΔ _; trivial
  | botL hb => intro Γ' Δ' hΓ hΔ _; trivial
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ h
      obtain ⟨hΓ₁, h1, h2⟩ := h
      exact ⟨hΓ₁, ih1 (fun z hz => hz) (sub_cons hΔ) h1,
        ih2 (sub_cons (fun z hz => hz)) hΔ h2⟩
  | sImpR hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ h
      obtain ⟨hΔ₁, h1⟩ := h
      exact ⟨hΔ₁, ih (sub_cons hΓ) (fun z hz => hz) h1⟩
  | sFour hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ h
      obtain ⟨hΓ₁, h1⟩ := h
      exact ⟨hΓ₁, ih (fun z hz => hz) (fun z hz => hz) h1⟩
  | sT hm hsub s ih =>
      intro Γ' Δ' hΓ hΔ h
      obtain ⟨hΓ₁, h1⟩ := h
      exact ⟨hΓ₁, ih (sub_cons (fun z hz => hz)) hΔ h1⟩
  | sMon h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ h
      obtain ⟨hΓ₁, h1', h2', h3⟩ := h
      exact ⟨hΓ₁, ih1 (fun z hz => hz) (fun z hz => hz) h1',
        ih2 (fun z hz => hz) (fun z hz => hz) h2',
        ih3 (fun z hz => hz) (fun z hz => hz) h3⟩
  | sD1 h1 hsub s ih =>
      intro Γ' Δ' hΓ hΔ h
      obtain ⟨hΓ₁, h1'⟩ := h
      exact ⟨hΓ₁, ih (fun z hz => hz) (fun z hz => hz) h1'⟩
  | sD2 h1 h2 hsub s1 s2 s3 ih1 ih2 ih3 =>
      intro Γ' Δ' hΓ hΔ h
      obtain ⟨hΓ₁, h1', h2', h3⟩ := h
      exact ⟨hΓ₁, ih1 (fun z hz => hz) (fun z hz => hz) h1',
        ih2 (fun z hz => hz) (fun z hz => hz) h2',
        ih3 (fun z hz => hz) (fun z hz => hz) h3⟩
  | sCut hc s1 s2 ih1 ih2 =>
      intro Γ' Δ' hΓ hΔ h
      exact ⟨ih1 hΓ (sub_cons hΔ) h.1, ih2 (sub_cons hΓ) hΔ h.2⟩

theorem weight_mono {c : Bool} {Γ Δ : List Formula} (t : SDer c Γ Δ)
    {Γ' Δ' : List Formula} (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') :
    weight (SDer.mono t hΓ hΔ) = weight t := by
  simp only [weight, cutCount_mono t hΓ hΔ, ssize_mono t hΓ hΔ]

/-- The fragment is closed under weakening: `SDer.mono` preserves cut count,
size, tail emptiness and hence weight. -/
theorem derBounded_weaken {n : Nat} {Γ Δ Γ' Δ' : List Formula} (h : DerBounded n Γ Δ)
    (hΓ : ∀ x ∈ Γ, x ∈ Γ') (hΔ : ∀ x ∈ Δ, x ∈ Δ') : DerBounded n Γ' Δ' := by
  obtain ⟨s, hcut, htails, hw⟩ := h
  refine ⟨SDer.mono s hΓ hΔ, ?_, emptyTails_mono s hΓ hΔ htails, ?_⟩
  · rw [cutCount_mono s hΓ hΔ]; exact hcut
  · rw [weight_mono s hΓ hΔ]; exact hw

/-! ### Membership in the fragment -/

/-- Initial sequents enter the fragment with weight one. -/
theorem derBounded_ax {Γ Δ : List Formula} {p : Nat} (hp : Formula.atom p ∈ Γ)
    (hq : Formula.atom p ∈ Δ) : DerBounded 1 Γ Δ :=
  ⟨.ax hp hq, rfl, trivial, by rw [weight_ax]; omega⟩

/-- Explosive sequents enter with weight one. -/
theorem derBounded_botL {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) : DerBounded 1 Γ Δ :=
  ⟨.botL hb, rfl, trivial, by rw [weight_botL]; omega⟩

/-- `→R` over an empty right tail composes the fragment. -/
theorem derBounded_sImpR {n : Nat} {Γ Δ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Δ) (h : DerBounded n (x :: Γ) (y :: [])) :
    DerBounded (n + 1) Γ Δ := by
  obtain ⟨s, hcut, htails, hw⟩ := h
  refine ⟨.sImpR hm (fun z hz => by simp at hz) s, ?_, by simp only [EmptyTails]; exact ⟨trivial, htails⟩, ?_⟩
  · rw [cutCount_sImpR]; exact hcut
  · rw [weight_sImpR]; omega

/-- `4` over an empty left tail composes the fragment. -/
theorem derBounded_sFour {n : Nat} {Γ Δ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Δ) (h : DerBounded n [] [b]) :
    DerBounded (n + 1) Γ Δ := by
  obtain ⟨s, hcut, htails, hw⟩ := h
  refine ⟨.sFour hm (fun z hz => by simp at hz) s, ?_,
    by simp only [EmptyTails]; exact ⟨trivial, htails⟩, ?_⟩
  · rw [cutCount_sFour]; exact hcut
  · rw [weight_sFour]; omega

/-- `T` over an empty left tail composes the fragment. -/
theorem derBounded_sT {n : Nat} {Γ Δ : List Formula} {b : Formula}
    (hm : Formula.box b ∈ Γ) (h : DerBounded n (b :: []) Δ) :
    DerBounded (n + 1) Γ Δ := by
  obtain ⟨s, hcut, htails, hw⟩ := h
  refine ⟨.sT hm (fun z hz => by simp at hz) s, ?_, by simp only [EmptyTails]; exact ⟨trivial, htails⟩, ?_⟩
  · rw [cutCount_sT]; exact hcut
  · rw [weight_sT]; omega

/-- `→L` over empty tails composes the fragment. -/
theorem derBounded_sImpL {n m : Nat} {Γ Δ : List Formula} {x y : Formula}
    (hm : Formula.imp x y ∈ Γ) (h1 : DerBounded n [] (x :: Δ))
    (h2 : DerBounded m (y :: []) Δ) : DerBounded (n + m + 1) Γ Δ := by
  obtain ⟨s1, hc1, ht1, hw1⟩ := h1
  obtain ⟨s2, hc2, ht2, hw2⟩ := h2
  refine ⟨.sImpL hm (fun z hz => by simp at hz) s1 s2, ?_, by simp only [EmptyTails]; exact ⟨trivial, ht1, ht2⟩, ?_⟩
  · rw [cutCount_sImpL]; omega
  · rw [weight_sImpL]; omega

/-- `D₁` over an empty left tail composes the fragment. -/
theorem derBounded_sD1 {n : Nat} {Γ Δ : List Formula} {φ ψ : Formula}
    (h1 : Formula.ob φ ψ ∈ Γ) (h : DerBounded n (φ :: []) []) :
    DerBounded (n + 1) Γ Δ := by
  obtain ⟨s, hcut, htails, hw⟩ := h
  refine ⟨.sD1 (Δ := Δ) h1 (fun z hz => by simp at hz) s, ?_, by simp only [EmptyTails]; exact ⟨trivial, htails⟩, ?_⟩
  · rw [cutCount_sD1]; exact hcut
  · rw [weight_sD1]; omega

/-- Discharge derivations are in the fragment with weight at most four. -/
theorem derBounded_closed {Γ Δ : List Formula} (d : Discharge true Γ Δ) :
    DerBounded 4 Γ Δ := by
  refine ⟨d.der, cutCount_discharge d, emptyTails_discharge d, ?_⟩
  have h := ssize_discharge_le d
  simp only [weight, cutCount_discharge d, Nat.mul_zero, Nat.zero_add]
  omega

/-- **A non-closed member of the fragment**: `x → x` on the right, proved by
`→R` over `ax` with an empty tail.  This is the open cut's conclusion shape, for
every atom. -/
theorem derBounded_atomSelfImp {Γ Δ : List Formula} {p : Nat}
    (hm : Formula.imp (Formula.atom p) (Formula.atom p) ∈ Δ) : DerBounded 2 Γ Δ := by
  refine derBounded_mono (n := 1 + 1) (by omega) ?_
  exact derBounded_sImpR (x := Formula.atom p) (y := Formula.atom p) hm
    (derBounded_ax (Γ := Formula.atom p :: Γ) (Δ := [Formula.atom p]) (p := p)
      (by simp) (by simp))

/-- The open cut's conclusion lies in the fragment. -/
theorem derBounded_openCutConclusion :
    DerBounded 7 [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  derBounded_mono (n := 2) (by omega)
    (derBounded_atomSelfImp (Γ := []) (p := 0)
      (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)]) (by simp))

/-- A `T`-shaped non-closed conclusion: a boxed atom on the left and the atom on
the right. -/
theorem derBounded_boxAtom {Γ Δ : List Formula} {p : Nat}
    (hm : Formula.box (Formula.atom p) ∈ Γ) (hq : Formula.atom p ∈ Δ) :
    DerBounded 2 Γ Δ := by
  refine derBounded_mono (n := 1 + 1) (by omega) ?_
  exact derBounded_sT (b := Formula.atom p) hm
    (derBounded_ax (Γ := [Formula.atom p]) (Δ := Δ) (p := p) (by simp) hq)

/-- A boxed self-implication on the right also enters the fragment. -/
theorem derBounded_boxSelfImp {Γ Δ : List Formula} {p : Nat}
    (hm : Formula.box (Formula.imp (Formula.atom p) (Formula.atom p)) ∈ Δ) :
    DerBounded 3 Γ Δ := by
  refine derBounded_mono (n := 2 + 1) (by omega) ?_
  exact derBounded_sFour hm
    (derBounded_atomSelfImp (Γ := []) (p := p)
      (Δ := [Formula.imp (Formula.atom p) (Formula.atom p)]) (by simp))

/-- **The dichotomy closes on the fragment.**  No cut node whose conclusion has a
cut-free empty-tailed proof of weight at most `7` is residual: the cut floor is
`8`, so the light proof always supplies a relocation step. -/
theorem cutResidual_not_derBounded {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (h : DerBounded 7 Γ Δ) : ¬ CutResidual hc u v := by
  obtain ⟨s, hcut, htails, hw⟩ := h
  refine not_cutResidual_of_cutfree s hcut htails ?_
  have hge := weight_sCut_ge_eight hc (u := u) (v := v)
  omega

/-- **Every cut node at a fragment conclusion is settled.** -/
theorem settled_of_derBounded {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (h : DerBounded 7 Γ Δ) : Settled (SDer.sCut hc u v) :=
  (settled_iff_not_residual hc u v).mpr (cutResidual_not_derBounded h)

/-- The fragment machinery recovers the known open cut: its residual is excluded
by the small conclusion `[] ⊢ [p → p]`. -/
theorem not_residual_openCut_via_fragment :
    ¬ CutResidual (a := Formula.atom 0) rfl sderOpenCutLeft sderOpenCutRight :=
  cutResidual_not_derBounded derBounded_openCutConclusion

/-- A second non-closed conclusion in the fragment, with a `T`-shaped left
context: `□p ⊢ p → p`.  This is not the open cut's shape, and it is not closed. -/
theorem derBounded_boxAtomImp :
    DerBounded 7 [Formula.box (Formula.atom 1)]
      [Formula.imp (Formula.atom 0) (Formula.atom 0)] :=
  derBounded_mono (n := 2) (by omega)
    (derBounded_atomSelfImp (Γ := [Formula.box (Formula.atom 1)]) (p := 0)
      (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)]) (by simp))

theorem not_closed_boxAtomImp :
    ¬ Nonempty (Discharge true [Formula.box (Formula.atom 1)]
      [Formula.imp (Formula.atom 0) (Formula.atom 0)]) := by
  rintro ⟨d⟩
  cases d <;> simp at *

/-- The fragment strictly exceeds the closed class: the open cut's conclusion is
in it and is not closed. -/
theorem derBounded_seven_nonclosed :
    DerBounded 7 [] [Formula.imp (Formula.atom 0) (Formula.atom 0)] ∧
      ¬ Nonempty (Discharge true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)]) :=
  ⟨derBounded_openCutConclusion, not_discharge_openCut⟩

/-- The non-closed part of the fragment is not confined to the open-cut shape:
`□p ⊢ p → p` also lies in it and is not closed. -/
theorem derBounded_seven_nonclosed_rich :
    DerBounded 7 [Formula.box (Formula.atom 1)]
        [Formula.imp (Formula.atom 0) (Formula.atom 0)] ∧
      ¬ Nonempty (Discharge true [Formula.box (Formula.atom 1)]
        [Formula.imp (Formula.atom 0) (Formula.atom 0)]) :=
  ⟨derBounded_boxAtomImp, not_closed_boxAtomImp⟩

/-! ## 4. The exact boundary at weight eight -/

/-- **A cut with two leaf premises is closed.**  Reading the leaf contexts of the
two premises against each other always yields an atom shared by the cut's
conclusion contexts (or a `⊥` on the left, or a `box ⊥` materialised by the cut
formula). -/
theorem closed_of_leaf_leaf {Γ Δ : List Formula} {a : Formula}
    (u : SDer true Γ (a :: Δ)) (hu : weight u = 1)
    (v : SDer true (a :: Γ) Δ) (hv : weight v = 1) :
    Nonempty (Discharge true Γ Δ) := by
  cases u with
  | ax hp hq =>
      cases v with
      | ax hp' hq' =>
          rcases List.mem_cons.mp hq with h | h
          · cases h
            rcases List.mem_cons.mp hp' with h' | h'
            · cases h'
              exact ⟨.ax hp hq'⟩
            · exact ⟨.ax h' hq'⟩
          · exact ⟨.ax hp h⟩
      | botL hb =>
          rcases List.mem_cons.mp hb with h | h
          · cases h
            rcases List.mem_cons.mp hq with h' | h'
            · cases h'
            · exact ⟨.ax hp h'⟩
          · exact ⟨.botL h⟩
      | sImpL hm hsub s1 s2 => rw [weight_sImpL] at hv; have h1 := weight_ge_one s1; have h2 := weight_ge_one s2; omega
      | sImpR hm hsub s => rw [weight_sImpR] at hv; have h := weight_ge_one s; omega
      | sFour hm hsub s => rw [weight_sFour] at hv; have h := weight_ge_one s; omega
      | sT hm hsub s => rw [weight_sT] at hv; have h := weight_ge_one s; omega
      | sMon h1 h2 hsub s1 s2 s3 => rw [weight_sMon] at hv; have h1' := weight_ge_one s1; have h2' := weight_ge_one s2; have h3' := weight_ge_one s3; omega
      | sD1 h1 hsub s => rw [weight_sD1] at hv; have h := weight_ge_one s; omega
      | sD2 h1 h2 hsub s1 s2 s3 => rw [weight_sD2] at hv; have h1' := weight_ge_one s1; have h2' := weight_ge_one s2; have h3' := weight_ge_one s3; omega
      | sCut hc s1 s2 => rw [weight_sCut] at hv; have h1 := weight_ge_one s1; have h2 := weight_ge_one s2; omega
  | botL hb => exact ⟨.botL hb⟩
  | sImpL hm hsub s1 s2 => rw [weight_sImpL] at hu; have h1 := weight_ge_one s1; have h2 := weight_ge_one s2; omega
  | sImpR hm hsub s => rw [weight_sImpR] at hu; have h := weight_ge_one s; omega
  | sFour hm hsub s => rw [weight_sFour] at hu; have h := weight_ge_one s; omega
  | sT hm hsub s => rw [weight_sT] at hu; have h := weight_ge_one s; omega
  | sMon h1 h2 hsub s1 s2 s3 => rw [weight_sMon] at hu; have h1' := weight_ge_one s1; have h2' := weight_ge_one s2; have h3' := weight_ge_one s3; omega
  | sD1 h1 hsub s => rw [weight_sD1] at hu; have h := weight_ge_one s; omega
  | sD2 h1 h2 hsub s1 s2 s3 => rw [weight_sD2] at hu; have h1' := weight_ge_one s1; have h2' := weight_ge_one s2; have h3' := weight_ge_one s3; omega
  | sCut hc s1 s2 => rw [weight_sCut] at hu; have h1 := weight_ge_one s1; have h2 := weight_ge_one s2; omega

/-- **Every cut node of weight at most eight is settled**: both premises are
leaves, and their cut is closed. -/
theorem settled_of_weight_le_eight {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 8) : Settled (SDer.sCut hc u v) := by
  have hge := weight_sCut_ge_eight hc (u := u) (v := v)
  have hwu : weight u = 1 := by
    rw [weight_sCut] at hw
    have h1 := weight_ge_one u
    have h2 := weight_ge_one v
    omega
  have hwv : weight v = 1 := by
    rw [weight_sCut] at hw
    have h1 := weight_ge_one u
    have h2 := weight_ge_one v
    omega
  obtain ⟨d⟩ := closed_of_leaf_leaf u hwu v hwv
  exact .sCut_closed hc d u v

/-- **The residual threshold**: an inhabited residual has weight at least nine. -/
theorem cutResidual_weight_ge_nine {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) : 9 ≤ weight (SDer.sCut hc u v) :=
  Nat.le_of_not_lt fun hlt =>
    hR.not_settled (settled_of_weight_le_eight (by omega))

/-- The weight-eight class is closed, hence residual-free. -/
theorem not_cutResidual_of_weight_le_eight {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 8) : ¬ CutResidual hc u v :=
  fun hR => hR.not_settled (settled_of_weight_le_eight hw)

end Scripture.Vedic.GbMDLCutResidual
