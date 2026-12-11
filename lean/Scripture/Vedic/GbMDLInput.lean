import Scripture.Vedic.GbMDLSatStep

/-!
# Layer 3 — GbMDL: the input side of the saturation transfer, decomposed exactly

`Scripture.Vedic.GbMDLCutElim.gderiv_of_deriv` proves *semantically* that every
`Der true Γ Δ` derivation has a cut-free `GDeriv Γ Δ` derivation: soundness
plus completeness (`cut_admissible`).  The syntactic route through
`GbMDLSatVariant.deriv_iff` is blocked on the **input side**: `der_to_sder`
uses the full copied contexts as the explicit tails of the variant derivation,
so at a cut node the premises need not satisfy `NoCopy` for the cut formula.
The repairs a tail-trimming transfer would need are strengthening and are
refuted (`left_tail_trim_false`, `right_tail_trim_false`), and the identity-tail
transfer is refuted outright at both invariants (`fullTail_saturation_false`,
`fullTail_satCl_false`).  This module isolates the input side exactly,
mechanizes the direct construction that avoids the saturation transfer, records
its kernel-checked fragments, and states the corrected endform.

## Route taken: (c), with the direct recursion of (a)

Route (a) — a canonical same-conclusion saturation closure on arbitrary
derivations — is not a shortcut.  The closure `InputSat` (resp. `InputSatCl`)
is a genuine factor: §5 proves the exact decomposition
`InputTransfer ↔ (∀ k, SatStep k) ∧ InputSat` and its `SatCl` analogue, and
§6 shows the identity-tail route to the closure cannot work.  What *is*
mechanizable syntactically is the direct construction of §2: structural
recursion on the cumulative derivation re-fires each rule on its recursively
cut-free premises, and only the `cut` constructor needs `SingleCut`, the
elimination of one cut between two cut-free derivations.  Hence the input
transfer requires no `Sat` transfer at all; it is *exactly* single-cut
admissibility (`inputTransfer_iff_singleCut`).  The rank-zero fragment of that
obligation, and the leaf cases, are closed syntactically (§§3–4).

## What is proved

### The direct construction (§2)

* `der_liftTrue` — a cut-free `Der` derivation is a `Der true` derivation.
* `inputTransfer_of_singleCut` — `SingleCut → InputTransfer`, by structural
  recursion on the `Der` proof; no saturation transfer, no `deriv_iff`, and no
  semantic ingredient occurs in the proof.
* `singleCut_of_inputTransfer` — the converse, by `Der.cut` and `der_liftTrue`.
* `inputTransfer_iff_singleCut` — the input transfer is exactly single-cut
  admissibility.

### The rank-zero input fragment (§3)

* `LowCuts` — the inductive predicate on cumulative derivations: every cut
  formula has rank zero (an atom or `⊥`).
* `gderiv_of_lowCuts` — every `LowCuts` derivation is cut-free derivable; the
  cut case is the syntactic rank-zero cut `GbMDL.gderiv_rank_zero_cut`.  This
  is the base cut class on which the direct recursion closes without a
  single-cut hypothesis.

### The leaf fragments of `SingleCut` (§4)

* `singleCut_rank_zero` — the rank-zero instance, from
  `GbMDL.gderiv_rank_zero_cut`.
* `singleCut_of_left_ax`, `singleCut_of_left_botL`,
  `singleCut_of_right_ax`, `singleCut_of_right_botL` — the cases where one
  premise is an initial sequent or `⊥L`; the shared atom or `⊥` survives into
  the merged conclusion unless it *is* the cut formula, where the rank-zero
  cut applies.

### Variant equivalence and the exact decomposition (§5)

* `variantCutElim_of_inputTransfer`, `inputTransfer_of_variantCutElim`,
  `inputTransfer_iff_variantCutElim`, `singleCut_iff_variantCutElim` — the
  input transfer (and single-cut admissibility) is variant cut elimination
  (through `SDer.toDer` and `deriv_iff`).
* `saturatedCutElim_iff_satStep`, `saturatedCutElimCl_iff_satClStep` — the
  imported characterisations `satStep_syntactic` and `satClStep_iff_cutfree`
  restated as definitions.
* `inputSat_iff_inputSatDer`, `inputSatCl_iff_inputSatClDer` — the `SDer`- and
  `Der`-shaped input closures agree.
* `variantCutElim_iff_satStep_and_inputSat`,
  `variantCutElim_iff_satClStep_and_inputSatCl` — the exact decompositions of
  variant cut elimination into (i) the saturation step on already saturated
  derivations and (ii) the input-side closure.
* `inputTransfer_iff_satStep_and_inputSat`,
  `inputTransfer_iff_satClStep_and_inputSatCl`,
  `inputTransfer_iff_satStep_and_inputSatDer`,
  `inputTransfer_iff_satClStep_and_inputSatClDer` — the same equivalences at
  the input statement, including the literal `Der`-shaped closure
  `∀ {Γ Δ}, Der true Γ Δ → ∃ s : SDer true Γ Δ, SatCl s`.
* `variantCutElim_of_singleCut`, `satStep_of_singleCut`,
  `satClStep_of_singleCut`, `inputSat_of_singleCut`,
  `inputSatCl_of_singleCut` — the direct construction *constructs* variant cut
  elimination, both saturation steps, and both input closures from
  `SingleCut`.
* `singleCut_iff_satStep_and_inputSat`,
  `singleCut_iff_satClStep_and_inputSatCl` — the direct-construction obligation
  is exactly the corrected endform.

### Consistency: the semantic instances (§5, end)

* `inputTransfer_semantic`, `variantCutElim_semantic`, `inputSat_semantic`,
  `inputSatCl_semantic`, `saturatedCutElim_semantic`,
  `saturatedCutElimCl_semantic` — the existing semantic theorems satisfy both
  factors, so the corrected endform is consistent and the decomposition loses
  nothing.  These instances are labelled semantic; they are *not* the syntactic
  proof.

### The naive full-tail transfer is refuted (§6)

* `not_deriv_true_nil_atom0`, `not_deriv_true_atom0_atom1` — the two soundness
  refutations used by the tail trims (the one-world m-frame).
* `left_tail_trim_false` — dropping the copied principal from a left context
  is strengthening and false.
* `right_tail_trim_false` — dropping a duplicate cut formula from a right tail
  is false: `[p] ⇒ [q, ⊥ → ⊥]` is derivable while `[p] ⇒ [q]` is not.
* `FullTail` — the identity-tail translation relation mirroring
  `GbMDLSatVariant.der_to_sder`.
* `inputWitnessLeft`, `inputWitnessRight`, `inputWitness`, and the `S`
  variants — a cumulative cut whose right premise is a `T` node and whose
  identity-tail image copies the cut formula `□p` into the explicit tail.
* `inputWitness_fullTail` — the witness is a full-tail translation pair.
* `not_sat_inputWitnessS`, `not_satCl_inputWitnessS` — the image fails both
  `Sat` and `SatCl`.
* `fullTail_saturation_false`, `fullTail_satCl_false` — no identity-tail
  transfer theorem `FullTail h t → Sat t` (resp. `SatCl t`) can hold.  This is
  the kernel form of "the direct transfer through `deriv_iff` is
  strengthening".

## The exact endform

The corrected, unconditional input statement is `InputTransfer`, and it is
equivalent to

`(∀ k, SatClStep k) ∧ (∀ {Γ Δ}, Der true Γ Δ → ∃ s : SDer true Γ Δ, SatCl s)`

(`inputTransfer_iff_satClStep_and_inputSatClDer`).  The first factor is the
nested-cut-free saturation step of `GbMDLSatStep`; the second is the input-side
closure operator.  Neither is obtained here syntactically: the identity-tail
route to the closure is refuted (§6), and the saturation step is exactly the
open nested-cut obligation (`GbMDLSatStep.nested_cut_obligation`).  The direct
construction replaces the pair by the single obligation `SingleCut`, which is
where the remaining syntactic work lives; its rank-zero and leaf fragments are
proved above.

## What remains, build-ordered

1. **`SingleCut` beyond the leaf/rank-zero fragments.**  This is the same
   frontier as the variant's `SatStep`/`SatClStep`: at a cut between cut-free
   premises, a commutation past a rule whose explicit tail contains the cut
   formula needs a tail trim (`left_tail_trim_false`,
   `right_tail_trim_false`), and the principal `4`/obligation cases need the
   context analyses of `GbMDLCutElim`.  A proof must strengthen the induction
   with a tail-avoidance invariant; the two trims show that the invariant cannot
   be recovered by dropping formulas from contexts.
2. **`InputSatCl`.**  Any syntactic proof has to construct the same-conclusion
   `SatCl` witness by a route other than the identity-tail translation; the
   witness `inputWitnessS` shows that translation is not saturated.
3. **Assembly.**  `singleCut_iff_satClStep_and_inputSatCl` and
   `inputTransfer_iff_satClStep_and_inputSatCl` turn the remaining ingredients
   into the input transfer syntactically; the semantic instances show the
   endform is consistent.

## Axiom profile

Every declaration uses only a subset of `[propext, Quot.sound]`; the six
labelled semantic instances at the end of §5 additionally use
`Classical.choice` (checked with `#print axioms`).  No `sorry`/`admit`/`axiom`/
`native_decide` occurs.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.defProp false

namespace Scripture.Vedic.GbMDLInput

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLSatStep

/-! ## 1. The input statement and its single-cut normal form -/

/-- `InputTransfer`: every derivation of GbMDL + Cut has a cut-free GbMDL
derivation.  This is the statement proved semantically by
`GbMDLCutElim.gderiv_of_deriv`. -/
def InputTransfer : Prop :=
  ∀ {Γ Δ : List Formula}, Der true Γ Δ → GDeriv Γ Δ

/-- `SingleCut`: a cut between two *cut-free* derivations is eliminable.  This
is the only ingredient the direct recursion on a cumulative derivation needs;
no saturation transfer occurs. -/
def SingleCut : Prop :=
  ∀ {Γ Δ : List Formula} {a : Formula},
    GDeriv Γ (a :: Δ) → GDeriv (a :: Γ) Δ → GDeriv Γ Δ

/-- `VariantCutElim`: every saturated-variant derivation of the calculus with
cut has a cut-free counterpart.  By `deriv_iff` this is the same statement as
`InputTransfer`, but stated on the reified variant. -/
def VariantCutElim : Prop :=
  ∀ {Γ Δ : List Formula}, SDer true Γ Δ → Nonempty (SDer false Γ Δ)

/-- `InputSat`: the input-side saturation closure — every variant derivation
has a *same-conclusion* saturated variant derivation.  This is the exact
closure operation route (a) would need; it is not supplied by `deriv_iff`. -/
def InputSat : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), ∃ s : SDer true Γ Δ, Sat s

/-- `InputSatCl`: the same closure at the corrected subformula-closure
invariant `SatCl` of `GbMDLSatStep`.  This is the exact input-side ingredient
of the corrected endform. -/
def InputSatCl : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), ∃ s : SDer true Γ Δ, SatCl s

/-- The `Der`-shaped form of `InputSat`, the literal
`Der true Γ Δ → ∃ saturated SDer` closure statement. -/
def InputSatDer : Prop :=
  ∀ {Γ Δ : List Formula}, Der true Γ Δ → ∃ s : SDer true Γ Δ, Sat s

/-- The `Der`-shaped form of `InputSatCl`. -/
def InputSatClDer : Prop :=
  ∀ {Γ Δ : List Formula}, Der true Γ Δ → ∃ s : SDer true Γ Δ, SatCl s

/-- Saturated cut elimination in the variant: the RHS of
`GbMDLSatStep.satStep_syntactic`. -/
def SaturatedCutElim : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), Sat t → Nonempty (SDer false Γ Δ)

/-- `SatCl` cut elimination in the variant: the RHS of
`GbMDLSatStep.satClStep_iff_cutfree`. -/
def SaturatedCutElimCl : Prop :=
  ∀ {Γ Δ : List Formula} (t : SDer true Γ Δ), SatCl t → Nonempty (SDer false Γ Δ)

/-! ## 2. The direct construction: input recursion through one cut -/

/-- Every cut-free GbMDL derivation is a derivation of GbMDL + Cut.  The `cut`
constructor is impossible in the source derivation (`false = true`). -/
theorem der_liftTrue : ∀ {Γ Δ : List Formula}, Der false Γ Δ → Der true Γ Δ := by
  intro Γ Δ h
  induction h with
  | ax hp hq => exact .ax hp hq
  | botL hb => exact .botL hb
  | impL hm s1 s2 ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm s ih => exact .impR hm ih
  | four hm s ih => exact .four hm ih
  | t hm s ih => exact .t hm ih
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 s ih => exact .d1 h1 ih
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 => exact .d2 h1 h2 ih1 ih2 ih3
  | cut hc s1 s2 ih1 ih2 => cases hc

/-- **The input transfer from single-cut admissibility, syntactically.**  If a
cut between two cut-free derivations is eliminable (`SingleCut`), then every
cumulative derivation is cut-free derivable, by plain structural recursion on
the `Der` proof: each rule is re-fired on the recursively cut-free premises,
and the `cut` constructor is handed to `SingleCut`.  No `Sat`, no `SatCl`, no
`deriv_iff` and no semantic ingredient occurs in the proof. -/
theorem inputTransfer_of_singleCut (SC : SingleCut) :
    ∀ {Γ Δ : List Formula}, Der true Γ Δ → GDeriv Γ Δ := by
  intro Γ Δ h
  induction h with
  | ax hp hq => exact .ax hp hq
  | botL hb => exact .botL hb
  | impL hm s1 s2 ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm s ih => exact .impR hm ih
  | four hm s ih => exact .four hm ih
  | t hm s ih => exact .t hm ih
  | mon h1 h2 s1 s2 s3 ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 s ih => exact .d1 h1 ih
  | d2 h1 h2 s1 s2 s3 ih1 ih2 ih3 => exact .d2 h1 h2 ih1 ih2 ih3
  | cut hc s1 s2 ih1 ih2 =>
      rename_i a
      exact SC ih1 ih2

/-- Conversely, the input transfer proves single-cut admissibility: the two
cut-free premises are cumulative derivations with cut, and one application of
`Der.cut` reduces to `InputTransfer`. -/
theorem singleCut_of_inputTransfer (H : InputTransfer) : SingleCut := by
  unfold InputTransfer at H
  intro Γ Δ a h1 h2
  exact H (.cut rfl (der_liftTrue h1) (der_liftTrue h2))

/-- **The input side is exactly single-cut admissibility.** -/
theorem inputTransfer_iff_singleCut : InputTransfer ↔ SingleCut :=
  ⟨singleCut_of_inputTransfer, inputTransfer_of_singleCut⟩

/-! ## 3. The rank-zero input fragment -/

/-- `LowCuts h`: every cut formula of the cumulative derivation `h` has rank
zero (i.e. is an atom or `⊥`).  This is the `Der`-level analogue of
`crk = 0`; it is the largest cut class on which the direct recursion closes
without any saturation or single-cut hypothesis.  It is an inductive predicate
mirroring the rule structure, so that its own induction is the structural
recursion of the direct construction. -/
inductive LowCuts : {Γ Δ : List Formula} → Der true Γ Δ → Prop where
  /-- Atomic initial sequent. -/
  | ax {Γ Δ : List Formula} {p : Nat} (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ) :
      LowCuts (.ax hp hq)
  /-- `⊥` on the left. -/
  | botL {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) : LowCuts (.botL hb)
  /-- `→L`. -/
  | impL {Γ Δ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Γ)
      {s1 : Der true Γ (x :: Δ)} {s2 : Der true (y :: Γ) Δ}
      (f1 : LowCuts s1) (f2 : LowCuts s2) : LowCuts (.impL hm s1 s2)
  /-- `→R`. -/
  | impR {Γ Δ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Δ)
      {s : Der true (x :: Γ) (y :: Δ)} (f : LowCuts s) : LowCuts (.impR hm s)
  /-- Rule `4`. -/
  | four {Γ Δ : List Formula} {b : Formula} (hm : Formula.box b ∈ Δ)
      {s : Der true (boxes Γ) [b]} (f : LowCuts s) : LowCuts (.four hm s)
  /-- `T`. -/
  | t {Γ Δ : List Formula} {b : Formula} (hm : Formula.box b ∈ Γ)
      {s : Der true (b :: Γ) Δ} (f : LowCuts s) : LowCuts (.t hm s)
  /-- `Mon`. -/
  | mon {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
      {s1 : Der true (φ :: boxes Γ) [θ]} {s2 : Der true (ψ :: boxes Γ) [χ]}
      {s3 : Der true (χ :: boxes Γ) [ψ]}
      (f1 : LowCuts s1) (f2 : LowCuts s2) (f3 : LowCuts s3) :
      LowCuts (.mon h1 h2 s1 s2 s3)
  /-- `D₁`. -/
  | d1 {Γ Δ : List Formula} {φ ψ : Formula} (h1 : Formula.ob φ ψ ∈ Γ)
      {s : Der true (φ :: boxes Γ) []} (f : LowCuts s) : LowCuts (.d1 h1 s)
  /-- `D₂`. -/
  | d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
      {s1 : Der true (φ :: θ :: boxes Γ) []} {s2 : Der true (ψ :: boxes Γ) [χ]}
      {s3 : Der true (χ :: boxes Γ) [ψ]}
      (f1 : LowCuts s1) (f2 : LowCuts s2) (f3 : LowCuts s3) :
      LowCuts (.d2 h1 h2 s1 s2 s3)
  /-- A cut whose formula has rank zero. -/
  | cut {Γ Δ : List Formula} {a : Formula} (hc : true = true) (h0 : rank a = 0)
      {s1 : Der true Γ (a :: Δ)} {s2 : Der true (a :: Γ) Δ}
      (f1 : LowCuts s1) (f2 : LowCuts s2) : LowCuts (.cut hc s1 s2)

/-- **The rank-zero input transfer, syntactically.**  Every cumulative
derivation whose cut formulas are all atoms or `⊥` is cut-free derivable.  The
proof is induction on the `LowCuts` derivation (equivalently, structural
recursion on the cumulative proof); at a cut node the recursive results are
combined by the syntactic rank-zero cut `GbMDL.gderiv_rank_zero_cut`.  No
saturation transfer and no semantic ingredient is used. -/
theorem gderiv_of_lowCuts :
    ∀ {Γ Δ : List Formula} {h : Der true Γ Δ}, LowCuts h → GDeriv Γ Δ := by
  intro Γ Δ h hl
  induction hl with
  | ax hp hq => exact .ax hp hq
  | botL hb => exact .botL hb
  | impL hm f1 f2 ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm f ih => exact .impR hm ih
  | four hm f ih => exact .four hm ih
  | t hm f ih => exact .t hm ih
  | mon h1 h2 f1 f2 f3 ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 f ih => exact .d1 h1 ih
  | d2 h1 h2 f1 f2 f3 ih1 ih2 ih3 => exact .d2 h1 h2 ih1 ih2 ih3
  | cut hc h0 f1 f2 ih1 ih2 => exact gderiv_rank_zero_cut h0 ih1 ih2

/-! ## 4. The leaf fragments of `SingleCut` -/

/-- The rank-zero fragment of `SingleCut`, imported from the syntactic
rank-zero cut `GbMDL.gderiv_rank_zero_cut`. -/
theorem singleCut_rank_zero {Γ Δ : List Formula} {a : Formula} (h0 : rank a = 0)
    (h1 : GDeriv Γ (a :: Δ)) (h2 : GDeriv (a :: Γ) Δ) : GDeriv Γ Δ :=
  gderiv_rank_zero_cut h0 h1 h2

/-- `SingleCut` when the left premise is an initial sequent: the shared atom
survives into the merged conclusion unless it *is* the cut formula, in which
case the formula is atomic and `singleCut_rank_zero` applies. -/
theorem singleCut_of_left_ax {Γ Δ : List Formula} {a : Formula} {p : Nat}
    (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ a :: Δ)
    (h2 : GDeriv (a :: Γ) Δ) : GDeriv Γ Δ := by
  rcases List.mem_cons.mp hq with h | h
  · subst h
    exact gderiv_rank_zero_cut (rank_atom p) (.ax hp List.mem_cons_self) h2
  · exact .ax hp h

/-- `SingleCut` when the left premise's left context already contains `⊥`: the
merged conclusion is `⊥L`, independently of the cut formula. -/
theorem singleCut_of_left_botL {Γ Δ : List Formula} {a : Formula}
    (hb : Formula.bot ∈ Γ) (h1 : GDeriv Γ (a :: Δ))
    (h2 : GDeriv (a :: Γ) Δ) : GDeriv Γ Δ :=
  .botL hb

/-- `SingleCut` when the right premise is an initial sequent, the dual of
`singleCut_of_left_ax`. -/
theorem singleCut_of_right_ax {Γ Δ : List Formula} {a : Formula} {p : Nat}
    (hp : Formula.atom p ∈ a :: Γ) (hq : Formula.atom p ∈ Δ)
    (h1 : GDeriv Γ (a :: Δ)) : GDeriv Γ Δ := by
  rcases List.mem_cons.mp hp with h | h
  · subst h
    exact gderiv_rank_zero_cut (rank_atom p) h1 (.ax List.mem_cons_self hq)
  · exact .ax h hq

/-- `SingleCut` when the right premise's left context contains `⊥` in its tail,
the dual of `singleCut_of_left_botL`; if the `⊥` is the cut formula itself, the
rank-zero cut applies. -/
theorem singleCut_of_right_botL {Γ Δ : List Formula} {a : Formula}
    (hb : Formula.bot ∈ a :: Γ) (h1 : GDeriv Γ (a :: Δ)) : GDeriv Γ Δ := by
  rcases List.mem_cons.mp hb with h | h
  · subst h
    exact gderiv_rank_zero_cut rank_bot h1 (.botL List.mem_cons_self)
  · exact .botL h

/-! ## 5. Equivalence with the variant and the exact decomposition -/

/-- Forward direction of the variant equivalence: apply the input transfer to
the cumulative image `SDer.toDer` and read the cut-free variant derivation off
`sder_false_iff`. -/
theorem variantCutElim_of_inputTransfer (H : InputTransfer) : VariantCutElim := by
  intro Γ Δ t
  exact (sder_false_iff (Γ := Γ) (Δ := Δ)).mp (H t.toDer)

/-- Backward direction of the variant equivalence: `deriv_iff` sends a
cumulative derivation to the variant, `VariantCutElim` cuts it down to the
cut-free variant, and `gderiv_of_sder_false` forgets the variant. -/
theorem inputTransfer_of_variantCutElim (H : VariantCutElim) : InputTransfer := by
  intro Γ Δ h
  obtain ⟨t⟩ := der_to_sder h
  obtain ⟨u⟩ := H t
  exact gderiv_of_sder_false u

/-- **The input transfer is variant cut elimination.** -/
theorem inputTransfer_iff_variantCutElim : InputTransfer ↔ VariantCutElim :=
  ⟨variantCutElim_of_inputTransfer, inputTransfer_of_variantCutElim⟩

/-- **Single-cut admissibility is variant cut elimination**, by the two
equivalences above. -/
theorem singleCut_iff_variantCutElim : SingleCut ↔ VariantCutElim :=
  inputTransfer_iff_singleCut.symm.trans inputTransfer_iff_variantCutElim

/-- Saturated variant cut elimination is exactly the existing saturation step
`∀ k, SatStep k` (`GbMDLSatStep.satStep_syntactic`). -/
theorem saturatedCutElim_iff_satStep :
    (∀ k, SatStep k) ↔ SaturatedCutElim :=
  satStep_syntactic

/-- `SatCl` variant cut elimination is exactly the existing corrected step
`∀ k, SatClStep k` (`GbMDLSatStep.satClStep_iff_cutfree`). -/
theorem saturatedCutElimCl_iff_satClStep :
    (∀ k, SatClStep k) ↔ SaturatedCutElimCl :=
  satClStep_iff_cutfree

/-- The `Der`-shaped and `SDer`-shaped input saturation closures agree. -/
theorem inputSat_iff_inputSatDer : InputSat ↔ InputSatDer := by
  constructor
  · intro H Γ Δ h
    obtain ⟨t⟩ := der_to_sder h
    exact H t
  · intro H Γ Δ t
    exact H t.toDer

/-- The `Der`-shaped and `SDer`-shaped `SatCl` input closures agree. -/
theorem inputSatCl_iff_inputSatClDer : InputSatCl ↔ InputSatClDer := by
  constructor
  · intro H Γ Δ h
    obtain ⟨t⟩ := der_to_sder h
    exact H t
  · intro H Γ Δ t
    exact H t.toDer

/-- **The exact decomposition at `Sat`.**  Variant cut elimination is the
conjunction of (i) the corrected saturation step `∀ k, SatStep k` on already
saturated derivations and (ii) the input-side closure `InputSat` that turns an
arbitrary derivation into a saturated one.  The first factor only consumes
saturated inputs and the second only produces them; together they are exactly
the input statement. -/
theorem variantCutElim_iff_satStep_and_inputSat :
    VariantCutElim ↔ (∀ k, SatStep k) ∧ InputSat := by
  constructor
  · intro H
    refine ⟨saturatedCutElim_iff_satStep.mpr ?_, ?_⟩
    · intro Γ Δ t _
      exact H t
    · intro Γ Δ t
      obtain ⟨u⟩ := H t
      exact ⟨SDer.liftTrue u, sder_liftTrue_sat u⟩
  · rintro ⟨HS, HI⟩
    have hs : SaturatedCutElim := saturatedCutElim_iff_satStep.mp HS
    intro Γ Δ t
    obtain ⟨s, hsat⟩ := HI t
    exact hs s hsat

/-- **The exact decomposition at `SatCl`.**  The corrected invariant's step
`∀ k, SatClStep k` and the `SatCl` input closure together are exactly variant
cut elimination. -/
theorem variantCutElim_iff_satClStep_and_inputSatCl :
    VariantCutElim ↔ (∀ k, SatClStep k) ∧ InputSatCl := by
  constructor
  · intro H
    refine ⟨saturatedCutElimCl_iff_satClStep.mpr ?_, ?_⟩
    · intro Γ Δ t _
      exact H t
    · intro Γ Δ t
      obtain ⟨u⟩ := H t
      exact ⟨SDer.liftTrue u, sder_liftTrue_satCl u⟩
  · rintro ⟨HS, HI⟩
    have hs : SaturatedCutElimCl := saturatedCutElimCl_iff_satClStep.mp HS
    intro Γ Δ t
    obtain ⟨s, hsat⟩ := HI t
    exact hs s hsat

/-- **The exact endform of the input side, at `Sat`.** -/
theorem inputTransfer_iff_satStep_and_inputSat :
    InputTransfer ↔ (∀ k, SatStep k) ∧ InputSat :=
  inputTransfer_iff_variantCutElim.trans variantCutElim_iff_satStep_and_inputSat

/-- **The exact endform of the input side, at `SatCl`.** -/
theorem inputTransfer_iff_satClStep_and_inputSatCl :
    InputTransfer ↔ (∀ k, SatClStep k) ∧ InputSatCl :=
  inputTransfer_iff_variantCutElim.trans variantCutElim_iff_satClStep_and_inputSatCl

/-- The unchanged-`Sat` endform with the literal `Der`-shaped closure. -/
theorem inputTransfer_iff_satStep_and_inputSatDer :
    InputTransfer ↔ (∀ k, SatStep k) ∧ InputSatDer := by
  rw [inputTransfer_iff_satStep_and_inputSat, inputSat_iff_inputSatDer]

/-- **The corrected endform with the literal `Der`-shaped closure**:
`Der true Γ Δ → ∃ s : SDer true Γ Δ, SatCl s` is exactly the input-side
closure that, together with the nested-cut-free step, gives the input
transfer. -/
theorem inputTransfer_iff_satClStep_and_inputSatClDer :
    InputTransfer ↔ (∀ k, SatClStep k) ∧ InputSatClDer := by
  rw [inputTransfer_iff_satClStep_and_inputSatCl, inputSatCl_iff_inputSatClDer]

/-- Single-cut admissibility gives variant cut elimination, through the direct
input recursion. -/
theorem variantCutElim_of_singleCut (SC : SingleCut) : VariantCutElim :=
  variantCutElim_of_inputTransfer (inputTransfer_of_singleCut SC)

/-- Single-cut admissibility constructs the existing saturation step
`∀ k, SatStep k`, through variant cut elimination. -/
theorem satStep_of_singleCut (SC : SingleCut) : ∀ k, SatStep k :=
  saturatedCutElim_iff_satStep.mpr
    (fun {Γ Δ} t _ => variantCutElim_of_singleCut SC t)

/-- Single-cut admissibility constructs the corrected step
`∀ k, SatClStep k`, through variant cut elimination. -/
theorem satClStep_of_singleCut (SC : SingleCut) : ∀ k, SatClStep k :=
  saturatedCutElimCl_iff_satClStep.mpr
    (fun {Γ Δ} t _ => variantCutElim_of_singleCut SC t)

/-- **Single-cut admissibility constructs the `Sat` input closure.**  The
direct input recursion gives variant cut elimination; a cut-free witness lifted
to the variant is saturated (`sder_liftTrue_sat`). -/
theorem inputSat_of_singleCut (SC : SingleCut) : InputSat :=
  (variantCutElim_iff_satStep_and_inputSat.mp
    (variantCutElim_of_inputTransfer (inputTransfer_of_singleCut SC))).2

/-- **Single-cut admissibility constructs the `SatCl` input closure.** -/
theorem inputSatCl_of_singleCut (SC : SingleCut) : InputSatCl :=
  (variantCutElim_iff_satClStep_and_inputSatCl.mp
    (variantCutElim_of_inputTransfer (inputTransfer_of_singleCut SC))).2

/-- **The direct-construction obligation is exactly the corrected endform at
`Sat`.** -/
theorem singleCut_iff_satStep_and_inputSat :
    SingleCut ↔ (∀ k, SatStep k) ∧ InputSat :=
  inputTransfer_iff_singleCut.symm.trans inputTransfer_iff_satStep_and_inputSat

/-- **The direct-construction obligation is exactly the corrected endform at
`SatCl`.** -/
theorem singleCut_iff_satClStep_and_inputSatCl :
    SingleCut ↔ (∀ k, SatClStep k) ∧ InputSatCl :=
  inputTransfer_iff_singleCut.symm.trans inputTransfer_iff_satClStep_and_inputSatCl

/-! ### The endform is consistent: the semantic instances

These are the instances of the decomposition's factors supplied by the existing
semantic theorems.  They are recorded to show the corrected endform is
satisfiable and that the decomposition loses nothing; they are *not* the
syntactic proof. -/

/-- The semantic input transfer, `GbMDLCutElim.gderiv_of_deriv`. -/
theorem inputTransfer_semantic : InputTransfer := by
  intro Γ Δ h
  exact gderiv_of_deriv h

/-- The semantic variant cut elimination, through `InputTransfer`. -/
theorem variantCutElim_semantic : VariantCutElim :=
  variantCutElim_of_inputTransfer inputTransfer_semantic

/-- The semantic `Sat` input closure. -/
theorem inputSat_semantic : InputSat :=
  (variantCutElim_iff_satStep_and_inputSat.mp variantCutElim_semantic).2

/-- The semantic `SatCl` input closure. -/
theorem inputSatCl_semantic : InputSatCl :=
  (variantCutElim_iff_satClStep_and_inputSatCl.mp variantCutElim_semantic).2

/-- The semantic saturated cut elimination (the RHS of `satStep_syntactic`). -/
theorem saturatedCutElim_semantic : SaturatedCutElim :=
  saturatedCutElim_iff_satStep.mp satStep_semantic

/-- The semantic `SatCl` cut elimination (the RHS of
`satClStep_iff_cutfree`). -/
theorem saturatedCutElimCl_semantic : SaturatedCutElimCl :=
  saturatedCutElimCl_iff_satClStep.mp satClStep_semantic

/-! ## 6. The naive full-tail transfer and the two tail repairs are refuted

This is the input-side counterpart of `GbMDLSatStep.local_sat_preservation_false`:
there a retained merge of cut-free premises copied a *subformula* of the cut
formula into a tail; here the identity-tail image of a cut premise copies the
cut formula itself into a `T` tail.  In both cases a tail repair would be
strengthening, and the repairs are refuted below. -/

/-- `Der true [] [atom 0]` is not derivable, by soundness in the one-world
m-frame.  This is the refutation nucleus for the left tail trim. -/
theorem not_deriv_true_nil_atom0 : ¬ Der true [] [Formula.atom 0] :=
  fun h => not_valid_atom0 ((valid_iff_svalid _).mpr (Der.sound h))

/-- `Der true [atom 0] [atom 1]` is not derivable, by the same one-world
model (`p` true, `q` false).  This is the refutation nucleus for the right
tail trim. -/
theorem not_deriv_true_atom0_atom1 : ¬ Der true [Formula.atom 0] [Formula.atom 1] := by
  intro h
  have hv := (Der.sound h) 1 oneWorld oneWorld_mframe (fun p _ => p == 0) 0
    (fun γ hγ => by
      simp only [List.mem_singleton] at hγ
      subst hγ
      rfl)
  obtain ⟨δ, hδ, hδt⟩ := hv
  simp only [List.mem_singleton] at hδ
  subst hδ
  simp only [Frame.eval] at hδt
  simp at hδt

/-- **The left tail repair is strengthening and is false.**  Dropping the
copied principal `a` from the left context is not admissible in GbMDL + Cut.
This is the repair that a full-tail translation would need at every left rule
whose explicit tail contains the cut formula (in particular at a left rule that
introduces the cut formula itself). -/
theorem left_tail_trim_false :
    ¬ (∀ {Γ Δ : List Formula} {a : Formula}, Der true (a :: Γ) Δ → Der true Γ Δ) := by
  intro H
  have h : Der true [Formula.atom 0] [Formula.atom 0] :=
    .ax List.mem_cons_self List.mem_cons_self
  exact not_deriv_true_nil_atom0 (H h)

/-- **The right tail repair is strengthening and is false.**  Dropping a
duplicate occurrence of the cut formula from an explicit right tail is not
admissible either: `[p] ⇒ [q, O]` is derivable for the tautology
`O = ⊥ → ⊥`, while `[p] ⇒ [q]` is not.  This is the second repair a full-tail
translation would need when the cut formula occurs in a right side context. -/
theorem right_tail_trim_false :
    ¬ (∀ {Γ Δ : List Formula} {x y a : Formula},
        Der true (x :: Γ) (y :: a :: Δ) → Der true (x :: Γ) (y :: Δ)) := by
  intro H
  have hpre : Der true [Formula.atom 0] [Formula.atom 1, Formula.top] :=
    .impR (Γ := [Formula.atom 0]) (Δ := [Formula.atom 1, Formula.top])
      (a := Formula.bot) (b := Formula.bot)
      (List.mem_cons_of_mem (Formula.atom 1) List.mem_cons_self)
      (.botL (Γ := [Formula.bot, Formula.atom 0])
        (Δ := [Formula.bot, Formula.atom 1, Formula.top]) (by simp))
  exact not_deriv_true_atom0_atom1 (H hpre)

/-! ### The full-tail translation relation -/

/-- `FullTail h t`: `t` is the saturated-variant derivation obtained from the
cumulative derivation `h` by the identity-tail translation of
`GbMDLSatVariant.der_to_sder` (every rule keeps its whole conclusion context as
the explicit tail).  The relation makes that translation transparent, so its
failures can be kernel-checked. -/
inductive FullTail : {Γ Δ : List Formula} → Der true Γ Δ → SDer true Γ Δ → Prop where
  /-- Atomic initial sequent. -/
  | ax {Γ Δ : List Formula} {p : Nat} (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ) :
      FullTail (.ax hp hq) (.ax hp hq)
  /-- `⊥` on the left. -/
  | botL {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) :
      FullTail (.botL hb) (.botL hb)
  /-- Non-cumulative `→L` at the identity tail `Γ`. -/
  | impL {Γ Δ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Γ)
      {s1 : Der true Γ (x :: Δ)} {s2 : Der true (y :: Γ) Δ}
      {t1 : SDer true Γ (x :: Δ)} {t2 : SDer true (y :: Γ) Δ}
      (f1 : FullTail s1 t1) (f2 : FullTail s2 t2) :
      FullTail (.impL hm s1 s2) (.sImpL hm (fun z hz => hz) t1 t2)
  /-- Non-cumulative `→R` at the identity tail `Δ`. -/
  | impR {Γ Δ : List Formula} {x y : Formula} (hm : Formula.imp x y ∈ Δ)
      {s : Der true (x :: Γ) (y :: Δ)} {t : SDer true (x :: Γ) (y :: Δ)}
      (f : FullTail s t) :
      FullTail (.impR hm s) (.sImpR hm (fun z hz => hz) t)
  /-- Rule `4` at the identity tail `Γ^□`. -/
  | four {Γ Δ : List Formula} {b : Formula} (hm : Formula.box b ∈ Δ)
      {s : Der true (boxes Γ) [b]} {t : SDer true (boxes Γ) [b]}
      (f : FullTail s t) :
      FullTail (.four hm s) (.sFour hm (fun z hz => hz) t)
  /-- `T` at the identity tail `Γ`. -/
  | t {Γ Δ : List Formula} {b : Formula} (hm : Formula.box b ∈ Γ)
      {s : Der true (b :: Γ) Δ} {t : SDer true (b :: Γ) Δ}
      (f : FullTail s t) :
      FullTail (.t hm s) (.sT hm (fun z hz => hz) t)
  /-- `Mon` at the identity tail `Γ^□`. -/
  | mon {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Δ)
      {s1 : Der true (φ :: boxes Γ) [θ]} {s2 : Der true (ψ :: boxes Γ) [χ]}
      {s3 : Der true (χ :: boxes Γ) [ψ]}
      {t1 : SDer true (φ :: boxes Γ) [θ]} {t2 : SDer true (ψ :: boxes Γ) [χ]}
      {t3 : SDer true (χ :: boxes Γ) [ψ]}
      (f1 : FullTail s1 t1) (f2 : FullTail s2 t2) (f3 : FullTail s3 t3) :
      FullTail (.mon h1 h2 s1 s2 s3) (.sMon h1 h2 (fun z hz => hz) t1 t2 t3)
  /-- `D₁` at the identity tail `Γ^□`. -/
  | d1 {Γ Δ : List Formula} {φ ψ : Formula} (h1 : Formula.ob φ ψ ∈ Γ)
      {s : Der true (φ :: boxes Γ) []} {t : SDer true (φ :: boxes Γ) []}
      (f : FullTail s t) :
      FullTail (.d1 h1 s) (.sD1 (Δ := Δ) h1 (fun z hz => hz) t)
  /-- `D₂` at the identity tail `Γ^□`. -/
  | d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula}
      (h1 : Formula.ob φ ψ ∈ Γ) (h2 : Formula.ob θ χ ∈ Γ)
      {s1 : Der true (φ :: θ :: boxes Γ) []} {s2 : Der true (ψ :: boxes Γ) [χ]}
      {s3 : Der true (χ :: boxes Γ) [ψ]}
      {t1 : SDer true (φ :: θ :: boxes Γ) []} {t2 : SDer true (ψ :: boxes Γ) [χ]}
      {t3 : SDer true (χ :: boxes Γ) [ψ]}
      (f1 : FullTail s1 t1) (f2 : FullTail s2 t2) (f3 : FullTail s3 t3) :
      FullTail (.d2 h1 h2 s1 s2 s3) (.sD2 (Δ := Δ) h1 h2 (fun z hz => hz) t1 t2 t3)
  /-- The cut rule at the same shared contexts. -/
  | cut {Γ Δ : List Formula} {a : Formula} (hc : true = true)
      {s1 : Der true Γ (a :: Δ)} {s2 : Der true (a :: Γ) Δ}
      {t1 : SDer true Γ (a :: Δ)} {t2 : SDer true (a :: Γ) Δ}
      (f1 : FullTail s1 t1) (f2 : FullTail s2 t2) :
      FullTail (.cut hc s1 s2) (.sCut hc t1 t2)

/-- Left premise of the full-tail witness: `⊥ ⇒ □p`, by `⊥L`. -/
def inputWitnessLeft : Der true [Formula.bot] [Formula.box (Formula.atom 0)] :=
  .botL List.mem_cons_self

/-- Right premise of the full-tail witness: `□p, ⊥ ⇒ ∅`, by `T` at the
identity tail `[□p, ⊥]` on a `⊥L` premise.  The identity-tail `T` node
therefore has a tail containing the cut formula `□p`. -/
def inputWitnessRight : Der true [Formula.box (Formula.atom 0), Formula.bot] [] :=
  .t (a := Formula.atom 0) (Γ := [Formula.box (Formula.atom 0), Formula.bot]) (Δ := [])
    List.mem_cons_self
    (.botL (Γ := [Formula.atom 0, Formula.box (Formula.atom 0), Formula.bot]) (Δ := [])
      (List.mem_cons_of_mem (Formula.atom 0)
        (List.mem_cons_of_mem (Formula.box (Formula.atom 0)) List.mem_cons_self)))

/-- The cumulative witness `⊥ ⇒ ∅`, the cut of the two premises on `□p`. -/
def inputWitness : Der true [Formula.bot] [] :=
  .cut rfl inputWitnessLeft inputWitnessRight

/-- The variant image of `inputWitnessLeft`. -/
def inputWitnessLeftS : SDer true [Formula.bot] [Formula.box (Formula.atom 0)] :=
  .botL List.mem_cons_self

/-- The variant image of `inputWitnessRight`: the same `T` node, at the
identity tail `[□p, ⊥]`. -/
def inputWitnessRightS : SDer true [Formula.box (Formula.atom 0), Formula.bot] [] :=
  .sT (b := Formula.atom 0) (Γ := [Formula.box (Formula.atom 0), Formula.bot]) (Δ := [])
    (Γ₁ := [Formula.box (Formula.atom 0), Formula.bot])
    List.mem_cons_self (fun _ hz => hz)
    (.botL (Γ := [Formula.atom 0, Formula.box (Formula.atom 0), Formula.bot]) (Δ := [])
      (List.mem_cons_of_mem (Formula.atom 0)
        (List.mem_cons_of_mem (Formula.box (Formula.atom 0)) List.mem_cons_self)))

/-- The variant image of the witness cut. -/
def inputWitnessS : SDer true [Formula.bot] [] :=
  .sCut rfl inputWitnessLeftS inputWitnessRightS

/-- The witness pair really is a full-tail translation pair. -/
theorem inputWitness_fullTail : FullTail inputWitness inputWitnessS :=
  FullTail.cut rfl
    (FullTail.botL (Δ := [Formula.box (Formula.atom 0)]) List.mem_cons_self)
    (FullTail.t List.mem_cons_self
      (FullTail.botL (Δ := []) (List.mem_cons_of_mem (Formula.atom 0)
        (List.mem_cons_of_mem (Formula.box (Formula.atom 0)) List.mem_cons_self))))

/-- **The full-tail variant image is not saturated.**  At the witness cut the
right premise is a `T` node whose explicit tail is the whole left context
`[□p, ⊥]`, so `NoCopy □p` fails. -/
theorem not_sat_inputWitnessS : ¬ Sat inputWitnessS := by
  intro hs
  unfold inputWitnessS at hs
  rw [Sat.eq_10] at hs
  have h2 : NoCopy (Formula.box (Formula.atom 0)) inputWitnessRightS := hs.2.1
  unfold inputWitnessRightS at h2
  rw [NoCopy.eq_6] at h2
  exact h2.1 List.mem_cons_self

/-- The full-tail image fails the corrected `SatCl` invariant as well (since
`SatCl` implies `Sat`, `satCl_sat`). -/
theorem not_satCl_inputWitnessS : ¬ SatCl inputWitnessS :=
  fun h => not_sat_inputWitnessS (satCl_sat inputWitnessS h)

/-- **The naive full-tail saturation transfer is false.**  The identity-tail
translation of `GbMDLSatVariant.der_to_sder` does not preserve saturation:
there is a cumulative derivation whose full-tail variant image fails `Sat`
because a left rule (`T`) copies the cut formula into its explicit tail. -/
theorem fullTail_saturation_false :
    ¬ (∀ {Γ Δ : List Formula} (h : Der true Γ Δ) (t : SDer true Γ Δ),
        FullTail h t → Sat t) := by
  intro H
  exact not_sat_inputWitnessS (H inputWitness inputWitnessS inputWitness_fullTail)

/-- **The full-tail translation does not transfer the corrected `SatCl`
invariant either.**  This is the kernel form of the statement that the input
closure `InputSatCl` cannot be obtained by rebuilding a saturated derivation
from an arbitrary one with the identity tails of `deriv_iff`. -/
theorem fullTail_satCl_false :
    ¬ (∀ {Γ Δ : List Formula} (h : Der true Γ Δ) (t : SDer true Γ Δ),
        FullTail h t → SatCl t) := by
  intro H
  exact not_satCl_inputWitnessS (H inputWitness inputWitnessS inputWitness_fullTail)


end Scripture.Vedic.GbMDLInput

