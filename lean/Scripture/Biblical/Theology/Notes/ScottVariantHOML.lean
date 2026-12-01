import Scripture.Biblical.Theology.Notes.HOMLinHOL
import Scripture.Biblical.Theology.Notes.ModalFilter

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/ScottVariantHOML.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.ScottVariantHOML

open Scripture.Biblical.Theology.Notes.HOMLinHOL
open Scripture.Biblical.Theology.Notes.ModalFilter

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt]

/-! # Scott's variant
## ScottVariantHOML.lean (Figure 12 of [J75])
Verification of Scott's variant of Gödel's ontological argument.  Actualist quantifiers (avoiding
existential import) are used for quantification over entities, otherwise possibilist quantifiers. -/

/-- Signature constant `P` (an `axiom` in the original), now a class field. -/
class D_P where
  /-- Positive property -/
  P : (e → σ) → σ
export D_P (P)
variable [D_P]

/-- Premise `A1` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A1 : Prop where
  A1 (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋
export Premise_A1 (A1)

/-- Premise `A2` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A2 : Prop where
  A2 (φ ψ : e → σ) : ⌊P φ ∧ᵐ □(∀ᴱ y, φ y →ᵐ ψ y) →ᵐ P ψ⌋
export Premise_A2 (A2)

theorem T1 [Premise_A1] [Premise_A2] (φ : e → σ) : ⌊P φ →ᵐ ◇(∃ᴱ x, φ x)⌋ := fun w h =>
  Classical.byContradiction fun hn =>
    (A1 φ w).2 (A2 φ ~ᵐφ w ⟨h, fun v hv y hy hφ _ => hn ⟨v, hv, y, hy, hφ⟩⟩) h

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

/-- Premise `A3` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A3 : Prop where
  A3 : ⌊P G⌋
export Premise_A3 (A3)

theorem Coro [Premise_A1] [Premise_A2] [Premise_A3] : ⌊◇(∃ᴱ x, G x)⌋ := fun w => T1 G w (A3 w)

/-- Premise `A4` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A4 : Prop where
  A4 (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋
export Premise_A4 (A4)

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ □(∀ᴱ y, φ y →ᵐ ψ y))

/-- A property exemplified by a God-like being is positive (a consequence of `A1`). -/
theorem PosOfGod [Premise_A1] {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((A1 ψ w).1 hn) h

theorem T2 [Premise_A1] [Premise_A4] (x : e) : ⌊G x →ᵐ Ess G x⌋ := fun w hG =>
  ⟨hG, fun ψ hψ v hv _y _ hGy => hGy ψ (A4 ψ w (PosOfGod hG hψ) v hv)⟩

/-- Necessary existence -/
def NE (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᴱ x, φ x)

/-- Premise `A5` (an `axiom` in the original), now a hypothesis class. -/
class Premise_A5 : Prop where
  A5 : ⌊P NE⌋
export Premise_A5 (A5)

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊤)⌋"] oops`
--   One model found of cardinality one (consistency check)

theorem T3 [Premise_A1] [Premise_A2] [Premise_A3] [Premise_A4] [Premise_A5] [Premise_Rsymm] : ⌊□(∃ᴱ x, G x)⌋ := by
  have h2 : ⌊(∃ᴱ x, G x) →ᵐ □(∃ᴱ x, G x)⌋ :=          -- from A5, God, NE and T2
    fun _ ⟨x, _, hG⟩ => hG NE (A5 _) G (T2 x _ hG)
  intro w
  have ⟨v, hv, hex⟩ := Coro w                          -- a God-like being is possible
  exact h2 w (h2 v hex w (Rsymm w v hv))               -- only symmetry of `𝗿` is needed

theorem MC [Premise_A1] [Premise_A2] [Premise_A3] [Premise_A4] [Premise_A5] [Premise_Rsymm] (φ : σ) : ⌊φ →ᵐ □φ⌋ := by                   -- modal collapse
  intro w hφ v hv
  have ⟨x, _, hGx⟩ := T3 v w (Rsymm w v hv)
  have ⟨z, hzv, hGz⟩ := T3 w v hv
  exact (T2 x w hGx).2 (fun _ => φ) hφ v hv z hzv hGz

theorem PosProps [Premise_A1] [Premise_A2] : ⌊P (fun _ : e => ⊤ᵐ) ∧ᵐ P (fun x : e => x =ᵐ x)⌋ := fun w =>
  ⟨Classical.byContradiction fun hn =>
     let ⟨_, _, _, _, hx⟩ := T1 _ w ((A1 _ w).1 hn); hx trivial,
   Classical.byContradiction fun hn =>
     let ⟨_, _, _, _, hx⟩ := T1 _ w ((A1 _ w).1 hn); hx rfl⟩

theorem NegProps [Premise_A1] [Premise_A2] : ⌊¬ᵐP (fun _ : e => ⊥ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x ≠ᵐ x)⌋ := fun w =>
  ⟨fun hp => let ⟨_, _, _, _, hx⟩ := T1 _ w hp; hx,
   fun hp => let ⟨_, _, _, _, hx⟩ := T1 _ w hp; hx rfl⟩

theorem UniqueEss1 (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᴱ y, φ y ↔ᵐ ψ y)⌋ :=
  fun _ ⟨⟨hφx, hφ⟩, ⟨hψx, hψ⟩⟩ v hv y hy => ⟨hφ ψ hψx v hv y hy, hψ φ hφx v hv y hy⟩

-- UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋   -- `nitpick[card i=1]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example (φ ψ : e → σ) (x : e) : Prop :=
  ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋
theorem UniqueEss3 (φ : e → σ) (x : e) : ⌊Ess φ x →ᵐ □(∀ᴱ y, φ y →ᵐ y ≡ᵐ x)⌋ :=
  fun _ ⟨_, h⟩ => h (fun z => z ≡ᵐ x) (fun _ hp => hp)

theorem Monotheism [Premise_A1] (x y : e) : ⌊G x ∧ᵐ G y →ᵐ x ≡ᵐ y⌋ :=
  fun _ ⟨hx, hy⟩ Q hQ => hy Q (PosOfGod hx hQ)

/-- Everything true of every actual God-like being at every successor world is positive: by
`Coro` some successor holds an actual God-like being, which has every positive property, and
positivity is necessary (`A4`).  No frame condition is used. -/
theorem Pos [Premise_A1] [Premise_A2] [Premise_A3] [Premise_A4] (χ : e → σ) (w : i) (h : ∀ v, w 𝗿 v → ∀ x, x @ᵐ v → G x v → χ x v) : P χ w :=
  Classical.byContradiction fun hn =>
    let ⟨v, hv, x, hxa, hG⟩ := Coro w
    hG ~ᵐχ (A4 ~ᵐχ w ((A1 χ w).1 hn) v hv) (h v hv x hxa hG)

theorem PisFilter [Premise_A1] [Premise_A2] [Premise_A3] [Premise_A4] [Premise_A5] [Premise_Rsymm] : ⌊Filter P⌋ := fun w =>
  ⟨⟨⟨(PosProps w).1, (NegProps w).1⟩,
    -- the inclusion holds at `w`; `MC` carries it to the successor worlds, then `A2` applies
    fun φ ψ ⟨hφ, hsub⟩ => A2 φ ψ w ⟨hφ, MC (∀ᴱ x, φ x →ᵐ ψ x) w hsub⟩⟩,
   fun φ ψ ⟨hφ, hψ⟩ => Pos _ w (fun v hv _ _ hG => ⟨hG φ (A4 φ w hφ v hv), hG ψ (A4 ψ w hψ v hv)⟩)⟩

theorem PisUFilter [Premise_A1] [Premise_A2] [Premise_A3] [Premise_A4] [Premise_A5] [Premise_Rsymm] : ⌊UFilter P⌋ := fun w =>
  ⟨PisFilter w, fun φ => (Classical.em (P φ w)).imp id (A1 φ w).1⟩

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)


end Scripture.Biblical.Theology.Notes.ScottVariantHOML
