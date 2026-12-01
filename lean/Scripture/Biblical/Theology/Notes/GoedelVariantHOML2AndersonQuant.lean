import Scripture.Biblical.Theology.Notes.HOMLinHOL
import Scripture.Biblical.Theology.Notes.ModalFilter

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/GoedelVariantHOML2AndersonQuant.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.GoedelVariantHOML2AndersonQuant

open Scripture.Biblical.Theology.Notes.HOMLinHOL
open Scripture.Biblical.Theology.Notes.ModalFilter

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt]

/-! ## GoedelVariantHOML2AndersonQuant.lean
The same as GoedelVariantHOML2, but now for a mixed use of actualist and possibilist quantifiers
for entities; cf. Footnote 20 in [J75]. -/

/-- Signature constant `P` (an `axiom` in the original), now a class field. -/
class D_P where
  /-- Positive property -/
  P : (e → σ) → σ
export D_P (P)
variable [D_P]

/-- Premise `Ax1` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax1 : Prop where
  Ax1 (φ ψ : e → σ) : ⌊P φ ∧ᵐ P ψ →ᵐ P (φ ⬝ᵐ ψ)⌋
export Premise_Ax1 (Ax1)

/-- Premise `Ax2a` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax2a : Prop where
  Ax2a (φ : e → σ) : ⌊P φ ∨ᵉ P ~ᵐφ⌋
export Premise_Ax2a (Ax2a)

/-- Auxiliary reformulation of `Ax2a` (Lean has no `sledgehammer`). -/
theorem Ax2a' [Premise_Ax2a] (φ : e → σ) : ⌊¬ᵐ(P φ) ↔ᵐ P ~ᵐφ⌋ :=
  fun w => ⟨(Ax2a φ w).1.resolve_left, fun hp hq => (Ax2a φ w).2 ⟨hq, hp⟩⟩

/-- God-like -/
def G (x : e) : σ := ∀ᵐ (φ : e → σ), P φ →ᵐ φ x

/-- Necessary property inclusion -/
@[simp, grind] def PInc (φ ψ : e → σ) : σ := □(∀ᵐ (y : e), φ y →ᵐ ψ y)
scoped infixr:48 " ⊃ᴺ " => PInc

/-- `Ess φ x`: φ is an essence of x (modified: φ must be exemplified by x) -/
def Ess (φ : e → σ) (x : e) : σ := φ x ∧ᵐ (∀ᵐ (ψ : e → σ), ψ x →ᵐ (φ ⊃ᴺ ψ))

/-- Premise `Ax2b` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax2b : Prop where
  Ax2b (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋
export Premise_Ax2b (Ax2b)

theorem Ax2b' [Premise_Ax2a] [Premise_Ax2b] (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋ :=
  fun w hn v hv => (Ax2a' φ v).2 (Ax2b ~ᵐφ w ((Ax2a' φ w).1 hn) v hv)

/-- A property exemplified by a God-like being is positive (a consequence of `Ax2a`). -/
theorem PosOfGod [Premise_Ax2a] {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((Ax2a' ψ w).1 hn) h

theorem Th1 [Premise_Ax2a] [Premise_Ax2b] (x : e) : ⌊G x →ᵐ Ess G x⌋ := fun w hG =>
  ⟨hG, fun ψ hψ v hv _y hGy => hGy ψ (Ax2b ψ w (PosOfGod hG hψ) v hv)⟩

/-- Necessary existence -/
def E (x : e) : σ := ∀ᵐ (φ : e → σ), Ess φ x →ᵐ □(∃ᴱ x, φ x)

/-- Premise `Ax3` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax3 : Prop where
  Ax3 : ⌊P E⌋
export Premise_Ax3 (Ax3)

theorem Th2 [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] (x : e) : ⌊G x →ᵐ □(∃ᴱ y, G y)⌋ := fun w hG => hG E (Ax3 w) G (Th1 x w hG)

theorem Th3 [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Rsymm] : ⌊◇(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋ := by
  have h1 : ⌊(∃ᴱ x, G x) →ᵐ □(∃ᴱ y, G y)⌋ := fun _ ⟨x, _, hG⟩ => Th2 x _ hG
  intro w ⟨v, hv, hex⟩
  exact h1 w (h1 v hex w (Rsymm w v hv))               -- only symmetry of `𝗿` is needed

/-- Premise `Ax4` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax4 : Prop where
  Ax4 (φ ψ : e → σ) : ⌊P φ ∧ᵐ (φ ⊃ᴺ ψ) →ᵐ P ψ⌋
export Premise_Ax4 (Ax4)

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)

@[simp, grind] def PosProps (Φ : (e → σ) → σ) : σ := ∀ᵐ φ, Φ φ →ᵐ P φ
@[simp, grind] def ConjOfPropsFrom (φ : e → σ) (Φ : (e → σ) → σ) : σ :=
  □(∀ᵐ z, φ z ↔ᵐ (∀ᵐ ψ, Φ ψ →ᵐ ψ z))
/-- Premise `Ax1Gen` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax1Gen : Prop where
  Ax1Gen (Φ : (e → σ) → σ) (φ : e → σ) :
    ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋
export Premise_Ax1Gen (Ax1Gen)

theorem L [Premise_Ax1Gen] : ⌊P G⌋ := fun w => Ax1Gen P G w ⟨fun _ h => h, fun _ _ _ => Iff.rfl⟩

/-- Possibly there is an actual God-like being.  Here the argument of the actualist and
possibilist variants does not go through: `Ax1Gen` speaks of all beings at the successor worlds,
`Th4` only of the actual ones.  Instead, `Ax4` with `G ⊃ᴺ ~ᵐG`: a possibilist God-like being `y`
at a successor `v` yields, by `Th2`, actual God-like beings at every successor of `v`; symmetry
brings this back to `w`, and `Th2` once more forward to `v`.  This is the Isabelle proof
(`Ax2a Ax4 L Rsymm Th2`); cf. Footnote 25 of [J75].  Reflexivity would serve equally. -/
theorem Th4 [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Ax4] [Premise_Rsymm] : ⌊◇(∃ᴱ x, G x)⌋ := fun w =>
  Classical.byContradiction fun hn =>
    (Ax2a' G w).2 (Ax4 G ~ᵐG w ⟨L w, fun v hv y hg _ =>
      let ⟨x, _, hGx⟩ := Th2 y v hg w (Rsymm w v hv)
      hn ⟨v, hv, Th2 x w hGx v hv⟩⟩) (L w)

theorem Th5 [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Ax4] [Premise_Rsymm] : ⌊□(∃ᴱ x, G x)⌋ := fun w => Th3 w (Th4 w)

theorem MC [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Ax4] [Premise_Rsymm] (φ : σ) : ⌊φ →ᵐ □φ⌋ := by                   -- modal collapse
  intro w hφ v hv
  have ⟨x, _, hGx⟩ := Th5 v w (Rsymm w v hv)
  have ⟨z, _, hGz⟩ := Th5 w v hv
  exact (Th1 x w hGx).2 (fun _ => φ) hφ v hv z hGz

/-- The universal property is positive, from `Ax2a` and `Ax4` alone: were its complement
positive, `Ax4` would make every property positive, against the exclusivity in `Ax2a`. -/
theorem PosTop [Premise_Ax2a] [Premise_Ax4] (w : i) : P (fun _ : e => ⊤ᵐ) w :=
  (Ax2a (fun _ : e => ⊤ᵐ) w).1.elim id fun hB =>
    ((Ax2a (fun _ : e => ⊤ᵐ) w).2 ⟨Ax4 _ _ w ⟨hB, fun _ _ _ _ => trivial⟩, hB⟩).elim

theorem PosProps' [Premise_Ax2a] [Premise_Ax4] : ⌊P (fun _ : e => ⊤ᵐ) ∧ᵐ P (fun x : e => x =ᵐ x)⌋ := fun w =>
  ⟨PosTop w, Ax4 _ _ w ⟨PosTop w, fun _ _ _ _ => rfl⟩⟩

theorem NegProps [Premise_Ax2a] [Premise_Ax4] : ⌊¬ᵐP (fun _ : e => ⊥ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x ≠ᵐ x)⌋ := fun w =>
  ⟨fun hp => (Ax2a _ w).2 ⟨hp, Ax4 _ _ w ⟨hp, fun _ _ _ h => h.elim⟩⟩,
   fun hp => (Ax2a _ w).2 ⟨hp, Ax4 _ _ w ⟨hp, fun _ _ _ h => (h rfl).elim⟩⟩⟩

theorem UniqueEss1 (φ ψ : e → σ) (x : e) : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᵐ y, φ y ↔ᵐ ψ y)⌋ :=
  fun _ ⟨⟨hφx, hφ⟩, ⟨hψx, hψ⟩⟩ v hv y => ⟨hφ ψ hψx v hv y, hψ φ hφx v hv y⟩

-- UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋   -- `nitpick[card i=2]`: countermodel found
-- Nitpick countermodel in the original (`oops`): statement only, not asserted.
example (φ ψ : e → σ) (x : e) : Prop :=
  ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋
theorem UniqueEss3 (φ : e → σ) (x : e) : ⌊Ess φ x →ᵐ □(∀ᵐ y, φ y →ᵐ y ≡ᵐ x)⌋ :=
  fun _ ⟨_, h⟩ => h (fun z => z ≡ᵐ x) (fun _ hp => hp)

theorem Monotheism [Premise_Ax2a] (x y : e) : ⌊G x ∧ᵐ G y →ᵐ x ≡ᵐ y⌋ :=
  fun _ ⟨hx, hy⟩ Q hQ => hy Q (PosOfGod hx hQ)

theorem PisFilter [Premise_Ax1] [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Ax4] [Premise_Rsymm] : ⌊Filter P⌋ := fun w =>
  ⟨⟨⟨(PosProps' w).1, (NegProps w).1⟩,
    -- `φ ⊆ᴱ ψ` is an actualist inclusion, `Ax4` needs a possibilist one; so argue directly:
    -- `MC` carries the inclusion to a successor `v` holding an actual God-like being `x` (`Th4`),
    -- `x` has every positive property, and positivity is necessary (`Ax2b`)
    fun φ ψ ⟨hφ, hsub⟩ => Classical.byContradiction fun hn =>
      let ⟨v, hv, x, hxa, hGx⟩ := Th4 w
      hGx ~ᵐψ (Ax2b ~ᵐψ w ((Ax2a' ψ w).1 hn) v hv)
        (MC (∀ᴱ x, φ x →ᵐ ψ x) w hsub v hv x hxa (hGx φ (Ax2b φ w hφ v hv)))⟩,
   fun φ ψ ⟨hφ, hψ⟩ => Ax1 φ ψ w ⟨hφ, hψ⟩⟩

theorem PisUFilter [Premise_Ax1] [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Ax4] [Premise_Rsymm] : ⌊UFilter P⌋ := fun w =>
  ⟨PisFilter w, fun φ => (Classical.em (P φ w)).imp id (Ax2a' φ w).1⟩

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊥)⌋"] oops`
--   One model found of cardinality one (consistency check)


end Scripture.Biblical.Theology.Notes.GoedelVariantHOML2AndersonQuant
