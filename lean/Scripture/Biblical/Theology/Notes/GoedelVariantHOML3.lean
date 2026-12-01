import Scripture.Biblical.Theology.Notes.HOMLinHOL
import Scripture.Biblical.Theology.Notes.ModalFilter

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/GoedelVariantHOML3.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.GoedelVariantHOML3

open Scripture.Biblical.Theology.Notes.HOMLinHOL
open Scripture.Biblical.Theology.Notes.ModalFilter

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt]

/-! ## GoedelVariantHOML3.lean (Figure 8 of [J75])
After an appropriate modification of the notion of necessary property inclusion in Gödel's 1970
ontological proof, the inconsistency revealed in Figure 6 is avoided, and the argument can be
successfully verified in modal logic S5 (indeed, as shown, only symmetry of the accessibility
relation is actually needed).  Actualist quantifiers (avoiding existential import) are used for
quantification over entities, otherwise possibilist quantifiers are used. -/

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

/-- Necessary property inclusion (modified: φ must be non-empty) -/
@[simp, grind] def PInc (φ ψ : e → σ) : σ :=
  □((φ ≠ᵐ (fun _ : e => ⊥ᵐ)) ∧ᵐ (∀ᴱ y, φ y →ᵐ ψ y))
scoped infixr:48 " ⊃ᴺ " => PInc

/-- `Ess φ x`: φ is an essence of x -/
def Ess (φ : e → σ) (x : e) : σ := ∀ᵐ (ψ : e → σ), ψ x →ᵐ (φ ⊃ᴺ ψ)

/-- Premise `Ax2b` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax2b : Prop where
  Ax2b (φ : e → σ) : ⌊P φ →ᵐ □ P φ⌋
export Premise_Ax2b (Ax2b)

theorem Ax2b' [Premise_Ax2a] [Premise_Ax2b] (φ : e → σ) : ⌊¬ᵐ(P φ) →ᵐ □(¬ᵐ(P φ))⌋ :=
  fun w hn v hv => (Ax2a' φ v).2 (Ax2b ~ᵐφ w ((Ax2a' φ w).1 hn) v hv)

/-- A property exemplified by a God-like being is positive (a consequence of `Ax2a`). -/
theorem PosOfGod [Premise_Ax2a] {x : e} {ψ : e → σ} {w : i} (hG : G x w) (h : ψ x w) : P ψ w :=
  Classical.byContradiction fun hn => hG ~ᵐψ ((Ax2a' ψ w).1 hn) h

theorem Th1 [Premise_Ax2a] [Premise_Ax2b] (x : e) : ⌊G x →ᵐ Ess G x⌋ := by
  intro w hG ψ hψ v hv
  refine ⟨fun heq => ?_, fun y _ hGy => hGy ψ (Ax2b ψ w (PosOfGod hG hψ) v hv)⟩
  rw [heq] at hG; exact hG                             -- `G` is non-empty since `G x` holds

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
--   Two models found of cardinality one (consistency check)

@[simp, grind] def PosProps (Φ : (e → σ) → σ) : σ := ∀ᵐ φ, Φ φ →ᵐ P φ
@[simp, grind] def ConjOfPropsFrom (φ : e → σ) (Φ : (e → σ) → σ) : σ :=
  □(∀ᴱ z, φ z ↔ᵐ (∀ᵐ ψ, Φ ψ →ᵐ ψ z))
/-- Premise `Ax1Gen` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Ax1Gen : Prop where
  Ax1Gen (Φ : (e → σ) → σ) (φ : e → σ) :
    ⌊(PosProps Φ ∧ᵐ ConjOfPropsFrom φ Φ) →ᵐ P φ⌋
export Premise_Ax1Gen (Ax1Gen)

theorem L [Premise_Ax1Gen] : ⌊P G⌋ := fun w => Ax1Gen P G w ⟨fun _ h => h, fun _ _ _ _ => Iff.rfl⟩

/-- The AFP sources leave `Th4` unreplayed (`oops`, then a postulate), although Vampire,
Zipperposition, Leo-II and Leo-III report proofs from `Ax2a`, `L` and `Ax1Gen`.  Here is one.
If no God-like being were possible, `Ax1Gen` would make the empty property positive, as the
conjunction of the positive properties `{G}`; it also makes the universal property positive,
as the conjunction of `∅`; and the two together contradict the exclusivity in `Ax2a`.  Only
`Ax1Gen` and `Ax2a` are used, and no frame condition: the theorem holds in logic K. -/
theorem Th4 [Premise_Ax1Gen] [Premise_Ax2a] : ⌊◇(∃ᴱ x, G x)⌋ := fun w =>
  Classical.byContradiction fun hn =>
    have hbot : P (fun _ : e => ⊥ᵐ) w :=
      Ax1Gen (fun ψ => ψ =ᵐ G) (fun _ => ⊥ᵐ) w
        ⟨fun ψ hψ => by simp only [Mprimeq] at hψ; subst hψ; exact L w,
         fun v hv z hz => ⟨fun h => h.elim, fun h => hn ⟨v, hv, z, hz, h G rfl⟩⟩⟩
    have htop : P (fun _ : e => ⊤ᵐ) w :=
      Ax1Gen (fun _ => ⊥ᵐ) (fun _ => ⊤ᵐ) w
        ⟨fun _ h => h.elim, fun _ _ _ _ => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
    have heq : (~ᵐ(fun _ : e => ⊥ᵐ)) = (fun _ : e => ⊤ᵐ) := by funext x v; simp
    (Ax2a (fun _ => ⊥ᵐ) w).2 ⟨hbot, heq ▸ htop⟩

theorem Th5 [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Rsymm] : ⌊□(∃ᴱ x, G x)⌋ := fun w => Th3 w (Th4 w)

theorem MC [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Rsymm] (φ : σ) : ⌊φ →ᵐ □φ⌋ := by                   -- modal collapse
  intro w hφ v hv
  have ⟨x, _, hGx⟩ := Th5 v w (Rsymm w v hv)
  have ⟨z, hzv, hGz⟩ := Th5 w v hv
  exact (Th1 x w hGx) (fun _ => φ) hφ v hv |>.2 z hzv hGz

/-- `G` is not the empty property: by `Th4` it is exemplified at some successor of `w`. -/
theorem GNonempty [Premise_Ax1Gen] [Premise_Ax2a] (w : i) : G ≠ (fun _ : e => ⊥ᵐ) := fun h =>
  let ⟨_, _, _, _, hG⟩ := Th4 w; (h ▸ hG : ⊥ᵐ _)

/-- `Ax4` applied to `G`: everything true of every actual God-like being at every successor
world is positive.  Uses `L`, `Th4` and `Ax4`, hence `Ax1Gen`, `Ax2a`, `Ax4`; no frame condition. -/
theorem PosIncl [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax4] (χ : e → σ) (w : i) (h : ∀ v, w 𝗿 v → ∀ x, x @ᵐ v → G x v → χ x v) : P χ w :=
  Ax4 G χ w ⟨L w, fun v hv => ⟨GNonempty w, h v hv⟩⟩

theorem PosProps' [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax4] : ⌊P (fun _ : e => ⊤ᵐ) ∧ᵐ P (fun x : e => x =ᵐ x)⌋ := fun w =>
  ⟨PosIncl _ w (fun _ _ _ _ _ => trivial), PosIncl _ w (fun _ _ _ _ _ => rfl)⟩

theorem NegProps [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax4] : ⌊¬ᵐP (fun _ : e => ⊥ᵐ) ∧ᵐ ¬ᵐP (fun x : e => x ≠ᵐ x)⌋ := fun w =>
  ⟨fun hB => (Ax2a _ w).2 ⟨hB, (show (~ᵐ(fun _ : e => ⊥ᵐ)) = (fun _ : e => ⊤ᵐ) by
      funext x v; simp) ▸ (PosProps' w).1⟩,
   fun hN => (Ax2a _ w).2 ⟨hN, (show (~ᵐ(fun x : e => x ≠ᵐ x)) = (fun _ : e => ⊤ᵐ) by
      funext x v; simp) ▸ (PosProps' w).1⟩⟩

-- UniqueEss1 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᴱ y, φ y ↔ᵐ ψ y)⌋      -- Unclear, open question
-- Left open in the original (`oops`): statement only, not asserted.
example (φ ψ : e → σ) (x : e) : Prop :=
  ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(∀ᴱ y, φ y ↔ᵐ ψ y)⌋
-- UniqueEss2 : ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋                -- Unclear, open question
-- Left open in the original (`oops`): statement only, not asserted.
example (φ ψ : e → σ) (x : e) : Prop :=
  ⌊Ess φ x ∧ᵐ Ess ψ x →ᵐ □(φ ≡ᵐ ψ)⌋
theorem UniqueEss3 (φ : e → σ) (x : e) : ⌊Ess φ x →ᵐ □(∀ᴱ y, φ y →ᵐ y ≡ᵐ x)⌋ :=
  fun _ h v hv => (h (fun z => z ≡ᵐ x) (fun _ hp => hp) v hv).2

theorem Monotheism [Premise_Ax2a] (x y : e) : ⌊G x ∧ᵐ G y →ᵐ x ≡ᵐ y⌋ :=
  fun _ ⟨hx, hy⟩ Q hQ => hy Q (PosOfGod hx hQ)

theorem PisFilter [Premise_Ax1] [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Ax4] [Premise_Rsymm] : ⌊Filter P⌋ := fun w =>
  ⟨⟨⟨(PosProps' w).1, (NegProps w).1⟩,
    -- the inclusion holds at `w`; `MC` carries it to the successor worlds, then `Ax4` applies
    fun φ ψ ⟨hφ, hsub⟩ => Ax4 φ ψ w ⟨hφ, fun v hv =>
      ⟨fun h => (NegProps w).1 (h ▸ hφ), MC (∀ᴱ x, φ x →ᵐ ψ x) w hsub v hv⟩⟩⟩,
   fun φ ψ ⟨hφ, hψ⟩ => Ax1 φ ψ w ⟨hφ, hψ⟩⟩

theorem PisUFilter [Premise_Ax1] [Premise_Ax1Gen] [Premise_Ax2a] [Premise_Ax2b] [Premise_Ax3] [Premise_Ax4] [Premise_Rsymm] : ⌊UFilter P⌋ := fun w =>
  ⟨PisFilter w, fun φ => (Classical.em (P φ w)).imp id (Ax2a' φ w).1⟩

-- `lemma True nitpick[satisfy,card=1,eval="⌊P (λx.⊤)⌋"] oops`
--   One model found of cardinality one (consistency check)


end Scripture.Biblical.Theology.Notes.GoedelVariantHOML3
