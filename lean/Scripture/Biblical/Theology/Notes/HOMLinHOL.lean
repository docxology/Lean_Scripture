
/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/HOMLinHOL.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.HOMLinHOL


attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

/-! # Mechanization of higher-order modal logic (HOML)
## HOMLinHOL.lean (Figure 3 of [J75])
Shallow embedding of higher-order modal logic (HOML) in the classical higher-order logic (HOL)
of Lean 4, utilizing the logic-pluralistic LogiKEy methodology.  Here logic S5 is introduced. -/

/-! The global parameter settings of the Isabelle sources configure the model finder `nitpick`
and the parser; they have no Lean counterpart, as Lean has no model finder. -/
-- nitpick_params[user_axioms,expect=genuine,show_all,format=2,max_genuine=3]
-- declare[[syntax_ambiguity_warning=false]]

/-! Lean's `Prop` is intuitionistic, HOL is classical; classical reasoning is enabled globally. -/
-- The original's `countermodel`/`openproblem` tactics expand to `sorry`; here such
-- statements are `example … : Prop := statement`: type-checked, never asserted.
/-! Type `i` is associated with possible worlds and type `e` with entities -/
/-- Signature constant `i` (an `axiom` in the original), now a class field. -/
class D_i where
  i : Type                       -- Possible worlds
export D_i (i)
variable [D_i]

/-- Signature constant `e` (an `axiom` in the original), now a class field. -/
class D_e where
  e : Type                       -- Individuals/entities
export D_e (e)
variable [D_e]

-- premise `iNonempty : Nonempty i` is taken as the instance binder `[Nonempty i]` by every theorem whose original uses it

-- premise `eNonempty : Nonempty e` is taken as the instance binder `[Nonempty e]` by every theorem whose original uses it

abbrev σ := i → Prop                 -- World-lifted propositions
abbrev τ := e → σ                    -- Modal properties

/-- Signature constant `R` (an `axiom` in the original), now a class field. -/
class D_R where
  /-- Accessibility relation between worlds -/
  R : i → i → Prop
export D_R (R)
variable [D_R]

@[inherit_doc] scoped infix:60 " 𝗿 " => R

/-- Premise `Rrefl` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Rrefl : Prop where
  Rrefl  : ∀ x, x 𝗿 x
export Premise_Rrefl (Rrefl)

/-- Premise `Rsymm` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Rsymm : Prop where
  Rsymm  : ∀ x y, x 𝗿 y → y 𝗿 x
export Premise_Rsymm (Rsymm)

/-- Premise `Rtrans` (an `axiom` in the original), now a hypothesis class. -/
class Premise_Rtrans : Prop where
  Rtrans : ∀ x y z, x 𝗿 y ∧ y 𝗿 z → x 𝗿 z
export Premise_Rtrans (Rtrans)

/-! Logical connectives (operating on truth-sets) -/
@[simp, grind] def Mbot : σ := fun _ => False
@[simp, grind] def Mtop : σ := fun _ => True
@[simp, grind] def Mneg (φ : σ) : σ := fun w => ¬ φ w
@[simp, grind] def Mand (φ ψ : σ) : σ := fun w => φ w ∧ ψ w
@[simp, grind] def Mor (φ ψ : σ) : σ := fun w => φ w ∨ ψ w
@[simp, grind] def Mimp (φ ψ : σ) : σ := fun w => φ w → ψ w
@[simp, grind] def Mequiv (φ ψ : σ) : σ := fun w => φ w ↔ ψ w
@[simp, grind] def Mbox (φ : σ) : σ := fun w => ∀ v, w 𝗿 v → φ v
@[simp, grind] def Mdia (φ : σ) : σ := fun w => ∃ v, w 𝗿 v ∧ φ v
@[simp, grind] def Mprimeq {α} (x y : α) : σ := fun _ => x = y
@[simp, grind] def Mprimneg {α} (x y : α) : σ := fun _ => x ≠ y
@[simp, grind] def Mnegpred (Φ : τ) : τ := fun x w => ¬ Φ x w
@[simp, grind] def Mconpred (Φ Ψ : τ) : τ := fun x w => Φ x w ∧ Ψ x w

scoped notation:max "⊥ᵐ" => Mbot
scoped notation:max "⊤ᵐ" => Mtop
scoped prefix:53 "¬ᵐ" => Mneg
scoped infixl:50 " ∧ᵐ " => Mand
scoped infixl:49 " ∨ᵐ " => Mor
scoped infixr:48 " →ᵐ " => Mimp
scoped infixl:47 " ↔ᵐ " => Mequiv
scoped prefix:55 "□" => Mbox
scoped prefix:55 "◇" => Mdia
scoped infix:50 " =ᵐ " => Mprimeq
scoped infix:50 " ≠ᵐ " => Mprimneg
scoped prefix:max "~ᵐ" => Mnegpred
scoped infixl:50 " ⬝ᵐ " => Mconpred

@[simp, grind] def Mexclor (φ ψ : σ) : σ := (φ ∨ᵐ ψ) ∧ᵐ ¬ᵐ(φ ∧ᵐ ψ)
scoped infixl:49 " ∨ᵉ " => Mexclor

/-! Possibilist quantifiers (polymorphic) -/
@[simp, grind] def Mallposs {α} (Φ : α → σ) : σ := fun w => ∀ x, Φ x w
@[simp, grind] def Mexiposs {α} (Φ : α → σ) : σ := fun w => ∃ x, Φ x w

/-! Actualist quantifiers (for individuals/entities) -/
/-- Signature constant `existsAt` (an `axiom` in the original), now a class field. -/
class D_existsAt where
  /-- Existence (actuality) of an entity at a world -/
  existsAt : e → σ
export D_existsAt (existsAt)
variable [D_existsAt]

@[inherit_doc] scoped infix:60 " @ᵐ " => existsAt
@[simp, grind] def Mallact (Φ : e → σ) : σ := fun w => ∀ x, x @ᵐ w → Φ x w
@[simp, grind] def Mexiact (Φ : e → σ) : σ := fun w => ∃ x, x @ᵐ w ∧ Φ x w

open Lean TSyntax.Compat in
scoped macro "∀ᵐ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mallposs xs b
open Lean TSyntax.Compat in
scoped macro "∃ᵐ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mexiposs xs b
open Lean TSyntax.Compat in
scoped macro "∀ᴱ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mallact xs b
open Lean TSyntax.Compat in
scoped macro "∃ᴱ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mexiact xs b

/-! Leibniz equality (polymorphic) -/
@[simp, grind] def Mleibeq {α} (x y : α) : σ := ∀ᵐ (P : α → σ), P x →ᵐ P y
scoped infix:50 " ≡ᵐ " => Mleibeq

/-! Meta-logical predicate for global validity -/
@[simp, grind] def Mvalid (ψ : σ) : Prop := ∀ w, ψ w
scoped notation:max "⌊" ψ "⌋" => Mvalid ψ


end Scripture.Biblical.Theology.Notes.HOMLinHOL
