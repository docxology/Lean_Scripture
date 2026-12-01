/-! # Mechanization of higher-order modal logic (HOML)
## HOMLinHOL.lean (Figure 3 of [J75])
Shallow embedding of higher-order modal logic (HOML) in the classical higher-order logic (HOL)
of Lean 4, utilizing the logic-pluralistic LogiKEy methodology.  Here logic S5 is introduced. -/

/-! The global parameter settings of the Isabelle sources configure the model finder `nitpick`
and the parser; they have no Lean counterpart, as Lean has no model finder. -/
-- nitpick_params[user_axioms,expect=genuine,show_all,format=2,max_genuine=3]
-- declare[[syntax_ambiguity_warning=false]]

/-! Lean's `Prop` is intuitionistic, HOL is classical; classical reasoning is enabled globally. -/
attribute [instance] Classical.propDecidable

/-- Counterpart of Isabelle's `oops` after `nitpick` found a countermodel.  Lean has no model
finder, so such statements are only type-checked, never proved (and never added to the context). -/
macro "countermodel" : tactic => `(tactic| sorry)
/-- Counterpart of Isabelle's `oops` on a statement left genuinely open: neither a proof
nor a countermodel was obtained. -/
macro "openproblem" : tactic => `(tactic| sorry)

/-! Type `i` is associated with possible worlds and type `e` with entities -/
axiom i : Type                       -- Possible worlds
axiom e : Type                       -- Individuals/entities
@[instance] axiom iNonempty : Nonempty i
@[instance] axiom eNonempty : Nonempty e
abbrev σ := i → Prop                 -- World-lifted propositions
abbrev τ := e → σ                    -- Modal properties

/-- Accessibility relation between worlds -/
axiom R : i → i → Prop
@[inherit_doc] infix:60 " 𝗿 " => R

axiom Rrefl  : ∀ x, x 𝗿 x
axiom Rsymm  : ∀ x y, x 𝗿 y → y 𝗿 x
axiom Rtrans : ∀ x y z, x 𝗿 y ∧ y 𝗿 z → x 𝗿 z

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

notation:max "⊥ᵐ" => Mbot
notation:max "⊤ᵐ" => Mtop
prefix:53 "¬ᵐ" => Mneg
infixl:50 " ∧ᵐ " => Mand
infixl:49 " ∨ᵐ " => Mor
infixr:48 " →ᵐ " => Mimp
infixl:47 " ↔ᵐ " => Mequiv
prefix:55 "□" => Mbox
prefix:55 "◇" => Mdia
infix:50 " =ᵐ " => Mprimeq
infix:50 " ≠ᵐ " => Mprimneg
prefix:max "~ᵐ" => Mnegpred
infixl:50 " ⬝ᵐ " => Mconpred

@[simp, grind] def Mexclor (φ ψ : σ) : σ := (φ ∨ᵐ ψ) ∧ᵐ ¬ᵐ(φ ∧ᵐ ψ)
infixl:49 " ∨ᵉ " => Mexclor

/-! Possibilist quantifiers (polymorphic) -/
@[simp, grind] def Mallposs {α} (Φ : α → σ) : σ := fun w => ∀ x, Φ x w
@[simp, grind] def Mexiposs {α} (Φ : α → σ) : σ := fun w => ∃ x, Φ x w

/-! Actualist quantifiers (for individuals/entities) -/
/-- Existence (actuality) of an entity at a world -/
axiom existsAt : e → σ
@[inherit_doc] infix:60 " @ᵐ " => existsAt
@[simp, grind] def Mallact (Φ : e → σ) : σ := fun w => ∀ x, x @ᵐ w → Φ x w
@[simp, grind] def Mexiact (Φ : e → σ) : σ := fun w => ∃ x, x @ᵐ w ∧ Φ x w

open Lean TSyntax.Compat in
macro "∀ᵐ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mallposs xs b
open Lean TSyntax.Compat in
macro "∃ᵐ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mexiposs xs b
open Lean TSyntax.Compat in
macro "∀ᴱ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mallact xs b
open Lean TSyntax.Compat in
macro "∃ᴱ" xs:explicitBinders ", " b:term : term => expandExplicitBinders ``Mexiact xs b

/-! Leibniz equality (polymorphic) -/
@[simp, grind] def Mleibeq {α} (x y : α) : σ := ∀ᵐ (P : α → σ), P x →ᵐ P y
infix:50 " ≡ᵐ " => Mleibeq

/-! Meta-logical predicate for global validity -/
@[simp, grind] def Mvalid (ψ : σ) : Prop := ∀ w, ψ w
notation:max "⌊" ψ "⌋" => Mvalid ψ
