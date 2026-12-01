{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), Theorem 7.1 (Involution of abhāva) and
Theorem 7.2 (Pratiyogin-faithfulness).

The paper defines absence as a higher inductive type with three
"constructors".  The third returns an element of the counterpositive P, not of
the absence type, so it is not a constructor and the declaration does not
type-check.  We take the content of its first constructor, `holds`: an absence
of P is a proof that P has no instance (`Abhava P = P → ⊥`).

Theorem 7.1, as stated (double absence ≡ P definitionally): FALSE.
* Absences are propositions, so double absence is one too, while Bool is not;
  hence there is not even a propositional path (`involution-fails`).
* What is definitional in CCHM is the interval's De Morgan involution, which
  acts on *paths*: `sym (sym p) ≡ p` holds by `refl` (`double-sym`).  It does
  not transfer to absence.
* Correct version: for a decidable proposition, double absence is P, by
  univalence, so the path is propositional, not definitional
  (`involution-dec`).  Pointwise over a locus with decidable presence, that is
  the Navya-Nyāya doctrine that the absence of an absence is the positive
  (`double-absence-at`).

Theorem 7.2, as stated (no path between pratiyogins ⇒ no path between their
absences): FALSE for absence types.
* Unit ≢ Bool, but both absence types are empty, so univalence identifies them
  (`pratiyogin-faithfulness-fails`).
* Worse, any two *absent* pratiyogins, encoded as occurrence types, are equal
  (`absent-pratiyogins-coincide`): an absence type cannot remember what is
  absent.
* The paper's path constructor is nonetheless a theorem, with no HIT needed
  (`abhava-respects-equiv`).
* Faithfulness holds when the absence records its pratiyogin as data
  (`pratiyogin-faithful`), as `NavyaNyaya.Padartha.Absence` does: the absence
  of a blue pot and the absence of a cow both hold on the ground and remain
  distinct (`distinct-absences-on-ground`).
-}
module PandayGhosh.Abhava where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Function
open import Cubical.Data.Bool
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
open import NavyaNyaya.Padartha

Abhava : Type → Type
Abhava P = P → ⊥

isPropAbhava : (P : Type) → isProp (Abhava P)
isPropAbhava P = isProp¬ P

¬isPropBool : ¬ isProp Bool
¬isPropBool h = true≢false (h true false)

-- Theorem 7.1 as stated fails.
involution-fails : ¬ Abhava (Abhava Bool) ≡ Bool
involution-fails p = ¬isPropBool (subst isProp p (isPropAbhava _))

-- The definitional involution of CCHM lives on paths.
double-sym : {A : Type} {x y : A} (p : x ≡ y) → sym (sym p) ≡ p
double-sym p = refl

-- Correct version of Theorem 7.1.
involution-dec : (P : Type) → isProp P → Dec P → Abhava (Abhava P) ≡ P
involution-dec P hP d = ua (propBiimpl→Equiv (isPropAbhava _) hP (dne d) (λ p np → np p))
  where
  dne : Dec P → Abhava (Abhava P) → P
  dne (yes p) _   = p
  dne (no np) nnp = ⊥.rec (nnp np)

double-absence-at : {L : Type} (pres : L → Type)
                  → (∀ l → isProp (pres l)) → (∀ l → Dec (pres l))
                  → ∀ l → Abhava (Abhava (pres l)) ≡ pres l
double-absence-at pres hp dec l = involution-dec (pres l) (hp l) (dec l)

------------------------------------------------------------------------
-- Theorem 7.2 as stated fails.

Unit≢Bool : ¬ Unit ≡ Bool
Unit≢Bool p = ¬isPropBool (subst isProp p isPropUnit)

absences-identified : Abhava Unit ≡ Abhava Bool
absences-identified =
  ua (propBiimpl→Equiv (isPropAbhava _) (isPropAbhava _) (λ nu _ → nu tt) (λ nb _ → nb true))

pratiyogin-faithfulness-fails : (¬ Unit ≡ Bool) × (Abhava Unit ≡ Abhava Bool)
pratiyogin-faithfulness-fails = Unit≢Bool , absences-identified

-- Any two absent pratiyogins, as occurrence types, are the same type.
absent-pratiyogins-coincide : {P Q : Type} → Abhava P → Abhava Q → P ≡ Q
absent-pratiyogins-coincide nP nQ =
  ua (propBiimpl→Equiv (λ x → ⊥.rec (nP x)) (λ y → ⊥.rec (nQ y))
                       (λ x → ⊥.rec (nP x)) (λ y → ⊥.rec (nQ y)))

-- The paper's `pratiyogin-faithful` path constructor, as a theorem.
abhava-respects-equiv : {P P' : Type} → P ≃ P' → Abhava P ≡ Abhava P'
abhava-respects-equiv e = cong Abhava (ua e)

------------------------------------------------------------------------
-- Faithful reading: the absence records its pratiyogin as data.

pratiyogin-faithful : {a b : Absence} → ¬ delimitor a ≡ delimitor b → ¬ a ≡ b
pratiyogin-faithful ne p = ne (cong delimitor p)

noBluePot noCow : Absence
noBluePot = absence atyantabhava nilaGhatatvaP samyoga
noCow     = absence atyantabhava gotvaP samyoga

private
  isNila : Label → Bool
  isNila nilaGhatatva = true
  isNila _            = false

distinct-absences-on-ground :
  (holdsAt noBluePot ground ≡ true) × (holdsAt noCow ground ≡ true) × (¬ noBluePot ≡ noCow)
distinct-absences-on-ground =
  refl , refl , pratiyogin-faithful (λ p → true≢false (cong (isNila ∘ label) p))
