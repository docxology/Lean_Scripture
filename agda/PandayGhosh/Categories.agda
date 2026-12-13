{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh, "Cubical Type Theoretic Navya-Nyāya" (arXiv:2605.12548),
Theorem 4.1 (Categorial soundness): no term inhabits two distinct categorial
universes; there is no path between a dravya and a guṇa.

Port status: ADAPTED.  The statement is a property of an encoding, so it holds
or fails depending on how the categories are represented.

* With categories as *tags* on a carrier, the theorem holds for every carrier
  (`categorial-soundness`, `no-cross-inhabitation`), even for the same carrier
  under two tags (`unit-not-both`).
* The paper's own appendix stub gives every category the same type
  (a set-level universe), so nothing separates them: the two "universes" are
  definitionally one type and the same object inhabits both
  (`stub-identifies`, `stub-cross-inhabitation`).

Our code is written from the paper's statements; no code is copied from it.
-}
module PandayGhosh.Categories where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary

-- The seven Vaiśeṣika categories as tags.
data Cat : Type where
  dravya guna karman samanya visesa samavaya abhava : Cat

private
  isDravya : Cat → Type
  isDravya dravya = Unit
  isDravya _      = ⊥

dravya≢guna : ¬ dravya ≡ guna
dravya≢guna p = subst isDravya p tt

-- A categorized object: a category tag and a carrier type.
Padartha : Type₁
Padartha = Σ Cat (λ _ → Type)

-- Theorem 4.1, tagged reading: a path between objects identifies their categories.
categorial-soundness : {k k' : Cat} {A B : Type}
                     → Path Padartha (k , A) (k' , B) → k ≡ k'
categorial-soundness = cong fst

no-cross-inhabitation : {k k' : Cat} {A B : Type}
                      → ¬ k ≡ k' → ¬ Path Padartha (k , A) (k' , B)
no-cross-inhabitation ne p = ne (categorial-soundness p)

-- Even the very same carrier is not both a substance and a quality.
unit-not-both : ¬ Path Padartha (dravya , Unit) (guna , Unit)
unit-not-both = no-cross-inhabitation dravya≢guna

------------------------------------------------------------------------
-- The untagged reading fails: one set-level universe for every category.

U-set : Type₁
U-set = Σ Type isSet

U-dravya U-guna : Type₁
U-dravya = U-set
U-guna   = U-set

stub-identifies : U-dravya ≡ U-guna
stub-identifies = refl

unitSet : U-set
unitSet = Unit , isSetUnit

-- One and the same object inhabits "both universes".
stub-cross-inhabitation : U-dravya × U-guna
stub-cross-inhabitation = unitSet , unitSet
