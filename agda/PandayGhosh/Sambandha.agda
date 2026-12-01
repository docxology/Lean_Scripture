{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), Theorem 5.1 (Compositionality):
substituting an equal token preserves a sambandha.

Port status: PORTED (by transport), for both readings of sambandha:
`Sambandha` (a mode and its witness) and `SambandhaPG`, which also carries the
paper's component `Path Type A B`.

Discrepancy found: that component forces the two relata's types to be equal
(`sambandha-forces-type-path`).  With categories as tags (Theorem 4.1, see
`PandayGhosh.Categories`), a relation between a guṇa-token and a
dravya-token then has no inhabitant at all (`no-cross-category-sambandha`).
But inherence (samavāya) exists precisely to relate a quality to its
substance, so that reading cannot encode inherence.  The witness-only reading
has no such problem (`inherence-across-categories`).
-}
module PandayGhosh.Sambandha where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.List using (List)
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary
open import PandayGhosh.Categories

data Pratyasatti : Type where
  samyoga samavaya svarupa tadatmya : Pratyasatti
  parampara : List Pratyasatti → Pratyasatti

-- What it takes, in each mode, for a to be related to b.
Witness : Type → Type → Type₁
Witness A B = Pratyasatti → A → B → Type

Sambandha : (A B : Type) → Witness A B → A → B → Type
Sambandha A B W a b = Σ Pratyasatti (λ m → W m a b)

SambandhaPG : (A B : Type) → Witness A B → A → B → Type₁
SambandhaPG A B W a b = (A ≡ B) × Sambandha A B W a b

-- Theorem 5.1.
compositionality : {A B : Type} (W : Witness A B) {a a' : A} {b : B}
                 → a ≡ a' → Sambandha A B W a b → Sambandha A B W a' b
compositionality W {b = b} p = subst (λ x → Sambandha _ _ W x b) p

compositionalityPG : {A B : Type} (W : Witness A B) {a a' : A} {b : B}
                   → a ≡ a' → SambandhaPG A B W a b → SambandhaPG A B W a' b
compositionalityPG W {b = b} p = subst (λ x → SambandhaPG _ _ W x b) p

sambandha-forces-type-path : {A B : Type} {W : Witness A B} {a : A} {b : B}
                           → SambandhaPG A B W a b → A ≡ B
sambandha-forces-type-path = fst

-- The same relation between categorised objects.
SambandhaTagged : (X Y : Padartha) → Witness (snd X) (snd Y) → snd X → snd Y → Type₁
SambandhaTagged X Y W a b = (X ≡ Y) × Sambandha (snd X) (snd Y) W a b

no-cross-category-sambandha :
  {A B : Type} {W : Witness A B} {a : A} {b : B}
  → ¬ SambandhaTagged (guna , A) (dravya , B) W a b
no-cross-category-sambandha (p , _) = dravya≢guna (sym (categorial-soundness p))

-- Without the type-path component, a quality inheres in a substance.
data Colour : Type where blue : Colour
data Pot : Type where pot : Pot

inheres : Witness Colour Pot
inheres samavaya blue pot = Unit
inheres _        _    _   = ⊥

inherence-across-categories : Sambandha Colour Pot inheres blue pot
inherence-across-categories = samavaya , tt
