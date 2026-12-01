{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), §11 and Theorem 11.1 (Paryāpti-uniqueness):
an exhaustive distribution of cardinality n over a locus is unique up to
permutation.

Port status: ADAPTED.  The paper's `Exhaustive` asks only that every item be
hit, i.e. surjectivity.  Under that reading the theorem is false: two exhaustive
distributions of three over a two-element locus are not related by any
permutation (`uniqueness-fails`).  One hits `true` twice, the other once.

Correct version: when the distribution is also free of repetition, i.e. an
equivalence Fin n ≃ X, which is what "number as a quality of exactly these
items" requires:
* any two are related by a permutation (`paryapti-unique`);
* the number itself is determined (`paryapti-number`).
-}
module PandayGhosh.Paryapti where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Data.SumFin
open import Cubical.Data.SumFin.Properties using (SumFin≃Fin)
import Cubical.Data.Fin as F
open import Cubical.Data.Fin.Properties using (Fin-inj)
open import Cubical.Relation.Nullary

Exhaustive : {n : ℕ} {X : Type} → (Fin n → X) → Type
Exhaustive {n} {X} w = ∀ x → Σ (Fin n) (λ i → w i ≡ x)

Paryapti : ℕ → Type → Type
Paryapti n X = Σ (Fin n → X) Exhaustive

------------------------------------------------------------------------
-- Theorem 11.1 under the surjective reading fails.

w₁ w₂ : Fin 3 → Bool
w₁ fzero               = true
w₁ (fsuc fzero)        = true
w₁ (fsuc (fsuc fzero)) = false
w₂ fzero               = true
w₂ (fsuc fzero)        = false
w₂ (fsuc (fsuc fzero)) = false

w₁-exhaustive : Exhaustive w₁
w₁-exhaustive true  = fzero , refl
w₁-exhaustive false = fsuc (fsuc fzero) , refl

w₂-exhaustive : Exhaustive w₂
w₂-exhaustive true  = fzero , refl
w₂-exhaustive false = fsuc fzero , refl

private
  only-zero : (j : Fin 3) → w₂ j ≡ true → j ≡ fzero
  only-zero fzero               _ = refl
  only-zero (fsuc fzero)        p = ⊥.rec (true≢false (sym p))
  only-zero (fsuc (fsuc fzero)) p = ⊥.rec (true≢false (sym p))

  isZero : Fin 3 → Type
  isZero fzero    = Bool
  isZero (fsuc _) = ⊥

  zero≢one : ¬ Path (Fin 3) fzero (fsuc fzero)
  zero≢one p = subst isZero p true

uniqueness-fails : ¬ Σ (Fin 3 ≃ Fin 3) (λ σ → ∀ i → w₂ (equivFun σ i) ≡ w₁ i)
uniqueness-fails (σ , h) = zero≢one
  (sym (retEq σ fzero) ∙∙ cong (invEq σ) (σ0 ∙ sym σ1) ∙∙ retEq σ (fsuc fzero))
  where
  σ0 : equivFun σ fzero ≡ fzero
  σ0 = only-zero _ (h fzero)
  σ1 : equivFun σ (fsuc fzero) ≡ fzero
  σ1 = only-zero _ (h (fsuc fzero))

------------------------------------------------------------------------
-- Correct version: exhaustive and non-repeating distributions.

paryapti-unique : {n : ℕ} {X : Type} (w w' : Fin n ≃ X)
                → Σ (Fin n ≃ Fin n) (λ σ → ∀ i → equivFun w' (equivFun σ i) ≡ equivFun w i)
paryapti-unique w w' = compEquiv w (invEquiv w') , λ i → secEq w' (equivFun w i)

paryapti-number : {m n : ℕ} {X : Type} → Fin m ≃ X → Fin n ≃ X → m ≡ n
paryapti-number {m} {n} e e' =
  Fin-inj m n (ua (compEquiv (invEquiv (SumFin≃Fin m))
                  (compEquiv e (compEquiv (invEquiv e') (SumFin≃Fin n)))))

-- Two pots on the floor: twoness as an exhaustive, non-repeating distribution,
-- and any such distribution over these pots has number 2.
data PotOnFloor : Type where
  pot₁ pot₂ : PotOnFloor

twoness : Fin 2 ≃ PotOnFloor
twoness = isoToEquiv (iso to from to-from from-to)
  where
  to : Fin 2 → PotOnFloor
  to fzero        = pot₁
  to (fsuc fzero) = pot₂
  from : PotOnFloor → Fin 2
  from pot₁ = fzero
  from pot₂ = fsuc fzero
  to-from : ∀ p → to (from p) ≡ p
  to-from pot₁ = refl
  to-from pot₂ = refl
  from-to : ∀ i → from (to i) ≡ i
  from-to fzero        = refl
  from-to (fsuc fzero) = refl

floor-number : (m : ℕ) → Fin m ≃ PotOnFloor → m ≡ 2
floor-number m e = paryapti-number e twoness
