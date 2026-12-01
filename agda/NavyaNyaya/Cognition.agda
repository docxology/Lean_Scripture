{-# OPTIONS --cubical --safe --guardedness #-}
{-
Qualified cognitions (viśiṣṭa-jñāna) under two encodings, identified by
univalence.

A cognition such as "the ground has a pot (qua pot-ness) by contact" has a
qualificand (viśeṣya: the ground), a qualifier (prakāra: the pot), the
limitor of qualifierhood (prakāratāvacchedaka: pot-ness) and the
qualification relation (saṃsarga: contact).

* `CogR` is a record in the order of the English gloss.
* `CogT` is the relation-first nested layout of the Navya-Nyāya technical
  paraphrase ("the qualifierhood limited by pot-ness, conditioned by contact,
  describing the qualificandness in the ground"): relation, limitor,
  qualifier, qualificand.

The two are equivalent, hence equal as types (`cognitionPath`).  Decidable
equality, proved generically on the nested Σ side, transports to the record
side, and the truth conditions of the two encodings are one function over the
identified type (`truthPath`).
-}
module NavyaNyaya.Cognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary

open import NavyaNyaya.Padartha

-- The property a label names (its intension fixes its extension).
canonical : Label → Property
canonical gotva         = gotvaP
canonical sasnadimattva = sasnadimattvaP
canonical ghatatva      = ghatatvaP
canonical nilaGhatatva  = nilaGhatatvaP

record CogR : Type where
  constructor cognition
  field
    visesya  : Thing      -- qualificand
    prakara  : Thing      -- qualifier
    limitor  : Label      -- prakāratāvacchedaka
    samsarga : Relation   -- qualification relation
open CogR public

CogT : Type
CogT = Σ[ r ∈ Relation ] (Label × Thing × Thing)

toT : CogR → CogT
toT c = samsarga c , limitor c , prakara c , visesya c

toR : CogT → CogR
toR (r , l , q , t) = cognition t q l r

cogIso : Iso CogR CogT
cogIso = iso toT toR (λ _ → refl) (λ _ → refl)

-- Two encodings, one type.
cognitionPath : CogR ≡ CogT
cognitionPath = ua (isoToEquiv cogIso)

-- Decidable equality on the nested side, from generic Σ/× lemmas ...
discreteCogT : Discrete CogT
discreteCogT = discreteΣ discreteRelation λ _ →
               discreteΣ discreteLabel λ _ →
               discreteΣ discreteThing λ _ → discreteThing

-- ... is decidable equality on the record side, by transport.
discreteCogR : Discrete CogR
discreteCogR = transport (cong Discrete (sym cognitionPath)) discreteCogT

-- Truth (pramātva) of a cognition: the qualifier occurs in the qualificand by
-- the stated relation, and the limitor's property holds of the qualifier.
truthR : CogR → Bool
truthR c = occurs (samsarga c) (prakara c) (visesya c)
           and ext (canonical (limitor c)) (prakara c)

truthT : CogT → Bool
truthT (r , l , q , t) = occurs r q t and ext (canonical l) q

-- The two truth definitions are one function over the identified type.
truthPath : PathP (λ i → cognitionPath i → Bool) truthR truthT
truthPath = ua→ {e = isoToEquiv cogIso} {B = λ _ → Bool} {f₀ = truthR} {f₁ = truthT}
                λ _ → refl

-- "The ground has a pot, qua pot-ness, by contact" is true;
-- "... qua blue-pot-ness ..." is false (the pot on the ground is red).
potOnGround bluePotOnGround : CogR
potOnGround     = cognition ground redPot ghatatva samyoga
bluePotOnGround = cognition ground redPot nilaGhatatva samyoga

limitor-matters : (truthR potOnGround ≡ true) × (truthR bluePotOnGround ≡ false)
limitor-matters = refl , refl

-- The same verdicts read off the other encoding through the path.
limitor-matters-T :
    (truthT (transport cognitionPath potOnGround) ≡ true)
  × (truthT (transport cognitionPath bluePotOnGround) ≡ false)
limitor-matters-T = refl , refl
