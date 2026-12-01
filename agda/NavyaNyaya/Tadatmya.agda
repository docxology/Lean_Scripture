{-# OPTIONS --cubical --safe --guardedness #-}
{-
Identity (tādātmya) without h-set collapse.

Lean's `Prop` is proof-irrelevant, so every two proofs of an equation are
equal (`Scripture.Core.Logic.Intensional.uip`).  In cubical type theory the
identity type of a *structure* is itself structured: it can have several
distinct elements.

The structure here is the relational frame of mutual absence
(anyonyābhāva) between a pot and a cloth — "the pot is not the cloth" and
"the cloth is not the pot".  The frame is identical with itself in two
different ways: trivially, and by exchanging pot and cloth, which preserves
the relation.  The two identifications are different paths
(`exchange≢refl`), so the self-identity type of the frame is not a
proposition and the type of frames is not a set (`¬isSetRelFrame`).  The
relata themselves still form a set (`isSetRelatum`): identity of individuals
is propositional, identity of relational structures is not.
-}
module NavyaNyaya.Tadatmya where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary

------------------------------------------------------------------------
-- Relata and the mutual-absence relation

data Relatum : Type where
  pot cloth : Relatum

exchange : Relatum → Relatum
exchange pot   = cloth
exchange cloth = pot

exchange-invol : ∀ x → exchange (exchange x) ≡ x
exchange-invol pot   = refl
exchange-invol cloth = refl

exchangeEquiv : Relatum ≃ Relatum
exchangeEquiv = isoToEquiv (iso exchange exchange exchange-invol exchange-invol)

-- anyonyābhāva: x has the mutual absence of y (x is not y).
anyonya : Relatum → Relatum → Bool
anyonya pot   pot   = false
anyonya pot   cloth = true
anyonya cloth pot   = true
anyonya cloth cloth = false

-- Exchanging the relata preserves mutual absence.
exchange-preserves : ∀ x y → anyonya x y ≡ anyonya (exchange x) (exchange y)
exchange-preserves pot   pot   = refl
exchange-preserves pot   cloth = refl
exchange-preserves cloth pot   = refl
exchange-preserves cloth cloth = refl

pot≢cloth : ¬ pot ≡ cloth
pot≢cloth p = true≢false (cong isPot p)
  where
    isPot : Relatum → Bool
    isPot pot   = true
    isPot cloth = false

isSetRelatum : isSet Relatum
isSetRelatum = Discrete→isSet dec
  where
    dec : Discrete Relatum
    dec pot   pot   = yes refl
    dec pot   cloth = no pot≢cloth
    dec cloth pot   = no (λ p → pot≢cloth (sym p))
    dec cloth cloth = yes refl

------------------------------------------------------------------------
-- Relational frames and the two self-identifications

RelFrame : Type₁
RelFrame = Σ[ X ∈ Type ] (X → X → Bool)

mutualAbsence : RelFrame
mutualAbsence = Relatum , anyonya

-- The trivial self-identification.
sameFrame : mutualAbsence ≡ mutualAbsence
sameFrame = refl

-- The exchanging self-identification: univalence on the carrier, and the
-- relation carried along it.
exchangeFrame : mutualAbsence ≡ mutualAbsence
exchangeFrame i = ua exchangeEquiv i
                , ua→2 {e₁ = exchangeEquiv} {e₂ = exchangeEquiv} {C = λ _ → Bool}
                       {f₀ = anyonya} {f₁ = anyonya} exchange-preserves i

-- Transport along the exchanging identification sends the pot to the cloth.
exchange-moves-pot : transport (cong fst exchangeFrame) pot ≡ cloth
exchange-moves-pot = uaβ exchangeEquiv pot

-- The two identifications are different.
exchange≢refl : ¬ exchangeFrame ≡ sameFrame
exchange≢refl q = pot≢cloth (sym (transportRefl pot)
                              ∙∙ cong (λ p → transport (cong fst p) pot) (sym q)
                              ∙∙ exchange-moves-pot)

-- Hence: the self-identity type of the frame is not a proposition ...
¬isPropSelfIdentity : ¬ isProp (mutualAbsence ≡ mutualAbsence)
¬isPropSelfIdentity h = exchange≢refl (h exchangeFrame sameFrame)

-- ... and relational frames do not form a set (no h-set collapse).
¬isSetRelFrame : ¬ isSet RelFrame
¬isSetRelFrame s = ¬isPropSelfIdentity (s mutualAbsence mutualAbsence)
