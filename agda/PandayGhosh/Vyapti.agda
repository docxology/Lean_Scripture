{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), §8 (vyāpti) and Theorem 8.1
(Kevalānvayi-irreducibility): "no term inhabits
KevalānvayiVyāpti H S → AnvayaVyatirekiVyāpti H S".

Port status of Theorem 8.1: ADAPTED.
* What the paper's proof proves is incompatibility: a kevalānvayī pervasion
  admits no anvaya-vyatirekī witness (`kevalanvayi-excludes`).
* The function type in the statement is inhabited exactly when the
  kevalānvayī type is empty (`irreducibility-iff`).  So the statement holds
  for every inhabited kevalānvayī vyāpti (`irreducible`) and fails in
  general: with an empty sādhya, the function exists vacuously
  (`paper-statement-fails`).

Finding on §8's encoding: the NoUpādhi component of Vyāpti follows from the
pervasion itself (`noUpadhi-free`), so it adds nothing (`vyapti↔pervasion`).
Reason: if μ makes the sādhya pervade the hetu and U pervades the sādhya, U
pervades the hetu.  Correspondingly, an upādhi exists exactly when the
pervasion fails (`upadhi↔¬pervasion`), and the over-extending hetu
"knowable" (sādhāraṇa) is refuted by an upādhi (`sadharana`).  This is the
tradition's diagnostic reading of upādhi, not an extra condition on a proved
pervasion.
-}
module PandayGhosh.Vyapti where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Data.Bool
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary

module _ {L : Type} where

  -- U pervades V: wherever V occurs, U occurs.
  Pervades : (U V : L → Type) → Type
  Pervades U V = ∀ x → V x → U x

  -- An upādhi: pervades the sādhya but not the hetu.
  Upadhi : (H S : L → Type) → Type₁
  Upadhi H S = Σ (L → Type) (λ U → Pervades U S × (¬ Pervades U H))

  NoUpadhi : (H S : L → Type) → Pervades S H → Type₁
  NoUpadhi H S μ = ¬ Upadhi H S

  Vyapti : (H S : L → Type) → Type₁
  Vyapti H S = Σ (Pervades S H) (NoUpadhi H S)

  noUpadhi-free : (H S : L → Type) (μ : Pervades S H) → NoUpadhi H S μ
  noUpadhi-free H S μ (U , US , ¬UH) = ¬UH (λ x h → US x (μ x h))

  vyapti↔pervasion : (H S : L → Type)
                   → (Vyapti H S → Pervades S H) × (Pervades S H → Vyapti H S)
  vyapti↔pervasion H S = fst , (λ μ → μ , noUpadhi-free H S μ)

  upadhi↔¬pervasion : (H S : L → Type)
                    → (Upadhi H S → ¬ Pervades S H) × (¬ Pervades S H → Upadhi H S)
  upadhi↔¬pervasion H S =
    (λ { (U , US , ¬UH) μ → ¬UH (λ x h → US x (μ x h)) }) ,
    (λ n → S , (λ x s → s) , n)

  KevalanvayiVyapti : (H S : L → Type) → Type₁
  KevalanvayiVyapti H S = Vyapti H S × (¬ Σ L (λ x → ¬ S x))

  AnvayaVyatirekiVyapti : (H S : L → Type) → Type₁
  AnvayaVyatirekiVyapti H S =
    Vyapti H S × Σ L (λ x → H x × S x) × Σ L (λ y → (¬ H y) × (¬ S y))

  kevalanvayi-excludes : (H S : L → Type)
                       → KevalanvayiVyapti H S → ¬ AnvayaVyatirekiVyapti H S
  kevalanvayi-excludes H S (_ , noNeg) (_ , _ , (y , _ , ¬Sy)) = noNeg (y , ¬Sy)

  irreducibility-iff : (H S : L → Type)
    → ((KevalanvayiVyapti H S → AnvayaVyatirekiVyapti H S) → ¬ KevalanvayiVyapti H S)
    × (¬ KevalanvayiVyapti H S → KevalanvayiVyapti H S → AnvayaVyatirekiVyapti H S)
  irreducibility-iff H S =
    (λ f k → kevalanvayi-excludes H S k (f k)) , (λ nk k → ⊥.rec (nk k))

  irreducible : (H S : L → Type) → KevalanvayiVyapti H S
              → ¬ (KevalanvayiVyapti H S → AnvayaVyatirekiVyapti H S)
  irreducible H S k f = fst (irreducibility-iff H S) f k

-- Theorem 8.1 as stated fails: with an empty sādhya the function exists.
Never : Unit → Type
Never _ = ⊥

paper-statement-fails : KevalanvayiVyapti Never Never → AnvayaVyatirekiVyapti Never Never
paper-statement-fails k = ⊥.rec (snd k (tt , λ x → x))

------------------------------------------------------------------------
-- Mountain, kitchen, lake: smoke/fire and the over-extending "knowable".

data Locus : Type where
  mountain kitchen lake : Locus

smoke fire knowable : Locus → Type
smoke mountain = Unit
smoke kitchen  = Unit
smoke lake     = ⊥
fire mountain  = Unit
fire kitchen   = Unit
fire lake      = ⊥
knowable _     = Unit

smoke-fire : Vyapti smoke fire
smoke-fire = snd (vyapti↔pervasion smoke fire) μ
  where
  μ : Pervades fire smoke
  μ mountain s = tt
  μ kitchen  s = tt
  μ lake     s = s

-- The lake is knowable and has no fire: fire itself is an upādhi of "knowable".
sadharana : Upadhi knowable fire × (¬ Vyapti knowable fire)
sadharana = up , λ v → fst (upadhi↔¬pervasion knowable fire) up (fst v)
  where
  up : Upadhi knowable fire
  up = snd (upadhi↔¬pervasion knowable fire) (λ μ → μ lake tt)
