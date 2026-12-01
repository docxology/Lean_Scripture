{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), Theorem 10.1 (No-h-set-collapse): an
encoding imposing UIP cannot express paramparā-sambandha of depth ≥ 2.

Port status: PORTED (the collapse) plus a refutation of UIP in CCHM.
* Under UIP (`isSet A`), relations of depth 1 (paths between fixed endpoints)
  coincide (`uip-collapses-depth1`), and so do relations of depth 2 (paths
  between paths) (`uip-collapses-depth2`).  Raghunātha's distinctions between
  alternative mediations are therefore lost.
* CCHM does not impose UIP: the universe has two distinct self-paths of Bool,
  the identity and negation (`notEq≢refl`), so `¬ isSet Type`
  (`¬isSetType`).  The bridge's `NavyaNyaya.Tadatmya.¬isSetRelFrame` gives the
  Navya-Nyāya instance.

Not ported: a *depth-2* distinction that CCHM can actually make, i.e. two
distinct paths between paths.  That needs a type that is not a 1-type, such
as the 2-sphere or a universe of groupoids, and proving such paths distinct is
a substantial result of homotopy theory (π₂(S²) ≅ ℤ).  The paper asserts it
without proof.

Discrepancy: the paper's worked tower `Path Type R₁₂ (…)` is ill-typed, since R₁₂
is a path, not a type.  The intended depth-2 relation is a path in a path type,
which is what `uip-collapses-depth2` quantifies over.
-}
module PandayGhosh.Parampara where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Relation.Nullary

uip-collapses-depth1 : {A : Type} → isSet A → {x y : A} (p q : x ≡ y) → p ≡ q
uip-collapses-depth1 h p q = h _ _ p q

uip-collapses-depth2 : {A : Type} → isSet A → {x y : A} {p q : x ≡ y} (r s : p ≡ q) → r ≡ s
uip-collapses-depth2 h r s = isSet→isGroupoid h _ _ _ _ r s

notEq≢refl : ¬ notEq ≡ refl
notEq≢refl p = true≢false (sym (uaβ notEquiv false)
                          ∙∙ cong (λ q → transport q false) p
                          ∙∙ transportRefl false)

¬isSetType : ¬ isSet Type
¬isSetType h = notEq≢refl (h Bool Bool notEq refl)
