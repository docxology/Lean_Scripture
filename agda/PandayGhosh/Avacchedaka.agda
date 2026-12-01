{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), Theorem 6.1 (Faithful delimitation): two
distinct delimitors yield path-distinct relations unless the tradition
identifies them.

Port status: ADAPTED.  As stated, for an arbitrary relation shape R, the
theorem is false.  A shape that depends only on the delimitor's extension
cannot tell coextensive delimitors apart.  The cow-universal (gotva) and
"having a dewlap and the rest" (sāsnādimattva) are distinct delimitors with
one extension, yet they yield equal pratiyogitā types
(`faithful-delimitation-fails`).

What does hold:
* a delimited pratiyogin that *records* its delimitor is faithful: the
  delimitor is recoverable from it (`delimitor-recoverable`,
  `faithful-delimitation`), so the same cow under the two delimitors gives two
  distinct objects (`same-cow-distinct-pratiyogins`);
* a shape that consults the delimitor's name, not only its extension,
  separates the two types (`intensional-shape-faithful`).
-}
module PandayGhosh.Avacchedaka where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary
open import NavyaNyaya.Padartha

Shape : Type₁
Shape = Property → Type

-- A shape is extensional if coextensive delimitors give equal relations.
Extensional : Shape → Type₁
Extensional R = ∀ α β → ext α ≡ ext β → R α ≡ R β

factor-extensional : (F : (Thing → Bool) → Type) → Extensional (F ∘ ext)
factor-extensional F α β p = cong F p

Instances : (Thing → Bool) → Type
Instances e = Σ Thing (λ t → e t ≡ true)

PratiyogitaExt : Shape
PratiyogitaExt = Instances ∘ ext

faithful-delimitation-fails :
  (¬ gotvaP ≡ sasnadimattvaP) × (PratiyogitaExt gotvaP ≡ PratiyogitaExt sasnadimattvaP)
faithful-delimitation-fails =
  coextension-without-identity , factor-extensional Instances gotvaP sasnadimattvaP coextensive

------------------------------------------------------------------------
-- Faithful reading: the delimitor is part of the object.

DelimitedPratiyogin : Type
DelimitedPratiyogin = Σ Property (λ α → Instances (ext α))

delimitor-recoverable : {x y : DelimitedPratiyogin} → x ≡ y → fst x ≡ fst y
delimitor-recoverable = cong fst

faithful-delimitation : (α β : Property) (u : Instances (ext α)) (v : Instances (ext β))
                      → ¬ α ≡ β → ¬ Path DelimitedPratiyogin (α , u) (β , v)
faithful-delimitation α β u v ne p = ne (delimitor-recoverable p)

cowQuaGo cowQuaDewlapped : DelimitedPratiyogin
cowQuaGo        = gotvaP , cow1 , refl
cowQuaDewlapped = sasnadimattvaP , cow1 , refl

same-cow-distinct-pratiyogins : ¬ cowQuaGo ≡ cowQuaDewlapped
same-cow-distinct-pratiyogins =
  faithful-delimitation _ _ _ _ coextension-without-identity

------------------------------------------------------------------------
-- A type-level faithful shape must look at the delimitor's name.

private
  isGotvaL : Label → Type
  isGotvaL gotva = Unit
  isGotvaL _     = ⊥

PratiyogitaInt : Shape
PratiyogitaInt α = Instances (ext α) × isGotvaL (label α)

intensional-shape-faithful : ¬ PratiyogitaInt gotvaP ≡ PratiyogitaInt sasnadimattvaP
intensional-shape-faithful p = snd (transport p ((cow1 , refl) , tt))
