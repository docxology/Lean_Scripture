{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), §9 and Theorem 9.1
(Coextension-without-identity): coextensive universals need not be
path-equal.

Port status: ADAPTED.  The truth of the theorem depends on what a universal is.
* A bare universal is a family over loci.  Coextension then *does* imply
  identity: univalence plus funext give a path (`coextensive→path`).  So for
  bare families the theorem is false.
* A sāmānya is a family with an anugama component.  If the anugama is a
  proposition (as with the paper's SharedTrait obligation), coextension again
  implies identity (`coextension-collapses`).
* Only when the anugama carries data do coextensive universals stay distinct.
  The paper's own proof needs this assumption without stating it.  An example
  is the cow-universal (gotva) versus "having a dewlap and the rest"
  (sāsnādimattva) over one and the same family (`coextension-without-identity`).

Further finding: the paper's similarity type Sādṛśya A B = (A ≃ B) × ¬(A ≡ B)
is *uninhabitable* in CCHM, since univalence turns the equivalence into a path
(`sadrsya-empty`).  Its upamāna examples (cow and gavaya) therefore cannot be
inhabited as written.

Aikya (path) and abheda (doubly negated path) agree on discrete types
(`abheda→aikya`); in general only aikya → abheda holds (`aikya→abheda`).
-}
module PandayGhosh.Identity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Univalence
open import Cubical.Data.Sigma
open import Cubical.Data.Bool
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary
open import NavyaNyaya.Padartha using (Label ; gotva ; sasnadimattva)

coextensive→path : {L : Type} (P Q : L → Type) → (∀ x → P x ≃ Q x) → P ≡ Q
coextensive→path P Q e = funExt (λ x → ua (e x))

coextension-collapses : {L : Type} (A : (L → Type) → Type) → (∀ P → isProp (A P))
                      → (s t : Σ (L → Type) A) → (∀ x → fst s x ≃ fst t x) → s ≡ t
coextension-collapses A hA s t e = Σ≡Prop hA (coextensive→path (fst s) (fst t) e)

-- A sāmānya whose anugama names the unifying property.
Samanya : Type → Type₁
Samanya L = Σ (L → Type) (λ _ → Label)

private
  isGotva : Label → Bool
  isGotva gotva = true
  isGotva _     = false

coextension-without-identity : {L : Type} (P : L → Type)
  → ¬ Path (Samanya L) (P , gotva) (P , sasnadimattva)
coextension-without-identity P p = true≢false (cong (λ s → isGotva (snd s)) p)

-- Sādṛśya as encoded in the paper is empty.
Sadrsya : Type → Type → Type₁
Sadrsya A B = (A ≃ B) × (¬ A ≡ B)

sadrsya-empty : {A B : Type} → ¬ Sadrsya A B
sadrsya-empty (e , ne) = ne (ua e)

Aikya Abheda : {A : Type} → A → A → Type
Aikya a b  = a ≡ b
Abheda a b = ¬ ¬ (a ≡ b)

aikya→abheda : {A : Type} {a b : A} → Aikya a b → Abheda a b
aikya→abheda p np = np p

abheda→aikya : {A : Type} → Discrete A → {a b : A} → Abheda a b → Aikya a b
abheda→aikya d {a} {b} nnp with d a b
... | yes p = p
... | no np = ⊥.rec (nnp np)
