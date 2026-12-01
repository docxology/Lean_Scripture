{-# OPTIONS --cubical --safe --guardedness #-}
{-
Navya-Nyāya categories, intensional properties and delimited absence:
a Cubical Agda mirror of `lean/Scripture/NavyaNyaya/Padartha.lean`.

The Lean module names each theorem cited below; the Agda statements are the
same propositions over the same finite domain, so the two files can be read
side by side.
-}
module NavyaNyaya.Padartha where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Data.Bool
open import Cubical.Data.Sigma using (_×_ ; _,_ ; fst ; snd)
open import Cubical.Data.Nat using (ℕ ; zero ; suc ; discreteℕ)
open import Cubical.Data.List using (List ; [] ; _∷_ ; length)
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary

------------------------------------------------------------------------
-- The seven categories (padārtha)

data Padartha : Type where
  dravya guna karma samanya visesa samavaya abhava : Padartha

padarthas : List Padartha
padarthas = dravya ∷ guna ∷ karma ∷ samanya ∷ visesa ∷ samavaya ∷ abhava ∷ []

seven-padarthas : length padarthas ≡ 7
seven-padarthas = refl

------------------------------------------------------------------------
-- Decidable equality by a retraction into ℕ (used for every finite sort)

retractDiscrete : {A B : Type} (f : A → B) (g : B → A)
                → (∀ a → g (f a) ≡ a) → Discrete B → Discrete A
retractDiscrete f g r dB x y with dB (f x) (f y)
... | yes p = yes (sym (r x) ∙∙ cong g p ∙∙ r y)
... | no ¬p = no (λ q → ¬p (cong f q))

------------------------------------------------------------------------
-- Things and intensional properties

data Thing : Type where
  cow1 cow2 horse bluePot redPot ground : Thing

-- The intension of a property: its name in the śāstra.
data Label : Type where
  gotva sasnadimattva ghatatva nilaGhatatva : Label

record Property : Type where
  constructor property
  field
    label : Label
    ext   : Thing → Bool
open Property public

isCow : Thing → Bool
isCow cow1 = true
isCow cow2 = true
isCow _    = false

hasDewlap : Thing → Bool
hasDewlap cow1 = true
hasDewlap cow2 = true
hasDewlap _    = false

isPot : Thing → Bool
isPot bluePot = true
isPot redPot  = true
isPot _       = false

isBluePot : Thing → Bool
isBluePot bluePot = true
isBluePot _       = false

gotvaP sasnadimattvaP ghatatvaP nilaGhatatvaP : Property
gotvaP        = property gotva isCow
sasnadimattvaP = property sasnadimattva hasDewlap
ghatatvaP     = property ghatatva isPot
nilaGhatatvaP = property nilaGhatatva isBluePot

-- Lean: `coextension_without_identity`.  The extensions are equal as
-- functions (funExt is a theorem of cubical type theory, not an axiom) ...
coextensive : ext gotvaP ≡ ext sasnadimattvaP
coextensive = funExt λ { cow1 → refl ; cow2 → refl ; horse → refl
                       ; bluePot → refl ; redPot → refl ; ground → refl }

-- ... while the properties themselves are different.
private
  isGotva : Label → Bool
  isGotva gotva = true
  isGotva _     = false

coextension-without-identity : ¬ gotvaP ≡ sasnadimattvaP
coextension-without-identity p = true≢false (cong (isGotva ∘ label) p)

------------------------------------------------------------------------
-- Relations of occurrence and delimited absence (avacchedaka)

data Relation : Type where
  samyoga samavaya : Relation

occurs : Relation → Thing → Thing → Bool
occurs samyoga redPot ground = true      -- a red pot stands on the ground
occurs _       _      _      = false

anyThing : (Thing → Bool) → Bool
anyThing f = f cow1 or f cow2 or f horse or f bluePot or f redPot or f ground

data AbhavaKind : Type where
  pragabhava dhvamsa atyantabhava anyonyabhava : AbhavaKind

-- An absence is individuated by the property delimiting its counterpositive
-- (pratiyogitāvacchedaka) and the delimiting relation.
record Absence : Type where
  constructor absence
  field
    kind      : AbhavaKind
    delimitor : Property
    relation  : Relation
open Absence public

holdsAt : Absence → Thing → Bool
holdsAt a l = not (anyThing λ x → ext (delimitor a) x and occurs (relation a) x l)

-- Lean: `delimitor_matters`.
delimitor-matters :
    (holdsAt (absence atyantabhava ghatatvaP samyoga) ground ≡ false)
  × (holdsAt (absence atyantabhava nilaGhatatvaP samyoga) ground ≡ true)
delimitor-matters = refl , refl

-- Lean: `relation_matters`.
relation-matters : holdsAt (absence atyantabhava ghatatvaP samavaya) ground ≡ true
relation-matters = refl

------------------------------------------------------------------------
-- Absential terms and double absence

data Term : Type where
  pos : Property → Relation → Term
  abs : Term → Term

termHoldsAt : Term → Thing → Bool
termHoldsAt (pos p r) l = anyThing λ x → ext p x and occurs r x l
termHoldsAt (abs t)   l = not (termHoldsAt t l)

-- Lean: `double_absence`.
double-absence : ∀ t l → termHoldsAt (abs (abs t)) l ≡ termHoldsAt t l
double-absence t l = notnot (termHoldsAt t l)

------------------------------------------------------------------------
-- The finite sorts are sets (identity of individuals is a proposition)

private
  thingCode : Thing → ℕ
  thingCode cow1 = 0
  thingCode cow2 = 1
  thingCode horse = 2
  thingCode bluePot = 3
  thingCode redPot = 4
  thingCode ground = 5

  thingDecode : ℕ → Thing
  thingDecode 0 = cow1
  thingDecode 1 = cow2
  thingDecode 2 = horse
  thingDecode 3 = bluePot
  thingDecode 4 = redPot
  thingDecode _ = ground

  thingRetract : ∀ t → thingDecode (thingCode t) ≡ t
  thingRetract cow1 = refl
  thingRetract cow2 = refl
  thingRetract horse = refl
  thingRetract bluePot = refl
  thingRetract redPot = refl
  thingRetract ground = refl

  labelCode : Label → ℕ
  labelCode gotva = 0
  labelCode sasnadimattva = 1
  labelCode ghatatva = 2
  labelCode nilaGhatatva = 3

  labelDecode : ℕ → Label
  labelDecode 0 = gotva
  labelDecode 1 = sasnadimattva
  labelDecode 2 = ghatatva
  labelDecode _ = nilaGhatatva

  labelRetract : ∀ l → labelDecode (labelCode l) ≡ l
  labelRetract gotva = refl
  labelRetract sasnadimattva = refl
  labelRetract ghatatva = refl
  labelRetract nilaGhatatva = refl

  relCode : Relation → Bool
  relCode samyoga = true
  relCode samavaya = false

  relDecode : Bool → Relation
  relDecode true = samyoga
  relDecode false = samavaya

  relRetract : ∀ r → relDecode (relCode r) ≡ r
  relRetract samyoga = refl
  relRetract samavaya = refl

discreteThing : Discrete Thing
discreteThing = retractDiscrete thingCode thingDecode thingRetract discreteℕ

discreteLabel : Discrete Label
discreteLabel = retractDiscrete labelCode labelDecode labelRetract discreteℕ

discreteRelation : Discrete Relation
discreteRelation = retractDiscrete relCode relDecode relRetract _≟_

isSetThing : isSet Thing
isSetThing = Discrete→isSet discreteThing
