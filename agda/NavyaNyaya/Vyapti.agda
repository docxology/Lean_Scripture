{-# OPTIONS --cubical --safe --guardedness #-}
{-
Pervasion (vyāpti) over a finite locus, and two univalent bridges.

Mirror of `lean/Scripture/NavyaNyaya/Vyapti.lean` (same loci, same
occurrence tables, same theorem names in kebab-case), plus what Lean's
proof-irrelevant `Prop` and non-univalent `Type` cannot state:

1. Gaṅgeśa's first definition of pervasion in the Vyāptipañcaka —
   *sādhyābhāvavad-avṛttitvam*, "the reason does not occur in any locus
   that has the absence of the property to be proved" — and the direct
   definition are *equal types* (propositional univalence, `hPropExt`), so a
   pervasion proved in one form is the other form by transport.

2. The inference situation (domain of loci, reason, property to be proved)
   re-encoded as a two-bit row table is *equal* to the Lean encoding as an
   element of `Situation` (univalence, `ua`); the pervasion proof is
   transported along that path rather than re-proved.
-}
module NavyaNyaya.Vyapti where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥ using (⊥)
open import Cubical.Relation.Nullary

------------------------------------------------------------------------
-- Loci and occurrence (as in the Lean module)

data Locus : Type where
  mountain kitchen lake ironBall : Locus

Occ : Type → Type
Occ L = L → Bool

smoke fire water knowable : Occ Locus
smoke mountain = true
smoke kitchen  = true
smoke _        = false
fire mountain  = true
fire kitchen   = true
fire ironBall  = true
fire lake      = false
water lake     = true
water _        = false
knowable _     = true

-- Pervasion of the reason `h` by the property to be proved `s`.
Vyapti : {L : Type} → Occ L → Occ L → Type
Vyapti {L} h s = (l : L) → h l ≡ true → s l ≡ true

-- Pervasion is a mere proposition: proofs of it carry no extra content.
isPropVyapti : {L : Type} (h s : Occ L) → isProp (Vyapti h s)
isPropVyapti h s = isPropΠ2 λ _ _ → isSetBool _ _

-- Lean: `anumana_valid`.
anumana-valid : {L : Type} (h s : Occ L) (paksa : L)
              → Vyapti h s → h paksa ≡ true → s paksa ≡ true
anumana-valid h s paksa v = v paksa

-- Lean: `smoke_pervaded_by_fire`.
smoke-pervaded-by-fire : Vyapti smoke fire
smoke-pervaded-by-fire mountain _ = refl
smoke-pervaded-by-fire kitchen  _ = refl
smoke-pervaded-by-fire lake     p = ⊥.rec (false≢true p)
smoke-pervaded-by-fire ironBall p = ⊥.rec (false≢true p)

-- Lean: `vyapti_asymmetric` (the red-hot iron ball has fire without smoke).
fire-not-pervaded-by-smoke : ¬ Vyapti fire smoke
fire-not-pervaded-by-smoke v = false≢true (v ironBall refl)

-- Lean: `mountain_has_fire`.
mountain-has-fire : fire mountain ≡ true
mountain-has-fire = anumana-valid smoke fire mountain smoke-pervaded-by-fire refl

------------------------------------------------------------------------
-- Decidability over the finite locus

decImp : (a b : Bool) → Dec (a ≡ true → b ≡ true)
decImp false _     = yes λ p → ⊥.rec (false≢true p)
decImp true  true  = yes λ _ → refl
decImp true  false = no λ f → false≢true (f refl)

decVyapti : (h s : Occ Locus) → Dec (Vyapti h s)
decVyapti h s with decImp (h mountain) (s mountain) | decImp (h kitchen) (s kitchen)
                 | decImp (h lake) (s lake) | decImp (h ironBall) (s ironBall)
... | yes a | yes b | yes c | yes d =
  yes λ { mountain → a ; kitchen → b ; lake → c ; ironBall → d }
... | no ¬a | _     | _     | _     = no λ v → ¬a (v mountain)
... | yes _ | no ¬b | _     | _     = no λ v → ¬b (v kitchen)
... | yes _ | yes _ | no ¬c | _     = no λ v → ¬c (v lake)
... | yes _ | yes _ | yes _ | no ¬d = no λ v → ¬d (v ironBall)

------------------------------------------------------------------------
-- Kevalānvayī: negative concomitance is vacuous for a universal sādhya

Vyatireka : {L : Type} → Occ L → Occ L → Type
Vyatireka {L} h s = (l : L) → s l ≡ false → h l ≡ false

Kevalanvayi : {L : Type} → Occ L → Type
Kevalanvayi {L} s = (l : L) → s l ≡ true

-- Lean: `kevalanvayi_vyatireka_vacuous`.
kevalanvayi-vyatireka-vacuous : {L : Type} (s : Occ L) → Kevalanvayi s
                              → (h : Occ L) → Vyatireka h s
kevalanvayi-vyatireka-vacuous s k h l p = ⊥.rec (true≢false (sym (k l) ∙ p))

knowable-kevalanvayi : Kevalanvayi knowable
knowable-kevalanvayi _ = refl

------------------------------------------------------------------------
-- Bridge 1: Gaṅgeśa's definition and the direct definition are equal types

-- The constant absence of `s`, as an occurrence table.
absenceOf : {L : Type} → Occ L → Occ L
absenceOf s l = not (s l)

-- sādhyābhāvavad-avṛttitvam: no occurrence in a locus of the sādhya's absence.
VyaptiGangesa : {L : Type} → Occ L → Occ L → Type
VyaptiGangesa {L} h s = (l : L) → absenceOf s l ≡ true → h l ≡ false

isPropVyaptiGangesa : {L : Type} (h s : Occ L) → isProp (VyaptiGangesa h s)
isPropVyaptiGangesa h s = isPropΠ2 λ _ _ → isSetBool _ _

private
  -- Boolean case analysis behind both directions.
  dir→ : (a b : Bool) → (a ≡ true → b ≡ true) → not b ≡ true → a ≡ false
  dir→ false _     _ _ = refl
  dir→ true  true  _ q = ⊥.rec (false≢true q)
  dir→ true  false f _ = ⊥.rec (false≢true (f refl))

  dir← : (a b : Bool) → (not b ≡ true → a ≡ false) → a ≡ true → b ≡ true
  dir← _     true  _ _ = refl
  dir← false false _ p = ⊥.rec (false≢true p)
  dir← true  false g p = ⊥.rec (true≢false (sym p ∙ g refl))

direct→gangesa : {L : Type} (h s : Occ L) → Vyapti h s → VyaptiGangesa h s
direct→gangesa h s v l = dir→ (h l) (s l) (v l)

gangesa→direct : {L : Type} (h s : Occ L) → VyaptiGangesa h s → Vyapti h s
gangesa→direct h s g l = dir← (h l) (s l) (g l)

-- The two definitions are one type (propositional univalence).
vyapti≡gangesa : {L : Type} (h s : Occ L) → Vyapti h s ≡ VyaptiGangesa h s
vyapti≡gangesa h s = hPropExt (isPropVyapti h s) (isPropVyaptiGangesa h s)
                              (direct→gangesa h s) (gangesa→direct h s)

-- The stock inference in Gaṅgeśa's form, obtained by transport, not re-proof.
smoke-pervaded-by-fire-gangesa : VyaptiGangesa smoke fire
smoke-pervaded-by-fire-gangesa =
  transport (vyapti≡gangesa smoke fire) smoke-pervaded-by-fire

------------------------------------------------------------------------
-- Bridge 2: the same inference situation under a different locus encoding

-- An inference situation: a domain of loci with a reason and a sādhya.
Situation : Type₁
Situation = Σ[ L ∈ Type ] (Occ L × Occ L)

Pervaded : Situation → Type
Pervaded (L , h , s) = Vyapti h s

-- The loci as rows of a two-bit table (the data-file encoding):
-- mountain = 00, kitchen = 01, lake = 10, ironBall = 11.
Row : Type
Row = Bool × Bool

toRow : Locus → Row
toRow mountain = false , false
toRow kitchen  = false , true
toRow lake     = true  , false
toRow ironBall = true  , true

fromRow : Row → Locus
fromRow (false , false) = mountain
fromRow (false , true)  = kitchen
fromRow (true  , false) = lake
fromRow (true  , true)  = ironBall

private
  toFromRow : ∀ r → toRow (fromRow r) ≡ r
  toFromRow (false , false) = refl
  toFromRow (false , true)  = refl
  toFromRow (true  , false) = refl
  toFromRow (true  , true)  = refl

  fromToRow : ∀ l → fromRow (toRow l) ≡ l
  fromToRow mountain = refl
  fromToRow kitchen  = refl
  fromToRow lake     = refl
  fromToRow ironBall = refl

-- Built with the positional constructor so the module is independent of the
-- field names (`rightInv`/`leftInv` in cubical-0.9, `sec`/`ret` on master).
locusIso : Iso Locus Row
locusIso = iso toRow fromRow toFromRow fromToRow

locusEquiv : Locus ≃ Row
locusEquiv = isoToEquiv locusIso

-- The occurrence tables written directly against rows.
smokeRow fireRow : Occ Row
smokeRow (b , _) = not b
fireRow  (b , c) = not b or c

private
  smokeAgrees : (l : Locus) → smoke l ≡ smokeRow (toRow l)
  smokeAgrees mountain = refl
  smokeAgrees kitchen  = refl
  smokeAgrees lake     = refl
  smokeAgrees ironBall = refl

  fireAgrees : (l : Locus) → fire l ≡ fireRow (toRow l)
  fireAgrees mountain = refl
  fireAgrees kitchen  = refl
  fireAgrees lake     = refl
  fireAgrees ironBall = refl

-- The two encodings are one situation: the locus types are identified by
-- univalence, and the tables agree along that identification.
situationPath : Path Situation (Locus , smoke , fire) (Row , smokeRow , fireRow)
situationPath i = ua locusEquiv i
                , ua→ {e = locusEquiv} {B = λ _ → Bool} {f₀ = smoke} {f₁ = smokeRow} smokeAgrees i
                , ua→ {e = locusEquiv} {B = λ _ → Bool} {f₀ = fire} {f₁ = fireRow} fireAgrees i

-- Pervasion for the row encoding, transported from the Lean-style proof.
smoke-pervaded-by-fire-rows : Vyapti smokeRow fireRow
smoke-pervaded-by-fire-rows = subst Pervaded situationPath smoke-pervaded-by-fire

-- The transported proof is a genuine function on rows: the kitchen row.
kitchen-row-has-fire : fireRow (false , true) ≡ true
kitchen-row-has-fire = smoke-pervaded-by-fire-rows (false , true) refl

-- The failure of the converse transports too.
fire-not-pervaded-by-smoke-rows : ¬ Vyapti fireRow smokeRow
fire-not-pervaded-by-smoke-rows =
  subst (λ S → ¬ Vyapti (snd (snd S)) (fst (snd S))) situationPath
        fire-not-pervaded-by-smoke
