{-# OPTIONS --cubical --safe --guardedness #-}
{-
Panday & Ghosh (arXiv:2605.12548), §14, Theorems 14.1–14.6.

* 14.1 Soundness and 14.3 Faithfulness are stated relative to a model theory
  (Ganeri, extended with Bhattacharyya) and an NN proof system that the paper
  does not define.  NOT PORTED: there is no formal statement to port.  The
  "crucial step" of 14.3 is that the NoUpādhi component is constructive, but
  `PandayGhosh.Vyapti.noUpadhi-free` shows that component follows from the
  pervasion alone.
* 14.2 Conservativity, "the encoding adds no axioms": WITNESSED, not proved.
  Every module of this bridge is checked under `--safe` with no postulates
  (`scripts/agda_check.py`).  The paper's own stubs postulate `Locus` and
  `Pervades`.
* 14.4 Distinction-preservation, "every substantive distinction maps to a
  type-inequivalence": FALSE for the bare encoding.  The tradition's own
  example of a substantive distinction, gotva versus sāsnādimattva, is
  identified (`distinction-preservation-fails`).  It is preserved only by
  encodings that keep the delimitor or anugama as data (see
  `PandayGhosh.Avacchedaka.same-cow-distinct-pratiyogins` and
  `PandayGhosh.Identity.coextension-without-identity`).
* 14.5 Decidability is a property of Agda's type checker, and 14.6
  (commentarial conservativity) names no formal doctrine.  NOT PORTED.
-}
module PandayGhosh.Metatheory where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool
open import Cubical.Data.Sigma
open import Cubical.Relation.Nullary
open import NavyaNyaya.Padartha

-- The bare encoding of a universal: the type family of its instances.
encode : Property → Thing → Type
encode α t = ext α t ≡ true

distinction-preservation-fails :
  (¬ gotvaP ≡ sasnadimattvaP) × (encode gotvaP ≡ encode sasnadimattvaP)
distinction-preservation-fails =
  coextension-without-identity , cong fam coextensive
  where
  fam : (Thing → Bool) → Thing → Type
  fam e t = e t ≡ true
