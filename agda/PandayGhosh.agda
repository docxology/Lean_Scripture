{-# OPTIONS --cubical --safe --guardedness #-}
-- Port of the signature theorems of Panday & Ghosh, "Cubical Type Theoretic
-- Navya-Nyāya" (arXiv:2605.12548); one module per paper section, theorem
-- numbers as in the paper.  Status of each theorem: see the module headers.
module PandayGhosh where

import PandayGhosh.Categories   -- Thm 4.1  Categorial soundness           (adapted)
import PandayGhosh.Sambandha    -- Thm 5.1  Compositionality               (ported)
import PandayGhosh.Avacchedaka  -- Thm 6.1  Faithful delimitation          (adapted; false as stated)
import PandayGhosh.Abhava       -- Thm 7.1  Involution, 7.2 Pratiyogin-faithfulness (false as stated; corrected)
import PandayGhosh.Vyapti       -- Thm 8.1  Kevalānvayi-irreducibility     (adapted; false as stated)
import PandayGhosh.Identity     -- Thm 9.1  Coextension-without-identity   (adapted)
import PandayGhosh.Parampara    -- Thm 10.1 No-h-set-collapse              (ported)
import PandayGhosh.Paryapti     -- Thm 11.1 Paryāpti-uniqueness            (false as stated; corrected)
import PandayGhosh.Metatheory   -- Thms 14.1–14.6                          (14.4 refuted; rest not formal)
