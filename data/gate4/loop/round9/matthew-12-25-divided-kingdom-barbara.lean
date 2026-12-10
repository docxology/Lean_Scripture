/- gate4
id: matthew-12-25-divided-kingdom-barbara
tradition: christian
debate: Matthew 12:25-26 argues that every kingdom divided against itself is laid waste and that Satan's house, being divided, therefore does not stand — a first-figure categorical mood in the passage's own terms; the converse inference from falling to being divided is the mood's invalid inversion, refuted here with an explicit countermodel rather than assumed away
claimed_layer: 4
proposer: language-model (ninth iterated round; the proposer sees rounds 1-8's verdicts — anchors copied from the pinned shard units, the round 1 lesson)
expected: accepted
anchors:
- shard: sblgnt
  ref: Matt 12:25
  quote: Πᾶσα βασιλεία μερισθεῖσα
- shard: sblgnt
  ref: Matt 12:26
  quote: καὶ εἰ ὁ Σατανᾶς τὸν Σατανᾶν ἐκβάλλει
-/
/-!
# Matthew 12:25–26 — the divided kingdom as a first-figure mood

*Πᾶσα βασιλεία μερισθεῖσα καθʼ ἑαυτῆς ἐρημοῦται* — every kingdom divided
against itself is laid waste (12:25).  Then *καὶ εἰ ὁ Σατανᾶς τὸν Σατανᾶν
ἐκβάλλει, ἐφʼ ἑαυτὸν ἐμερίσθη· πῶς οὖν σταθήσεται ἡ βασιλεία αὐτοῦ;* — if Satan
casts out Satan he is divided against himself; how then shall his kingdom stand?
(12:26).

**Model.** The module separates the syllogistic form from the passage's
subject-matter.  `barbara`, `celarent`, `darii` and `ferio` are the four moods of
the first figure over predicates on an arbitrary type: `S ⊆ M` and `M ⊆ P` give
`S ⊆ P`, and so on.  `DividedKingdom` carries the passage's two terms —
`Divided` and `Falls` — with 12:25 as the premise `divided_falls`, and names
Satan's kingdom together with 12:26's assertion that it is divided.

1. **The passage's mood.**  `divided_kingdom_mood` is `barbara` instantiated at
   `Divided`/`Divided`/`Falls`, so the passage's inference is a mood instance
   rather than a bespoke rule.
2. **The conclusion.**  `satans_kingdom_falls` applies the premise to Satan's
   kingdom; `standing_requires_undivided` is the contrapositive used by 12:26's
   rhetorical question — a kingdom that does not fall is not divided.
3. **The inversion is invalid.**  `falls_does_not_imply_divided` refutes the
   converse of the premise over an arbitrary type: a kingdom may fall for
   reasons other than division, exhibited by `Divided := (· = true)` and
   `Falls := True` on `Bool`.  `affirming_consequent_invalid` records the same
   failure at the level of propositions.

Nothing here claims that Satan's kingdom exists, that it is divided in fact, or
that every fall is a division; the frame's premises are 12:25–26's own, and the
module proves both what follows from them and what does not.
-/

namespace Gate4.LLM.Matthew1225DividedKingdomBarbara

/-- **Barbara.**  All `S` are `M`, all `M` are `P`, so all `S` are `P`. -/
theorem barbara {α : Type} {S M P : α → Prop}
    (hSM : ∀ x : α, S x → M x) (hMP : ∀ x : α, M x → P x) :
    ∀ x : α, S x → P x :=
  fun x hs => hMP x (hSM x hs)

/-- **Celarent.**  No `M` is `P`, all `S` are `M`, so no `S` is `P`. -/
theorem celarent {α : Type} {S M P : α → Prop}
    (hMP : ∀ x : α, M x → ¬ P x) (hSM : ∀ x : α, S x → M x) :
    ∀ x : α, S x → ¬ P x :=
  fun x hs hp => hMP x (hSM x hs) hp

/-- **Darii.**  All `S` are `M`, all `M` are `P`, and some `S` exists, so some
`P` exists. -/
theorem darii {α : Type} {S M P : α → Prop}
    (hSM : ∀ x : α, S x → M x) (hMP : ∀ x : α, M x → P x) (w : α) (hw : S w) : P w :=
  hMP w (hSM w hw)

/-- **Ferio.**  No `M` is `P`, some `S` is `M`, so that `S` is not `P`. -/
theorem ferio {α : Type} {S M P : α → Prop}
    (hMP : ∀ x : α, M x → ¬ P x) (hSM : ∀ x : α, S x → M x) (w : α) (hw : S w) : ¬ P w :=
  hMP w (hSM w hw)

/-- The frame of Matt 12:25–26 — the two terms, the premise of 12:25, and the
subject of 12:26. -/
class DividedKingdom (Kingdom : Type) where
  /-- `Divided k` — the kingdom `k` is divided against itself. -/
  Divided : Kingdom → Prop
  /-- `Falls k` — the kingdom `k` is laid waste. -/
  Falls : Kingdom → Prop
  /-- *πᾶσα βασιλεία μερισθεῖσα καθʼ ἑαυτῆς ἐρημοῦται* — a divided kingdom is
  laid waste. -/
  divided_falls : ∀ k : Kingdom, Divided k → Falls k
  /-- Satan's kingdom — the subject of 12:26. -/
  satans_kingdom : Kingdom
  /-- *ἐφʼ ἑαυτὸν ἐμερίσθη* — Satan's kingdom is divided against itself. -/
  satans_kingdom_divided : Divided satans_kingdom

/-- **The passage's mood.**  The inference of 12:25 is Barbara with `Divided` as
both subject and middle term and `Falls` as predicate. -/
theorem divided_kingdom_mood {Kingdom : Type} (frame : DividedKingdom Kingdom)
    (k : Kingdom) (h : frame.Divided k) : frame.Falls k :=
  barbara (S := frame.Divided) (M := frame.Divided) (P := frame.Falls)
    (fun _ hx => hx) frame.divided_falls k h

/-- **Satan's kingdom falls.**  The premise of 12:25 applied to the divided
kingdom of 12:26. -/
theorem satans_kingdom_falls {Kingdom : Type} (frame : DividedKingdom Kingdom) :
    frame.Falls frame.satans_kingdom :=
  frame.divided_falls frame.satans_kingdom frame.satans_kingdom_divided

/-- **Standing requires being undivided.**  The contrapositive behind 12:26's
*πῶς οὖν σταθήσεται ἡ βασιλεία αὐτοῦ;* — a kingdom that does not fall is not a
divided one. -/
theorem standing_requires_undivided {Kingdom : Type} (frame : DividedKingdom Kingdom)
    {k : Kingdom} (h : ¬ frame.Falls k) : ¬ frame.Divided k :=
  fun hd => h (frame.divided_falls k hd)

/-- **The converse of 12:25 is invalid.**  That a kingdom falls does not entail
that it is divided: on `Bool`, take everything to fall and only `true` to be
divided.  The premise `Divided → Falls` holds, the conclusion fails at `false`. -/
theorem falls_does_not_imply_divided :
    ¬ (∀ (K : Type) (Divided Falls : K → Prop),
        (∀ k : K, Divided k → Falls k) → ∀ k : K, Falls k → Divided k) := by
  intro h
  have hc := h Bool (fun b => b = true) (fun _ => True)
    (by intro k hk; trivial) false trivial
  exact absurd hc (by decide)

/-- **Affirming the consequent is invalid.**  A conditional and its consequent
do not yield its antecedent — the propositional skeleton of the refuted
converse. -/
theorem affirming_consequent_invalid :
    ¬ (∀ (D F : Prop), (D → F) → F → D) := by
  intro h
  exact h False True (fun hf => False.elim hf) trivial

end Gate4.LLM.Matthew1225DividedKingdomBarbara
