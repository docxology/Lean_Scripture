/- gate4
id: john-1-1-word-with-god
tradition: biblical
debate: 'John 1:1 "the Word was with God, and the Word was God" — identity vs distinction: convertible (modalist), qualitative and indefinite ("a god") construals of the anarthrous predicate θεός'
claimed_layer: 4
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- shard: sblgnt
  ref: John 1:1
  quote: καὶ θεὸς ἦν ὁ λόγος
-/
import Scripture.Biblical.Theology.Trinity

/-!
# John 1:1 — "with God" and "was God" without collapse

*Ἐν ἀρχῇ ἦν ὁ λόγος, καὶ ὁ λόγος ἦν πρὸς τὸν θεόν, καὶ θεὸς ἦν ὁ λόγος.*

Clause 2 ("the Word was *with* God", πρὸς τὸν θεόν) needs two relata; clause 3
("the Word was God", θεὸς ἦν ὁ λόγος) has an anarthrous predicate.  If clause 3
is read as identity with the referent of τὸν θεόν, the two clauses collapse
(`identity_reading_collapse`, a general fact about any irreflexive "with").

The predicate is given three construals:

* **convertible** — "the Word was ὁ θεός", the very one he is with (the modalist
  reading): inconsistent with clause 2;
* **qualitative** — "the Word was θεός", of the divine nature (the patristic and
  Harner-style reading): read through `Scripture.Biblical.Theology.Trinity`, where
  "is God" is the image in the quotient by consubstantiality, it is consistent;
* **indefinite** — "the Word was a god", a second divinity: excluded by the
  library model's monotheism (`one_God`).

`john_1_1` proves that clauses 2 and 3 hold together **iff** the construal is
qualitative, and `divinity_is_not_identity` that the predicate "is God" does not
identify the persons.  As with the Trinity module, this is a model of the grammar,
not a proof of the doctrine.
-/

namespace Gate4.LLM.John11WordWithGod

open Scripture.Biblical.Theology.Trinity

/-- **Collapse.** If "with" is irreflexive and "the Word was God" means identity with
the same God the Word is with, the verse is inconsistent. -/
theorem identity_reading_collapse {α : Type} (With : α → α → Prop) (irrefl : ∀ x, ¬ With x x)
    (logos theos : α) (clause2 : With logos theos) (clause3 : logos = theos) : False := by
  rw [clause3] at clause2
  exact irrefl theos clause2

/-- Construals of the anarthrous predicate θεός in clause 3. -/
inductive Construal
  /-- convertible with ὁ θεός of clause 2 (modalist) -/
  | convertible
  /-- qualitative: of the divine nature -/
  | qualitative
  /-- indefinite: "a god", a second divinity -/
  | indefinite
  deriving DecidableEq, Repr

/-- The Word (ὁ λόγος) is the Son. -/
def logos : Hypostasis := .son

/-- τὸν θεόν, with the article, refers to the Father. -/
def tonTheon : Hypostasis := .father

/-- πρός: being with, facing, another person. -/
def With (a b : Hypostasis) : Prop := a ≠ b

theorem with_irreflexive (a : Hypostasis) : ¬ With a a := fun h => h rfl

/-- Clause 3 under each construal. -/
def clause3 : Construal → Hypostasis → Prop
  | .convertible => fun x => x = tonTheon
  | .qualitative => isGod
  | .indefinite => fun x => ∃ g : Ousia, g ≠ God ∧ Quot.mk Consubstantial x = g

/-- **John 1:1.** Clauses 2 and 3 hold together iff θεός is construed qualitatively. -/
theorem john_1_1 (c : Construal) :
    (With logos tonTheon ∧ clause3 c logos) ↔ c = .qualitative := by
  cases c with
  | convertible =>
    constructor
    · rintro ⟨hw, h3⟩
      exact hw h3
    · intro h; cases h
  | qualitative =>
    constructor
    · intro _; rfl
    · intro _
      exact ⟨(by decide : Hypostasis.son ≠ Hypostasis.father), each_is_God .son⟩
  | indefinite =>
    constructor
    · rintro ⟨_, g, hg, _⟩
      exact hg (one_God g God)
    · intro h; cases h

/-- **No collapse.** Being God does not identify the persons. -/
theorem divinity_is_not_identity : ¬ ∀ a b : Hypostasis, isGod a → isGod b → a = b :=
  fun h => three_persons.1 (h .father .son (each_is_God _) (each_is_God _))

/-- The Word is God, is with God, and is not the one he is with. -/
theorem word_is_god_and_with_god : isGod logos ∧ With logos tonTheon ∧ logos ≠ tonTheon :=
  ⟨each_is_God _, (by decide : Hypostasis.son ≠ Hypostasis.father),
    (by decide : Hypostasis.son ≠ Hypostasis.father)⟩

end Gate4.LLM.John11WordWithGod
