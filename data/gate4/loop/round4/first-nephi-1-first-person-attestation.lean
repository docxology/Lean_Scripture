/- gate4
id: first-nephi-1-first-person-attestation
tradition: christian
debate: The record opens in the first person — I, Nephi, having been born of goodly parents — a witness who identifies himself and writes what he knows; formalized as a length-one attestation chain, the shortest chain the transmission layer admits
claimed_layer: 2
proposer: language-model (fourth iterated round; the proposer sees round 3's verdicts)
expected: accepted
anchors:
- shard: book_of_mormon
  ref: 1 Nephi 1:1
  quote: I, Nephi, having been born of goodly
-/
/-!
# 1 Nephi 1:1 — the first-person attestation

The record opens: "I, Nephi, having been born of goodly parents, therefore I
was taught somewhat in all the learning of my father; and having seen many
afflictions... I make a record".  The formula is the transmission layer's
shortest possible attestation: the witness identifies himself, writes in the
first person, and attests what he knows at first hand.

**Model.** A report carries a chain of attestations — the list of witnesses
between the event and the record.  A first-person report's chain is the
speaker alone: length one, the same shape the isnād layer calls a *ṣaḥīḥ*
chain of one companion, and shorter than any hearsay chain.  The kernel
certifies the length arithmetic and the strictness: any second hand makes the
chain longer than one.
-/

namespace Gate4.LLM.FirstNephi1Attestation

/-- The length of an attestation chain: its witness list's length. -/
def chainLength {C : Type} (witnesses : List C) : Nat := witnesses.length

/-- The first-person report: the speaker is the sole witness of what he writes. -/
structure FirstPerson (C : Type) where
  speaker : C
  witnesses : List C
  self_witnessed : witnesses = [speaker]

/-- **The length-one chain.** A first-person report's attestation chain has
exactly one witness: the speaker. -/
theorem first_person_chain_length {C : Type} (r : FirstPerson C) :
    chainLength r.witnesses = 1 := by
  rw [chainLength, r.self_witnessed]
  rfl

/-- **Strictness.** Any report whose chain carries a second witness is strictly
longer than the first person's: hearsay cannot be a length-one attestation. -/
theorem hearsay_longer {C : Type} (r : FirstPerson C)
    (others : List C) (hne : others ≠ []) :
    chainLength (r.speaker :: others) > chainLength r.witnesses := by
  rw [first_person_chain_length r, chainLength]
  cases others with
  | nil => exact absurd rfl hne
  | cons head tail =>
    have hl : (r.speaker :: head :: tail).length = (head :: tail).length + 1 :=
      List.length_cons (a := r.speaker) (as := head :: tail)
    rw [hl]
    have hl2 : (head :: tail).length = tail.length + 1 :=
      List.length_cons (a := head) (as := tail)
    rw [hl2]
    omega

/-- **The shortest.** No attestation chain is shorter than one: the first-person
report achieves the minimum the layer admits. -/
theorem one_is_minimum {C : Type} (witnesses : List C) (hne : witnesses ≠ []) :
    1 ≤ chainLength witnesses := by
  rw [chainLength]
  cases witnesses with
  | nil => exact absurd rfl hne
  | cons head tail =>
    have hl : (head :: tail).length = tail.length + 1 :=
      List.length_cons (a := head) (as := tail)
    rw [hl]
    omega

end Gate4.LLM.FirstNephi1Attestation
