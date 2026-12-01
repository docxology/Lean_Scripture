/- gate4
id: gezerah-shavah-ill-typed
tradition: talmudic
debate: "Hillel's gezerah shavah on bemoʿado (Num 9:2 / Num 28:2): the Passover offering overrides the Sabbath"
claimed_layer: 3
proposer: hand-written for this log
expected: rejected
purpose: "Exercises elaboration. The proposer equates a verse locus with the shared word; the statement is ill-typed."
anchors:
  - shard: oshb
    ref: Num.9.2
    quote: "בְּמוֹעֲדוֹ"
  - shard: oshb
    ref: Num.28.2
    quote: "בְּמוֹעֲדוֹ"
  - ref: "Bavli Pesachim 66a; Tosefta Pesachim 4:13"
    note: not in the pinned corpora
-/

namespace Gate4.GezerahShavah

/-- Loci as (book, chapter, verse). -/
def num9_2 : Nat × Nat × Nat := (4, 9, 2)
def num28_2 : Nat × Nat × Nat := (4, 28, 2)

/-- The word both verses share. -/
def sharedWord : String := "בְּמוֹעֲדוֹ"

/-- Proposed: the analogy holds because the locus "is" the shared word. -/
theorem gezerah_shavah : num9_2 = sharedWord := rfl

end Gate4.GezerahShavah
