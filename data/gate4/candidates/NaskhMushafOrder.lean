/- gate4
id: naskh-mushaf-order
tradition: islamic
debate: "Naskh and chronology: reading the khamr verses in muṣḥaf order instead of revelation order"
claimed_layer: 3
proposer: hand-written for this log
expected: rejected
purpose: "Exercises a false claim. A proposer who orders the rulings by their place in the muṣḥaf (sūras 2, 4, 5, 16) asserts that this agrees with revelation order; the kernel evaluates the claim and finds it false."
anchors:
  - shard: quran
    ref: "Q 16:67"
    quote: "تَتَّخِذُونَ مِنْهُ سَكَرًا وَرِزْقًا حَسَنًا"
  - shard: quran
    ref: "Q 5:90"
    quote: "إِنَّمَا الْخَمْرُ وَالْمَيْسِرُ"
-/

namespace Gate4.NaskhMushaf

inductive Status | permitted | discouraged | restricted | prohibited
  deriving DecidableEq, Repr

/-- `(muṣḥaf position, revelation position, status)`. -/
def khamr : List (Nat × Nat × Status) :=
  [(2, 2, .discouraged), (4, 3, .restricted), (5, 4, .prohibited), (16, 1, .permitted)]

/-- The ruling with the greatest key governs. -/
def latestBy (key : Nat × Nat × Status → Nat) : List (Nat × Nat × Status) → Option Status
  | [] => none
  | r :: rs =>
    let best := rs.foldl (fun acc s => if key acc < key s then s else acc) r
    some best.2.2

/-- Proposed: muṣḥaf order and revelation order yield the same governing ruling. -/
theorem mushaf_order_agrees : latestBy (·.1) khamr = latestBy (·.2.1) khamr := by decide

end Gate4.NaskhMushaf
