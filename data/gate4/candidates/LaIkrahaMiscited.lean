/- gate4
id: la-ikraha-miscited
tradition: islamic
debate: "Whether Q 2:256 ('no compulsion in religion') is abrogated or remains in force: naskh presupposes a conflict within a shared domain"
claimed_layer: 3
proposer: hand-written for this log
expected: rejected
purpose: "Exercises citation integrity. The kernel accepts the proof, but the anchor cites Q 2:255 for words that stand in Q 2:256; the quote check rejects the candidate."
anchors:
  - shard: quran
    ref: "Q 2:255"
    quote: "لَا إِكْرَاهَ فِي الدِّينِ"
-/

namespace Gate4.LaIkraha

/-- Domains a ruling may govern. -/
inductive Domain | belief | conduct | warfare
  deriving DecidableEq, Repr

structure Ruling where
  domains : List Domain
  order : Nat

/-- Abrogation needs a later ruling and an overlapping domain. -/
def abrogates (later earlier : Ruling) : Bool :=
  earlier.order < later.order && earlier.domains.any (later.domains.contains ·)

/-- No abrogation without conflict: disjoint domains block naskh whatever the order. -/
theorem no_naskh_without_overlap (later earlier : Ruling)
    (h : ∀ d ∈ earlier.domains, later.domains.contains d = false) :
    abrogates later earlier = false := by
  have hany : earlier.domains.any (later.domains.contains ·) = false := by
    rw [List.any_eq_false]
    intro d hd hc
    rw [h d hd] at hc
    exact Bool.false_ne_true hc
  unfold abrogates
  rw [hany, Bool.and_false]

end Gate4.LaIkraha
