/- gate4
id: catuskoti-anatta
tradition: buddhist
debate: "Madhyamaka tetralemma on the self: neither is, is not, both, nor neither holds necessarily, while 'all dhammas are non-self' holds at the conventional standpoint"
claimed_layer: 4
proposer: hand-written for this log
expected: accepted
anchors:
  - shard: dhp
    ref: Dhp 279
    quote: "Sabbe dhammā anattā"
  - ref: "Mūlamadhyamakakārikā 18.6"
    note: not in the pinned corpora (GRETIL unreachable from the build environment)
-/
import Scripture.Buddhist.Catuskoti

namespace Gate4.CatuskotiAnatta

open Scripture.Core.Logic.FDE Scripture.Buddhist.Catuskoti

/-- World 0 is the ultimate standpoint; it sees four standpoints 1–4 at which
"self" takes each corner once (is, is not, both, neither).  World 5 is the
conventional standpoint of Dhp 279, which sees only world 2 (is not). -/
def M : Model 6 where
  R := fun w u => (w.val == 0 && 1 ≤ u.val && u.val ≤ 4) || (w.val == 5 && u.val == 2)
  val := fun w _ => match w.val with
    | 1 => t
    | 2 => f
    | 3 => b
    | 4 => n
    | _ => f

def self : MFm := .atom 0

/-- The self is empty at the ultimate standpoint. -/
theorem self_empty : mev M (.sunya self) 0 = t := by decide

/-- Unfolded through `sunya_iff`: no corner of the tetralemma holds necessarily. -/
theorem no_corner_necessary (c : Koti) : necIs M (mev M self) (ofKoti c) 0 = false :=
  (sunya_iff M self 0).mp self_empty c

/-- Conventionally, *anattā* holds necessarily. -/
theorem anatta_conventional : necIs M (mev M self) f 5 = true := by decide

end Gate4.CatuskotiAnatta
