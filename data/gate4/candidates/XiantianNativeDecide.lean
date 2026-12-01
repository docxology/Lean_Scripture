/- gate4
id: xiantian-native-decide
tradition: chinese
debate: "Shao Yong's Xiantian (binary) arrangement of the 64 hexagrams and its dyadic reading by Leibniz and Bouvet"
claimed_layer: 1
proposer: hand-written for this log
expected: rejected
purpose: "Exercises compiler trust. The count is true, but native_decide trusts the compiler and leaves an auxiliary axiom; the kernel-only discipline rejects it."
anchors:
  - ref: "Shao Yong, Huangji jingshi; Leibniz, Explication de l'arithmétique binaire (1703)"
    note: not in the pinned corpora (CText unreachable from the build environment)
-/
import Scripture.Chinese.Yijing

namespace Gate4.XiantianCount

open Scripture.Chinese.Yijing

/-- Number of yang (solid) lines in a hexagram. -/
def yang (h : Hex) : Nat := ((List.range 6).filter (line h)).length

/-- Twenty hexagrams have exactly three yang lines (6 choose 3). -/
theorem three_yang : ((List.finRange 64).filter (fun h => yang h == 3)).length = 20 := by
  native_decide

end Gate4.XiantianCount
