/-!
# Layer 4 — Revelation 22:20: the one tracked open goal

"Surely I come quickly. Amen. Even so, come, Lord Jesus."

An eschatological promise is, on its own terms, not yet verifiable: no
derivation of it is available to the kernel, and none should be faked.  The
specification therefore admits exactly **one** `sorry` in the repository, here,
as an *unreduced eschatological witness* (registered as **P-BIB-ESCHATON** in
`docs/PREMISES.md`).

Containment:

* the statement is about an `opaque` frame, which the kernel cannot unfold, so
  it is neither provable nor refutable inside Lean;
* CI Gate 3 requires that `sorryAx` occurs in the axiom set of
  `revelation_22_20` and of **no other declaration** — nothing may build on it;
* `lake build` prints a "declaration uses `sorry`" warning for this
  declaration on every build — the open goal is never silent.

Layer: **L4**.
-/

namespace Scripture.Biblical.Theology.Eschatology

/-- An abstract eschatological frame. -/
structure EschatonFrame where
  Time : Type
  ChristReturns : Time → Prop

instance : Inhabited EschatonFrame := ⟨⟨Unit, fun _ => False⟩⟩

/-- The frame of the promise, opaque to the kernel. -/
opaque promiseFrame : EschatonFrame

/-- *Maranatha*: there is a time at which Christ returns. -/
def Maranatha (F : EschatonFrame) : Prop := ∃ t : F.Time, F.ChristReturns t

/-- **The sole permitted `sorry`.** -/
theorem revelation_22_20 : Maranatha promiseFrame := by
  sorry

end Scripture.Biblical.Theology.Eschatology
