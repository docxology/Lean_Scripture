/-!
# Layer 4 — Revelation 22:20: the promise as an explicit hypothesis

"Surely I come quickly. Amen. Even so, come, Lord Jesus."

An eschatological promise is, on its own terms, not derivable by the kernel:
no proof of it is available to mechanization, and none should be faked.
Earlier releases carried it as the repository's single tracked `sorry`; the
specification now demands **zero** `sorry`s, so the promise is stated the way
every other premise is — as an explicit **hypothesis** (registered as
**P-BIB-ESCHATON** in `docs/PREMISES.md`).  What the kernel certifies is the
verse's precise logical status and its conditional structure:

* `promise_not_forced`: the claim is **not logically forced** — a frame with
  no return-time refutes its universality.  This is exactly why it must live
  as a premise: a `sorry` would have *pretended* to derive what no derivation
  can reach.
* `promise_consistent`: the claim is **consistent** — a frame with a
  witnessed return satisfies it.  Between the two theorems lies the honest
  logical status: assertible as a premise, and not derivable.
* `come_lord_jesus`: from the promised return, the maranatha invocation
  holds — the response of the verse is answered, conditionally on the
  promise.

Containment:

* the promise is a field of `Promise`, an explicit argument of every theorem;
* every declaration here depends on Lean's foundational three axioms only —
  no `sorryAx`, no registered confessional axiom;
* CI Gate 3 fails the build on any `sorryAx` anywhere in the library, so the
  old escape hatch cannot silently return.

Layer: **L4**.
-/

namespace Scripture.Biblical.Theology.Eschatology

/-- An eschatological frame: a time-structure and a return predicate. -/
structure EschatonFrame where
  Time : Type
  ChristReturns : Time → Prop

/-- *Maranatha*: there is a time at which Christ returns. -/
def Maranatha (F : EschatonFrame) : Prop := ∃ t : F.Time, F.ChristReturns t

/-- The promise as an explicit premise (**P-BIB-ESCHATON**).  Never
kernel-trusted: every theorem below takes it as an argument. -/
structure Promise (F : EschatonFrame) where
  /-- The witnessed content of the promise. -/
  witnessed : Maranatha F

/-- **Revelation 22:20c** — the maranatha response holds *given the promise*.
The verse asserts the return as future fact; the formalization carries it as
an explicit premise and the kernel certifies the conditional, exactly as the
design demands. -/
theorem come_lord_jesus (F : EschatonFrame) (p : Promise F) : Maranatha F :=
  p.witnessed

/-- The promise is **not logically forced**: the universal claim fails on a
frame with an empty time-structure.  A `sorry` would have papered over
precisely this gap. -/
theorem promise_not_forced :
    ¬ ∀ F : EschatonFrame, Maranatha F := by
  intro h
  have hm : Maranatha ⟨PEmpty, fun _ => False⟩ := h _
  obtain ⟨t, _⟩ := hm
  exact PEmpty.elim t

/-- The promise is **consistent**: a one-time frame with an unconditional
return predicate carries a witnessed `Promise`. -/
theorem promise_consistent :
    ∃ F : EschatonFrame, Nonempty (Promise F) :=
  ⟨⟨Unit, fun _ => True⟩, ⟨⟨⟨(), trivial⟩⟩⟩⟩

end Scripture.Biblical.Theology.Eschatology
