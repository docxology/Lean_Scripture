/-!
# Layer 0 — Certified partial isomorphisms

Cross-edition alignments (versification schemes, psalm numbering, Sefaria
version hierarchies) are partial bijections: some units correspond one-to-one,
others merge, split or are absent.  A `PartialIso α β` packages both directions
with proofs that they invert each other wherever they are defined, so an
alignment can never silently map two source units onto one target unit.

Layer: **L0**.
-/

namespace Scripture.Core.Corpus

/-- A partial bijection between `α` and `β`. -/
structure PartialIso (α β : Type) where
  toFun : α → Option β
  invFun : β → Option α
  left_inv : ∀ a b, toFun a = some b → invFun b = some a
  right_inv : ∀ a b, invFun b = some a → toFun a = some b

namespace PartialIso

variable {α β γ : Type}

/-- Identity alignment. -/
def refl (α : Type) : PartialIso α α where
  toFun := some
  invFun := some
  left_inv := by intro a b h; cases h; rfl
  right_inv := by intro a b h; cases h; rfl

/-- Reverse an alignment. -/
def symm (e : PartialIso α β) : PartialIso β α where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := fun b a h => e.right_inv a b h
  right_inv := fun b a h => e.left_inv a b h

/-- Compose alignments (e.g. Hebrew → Greek → Latin numbering). -/
def trans (e : PartialIso α β) (f : PartialIso β γ) : PartialIso α γ where
  toFun a := (e.toFun a).bind f.toFun
  invFun c := (f.invFun c).bind e.invFun
  left_inv := by
    intro a c h
    cases hb : e.toFun a with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.bind_some] at h
      simp [f.left_inv b c h, e.left_inv a b hb]
  right_inv := by
    intro a c h
    cases hb : f.invFun c with
    | none => simp [hb] at h
    | some b =>
      simp only [hb, Option.bind_some] at h
      simp [e.right_inv a b h, f.right_inv b c hb]

/-- An alignment is injective on its domain of definition. -/
theorem toFun_injective (e : PartialIso α β) {a₁ a₂ : α} {b : β}
    (h₁ : e.toFun a₁ = some b) (h₂ : e.toFun a₂ = some b) : a₁ = a₂ := by
  have := e.left_inv a₁ b h₁
  have := e.left_inv a₂ b h₂
  simp_all

/-- Round trip: aligning forward then back recovers the source unit. -/
theorem roundtrip (e : PartialIso α β) {a : α} {b : β} (h : e.toFun a = some b) :
    (e.toFun a).bind e.invFun = some a := by
  simp [h, e.left_inv a b h]

end PartialIso

/-- Discharges the two inverse obligations of a range-defined alignment
(an `if`-chain over linear arithmetic): split every branch of hypothesis `h`
and of the goal, inject `some`/`Prod.mk`, and close the arithmetic by `omega`. -/
macro "alignment_tac " h:ident : tactic => `(tactic| (
  try dsimp only at $h:ident ⊢
  repeat' (first | split at $h:ident | split)
  all_goals (try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at $h:ident ⊢)
  all_goals omega))

end Scripture.Core.Corpus
