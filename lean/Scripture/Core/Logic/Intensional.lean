/-!
# Layer 4 — Intensional identity and relational paths outside `Prop`

Lean's `Prop` is proof-irrelevant: any two proofs of the same proposition are
*definitionally* equal.  In particular all proofs of `a = b` coincide (UIP), and
all witnesses that `a` reaches `b` along a relation coincide once that
reachability is stated in `Prop`.  This is the right behaviour for mathematics
and exactly the wrong one for Navya-Nyāya, where *how* two things are
related — through which relation, under which delimitor — is part of the
content (Panday & Ghosh 2026 make this point against extensional
reconstructions and move to cubical type theory).

The repository's response, short of a cubical bridge, is to keep intensional
structure in `Type`:

* `prop_witnesses_collapse` — the collapse, stated and proved;
* `Path` — a `Type`-valued chain of relational steps, whose different routes
  stay different (`routes_distinct`);
* `IdVia` — identity *through a stated delimitor*, a `Type` with as many
  inhabitants as there are distinct grounds for the identification.

Layer: **L4** (logic engine; no premises, no custom axioms).
-/

namespace Scripture.Core.Logic.Intensional

/-- Proof irrelevance: in `Prop`, witnesses carry no information. -/
theorem prop_witnesses_collapse {P : Prop} (h₁ h₂ : P) : h₁ = h₂ := rfl

/-- In particular, all identity proofs coincide (UIP holds for Lean's `Eq`). -/
theorem uip {α : Sort _} {a b : α} (h₁ h₂ : a = b) : h₁ = h₂ := rfl

/-- A `Type`-valued path through a labelled relation. -/
inductive Path {α : Type} (R : α → α → Type) : α → α → Type
  | refl (a : α) : Path R a a
  | step {a b c : α} : R a b → Path R b c → Path R a c

/-- Path length (number of relational steps). -/
def Path.length {α : Type} {R : α → α → Type} : {a b : α} → Path R a b → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ p => p.length + 1

/-- A two-label relation on two points, used to exhibit distinct routes. -/
inductive Two | x | y
  deriving DecidableEq

inductive Rel : Two → Two → Type
  | contact : Rel .x .y     -- e.g. *saṃyoga*
  | inherence : Rel .x .y   -- e.g. *samavāya*

/-- **Routes stay distinct.** Two one-step paths between the same relata, through
different relations, are different objects. -/
theorem routes_distinct :
    (Path.step Rel.contact (Path.refl Two.y)) ≠ (Path.step Rel.inherence (Path.refl Two.y)) := by
  intro h
  injection h
  contradiction

/-- Whereas the `Prop`-level reachability statements are indistinguishable. -/
theorem prop_routes_collapse (h₁ h₂ : Nonempty (Rel .x .y)) : h₁ = h₂ := rfl

/-- Identity *via* a stated ground (delimitor).  Distinct grounds give distinct witnesses. -/
structure IdVia {α : Type} (ground : Type) (a b : α) where
  via : ground
  agree : a = b

/-- Two identifications of `a` with itself under different grounds differ. -/
theorem idVia_distinct {α : Type} (a : α) :
    (⟨true, rfl⟩ : IdVia Bool a a) ≠ ⟨false, rfl⟩ := by
  intro h; cases h

end Scripture.Core.Logic.Intensional
