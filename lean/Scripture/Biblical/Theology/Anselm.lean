/-!
# Layer 4 — Anselm's *Proslogion* II with definite descriptions

Oppenheimer and Zalta reconstruct *Proslogion* II in a free logic with definite
descriptions [@oppenheimer2011simplification].  Their language has a domain of
objects over which the quantifiers range — existent or not — with a predicate
`E` ("exists"), `C` ("is conceivable") and a relation `G` ("is greater than").
"That than which none greater can be conceived" is the description

  `g := ιx φ(x)`,  where  `φ(x) := C x ∧ ¬ ∃ y, G y x ∧ C y`.

The semantics of descriptions is made explicit here:

* `g` **denotes** `d` when `φ d` holds and `d` is the only `φ`-object;
* an atomic formula containing `g` is **true** only if `g` denotes and the
  formula holds of its denotation; otherwise it is false (the free-logic
  convention for empty terms).

Their three non-logical premises are, by content:

* **(P1)** there is a conceivable thing than which none greater is conceivable:
  `∃ x, φ x`;
* **(P2)** if `g` does not exist, something greater than `g` is conceivable:
  `¬ E!g → ∃ y, G y g ∧ C y`;
* **(P3)** "greater than" is connected, which secures uniqueness for the
  description.

The computationally discovered simplification: **(P2) alone** yields `E!g`
(`exists_from_P2_alone`).  The reason is the description semantics.  If `g`
did not denote, the atomic formula `G y g` in the consequent of (P2) would be
false, so (P2) would be violated; hence (P2) forces `g` to denote, which already
gives (P1) and uniqueness (`P2_implies_P1`, `P2_implies_denotes`).

The other premises, by contrast, do not carry the conclusion:

* (P1) and (P3) without (P2) have a model in which `g` denotes and does not exist
  (`P1_P3_without_P2`);
* (P2) read *de re* — "every `φ`-thing that does not exist has a greater
  conceivable thing" — no longer forces denotation and has a model with nothing
  at all of the relevant kind (`P2_de_re_insufficient`).

So the one-premise argument is valid, and its whole weight rests on the
description's semantics in (P2).  That is what the premise ledger records: every
theorem below takes its premises as hypotheses, and no axiom is added.

Layer: **L4**.
-/

namespace Scripture.Biblical.Theology.Anselm

variable {D : Type} (C E : D → Prop) (G : D → D → Prop)

/-- `φ x`: `x` is conceivable and nothing greater than `x` is conceivable. -/
def φ (x : D) : Prop := C x ∧ ¬ ∃ y, G y x ∧ C y

/-- The description `ιx φ x` denotes `d`. -/
def Denotes (d : D) : Prop := φ C G d ∧ ∀ y, φ C G y → y = d

/-- `E! g`: the description denotes an existent. -/
def ExistsG : Prop := ∃ d, Denotes C G d ∧ E d

/-- The atomic formula `G y g` (false when `g` is empty). -/
def GreaterThanG (y : D) : Prop := ∃ d, Denotes C G d ∧ G y d

/-- (P1). -/
def P1 : Prop := ∃ x, φ C G x

/-- (P2), with the description read by its semantics. -/
def P2 : Prop := ¬ ExistsG C E G → ∃ y, GreaterThanG C G y ∧ C y

/-- (P3): connectedness of "greater than". -/
def P3 : Prop := ∀ x y : D, G x y ∨ G y x ∨ x = y

/-- (P2) forces the description to denote. -/
theorem P2_implies_denotes (h2 : P2 C E G) : ∃ d, Denotes C G d := by
  by_cases hE : ExistsG C E G
  · obtain ⟨d, hd, _⟩ := hE
    exact ⟨d, hd⟩
  · obtain ⟨_, ⟨d, hd, _⟩, _⟩ := h2 hE
    exact ⟨d, hd⟩

/-- Hence (P2) already contains (P1). -/
theorem P2_implies_P1 (h2 : P2 C E G) : P1 C G := by
  obtain ⟨d, hd⟩ := P2_implies_denotes C E G h2
  exact ⟨d, hd.1⟩

/-- **The one-premise argument**: (P2) alone yields that that than which none
greater can be conceived exists. -/
theorem exists_from_P2_alone (h2 : P2 C E G) : ExistsG C E G := by
  by_cases hE : ExistsG C E G
  · exact hE
  · obtain ⟨y, ⟨d, hd, hyd⟩, hy⟩ := h2 hE
    exact absurd ⟨y, hyd, hy⟩ hd.1.2

/-- The three-premise argument, as a corollary. -/
theorem exists_from_three (_ : P1 C G) (h2 : P2 C E G) (_ : P3 G) : ExistsG C E G :=
  exists_from_P2_alone C E G h2

/-- (P1) with (P3) does not give the conclusion: one conceivable, non-existent
object, nothing greater. -/
theorem P1_P3_without_P2 :
    ∃ (C E : Unit → Prop) (G : Unit → Unit → Prop),
      P1 C G ∧ P3 G ∧ (∃ d, Denotes C G d) ∧ ¬ ExistsG C E G := by
  refine ⟨fun _ => True, fun _ => False, fun _ _ => False, ⟨(), trivial, ?_⟩, ?_, ⟨(), ⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨_, h, _⟩; exact h
  · intro x y; exact Or.inr (Or.inr rfl)
  · rintro ⟨_, h, _⟩; exact h
  · intro y _; rfl
  · rintro ⟨_, _, h⟩; exact h

/-- The premises are jointly satisfiable: a model where the description denotes
an existent. -/
theorem premises_consistent :
    ∃ (C E : Unit → Prop) (G : Unit → Unit → Prop), P1 C G ∧ P2 C E G ∧ P3 G := by
  refine ⟨fun _ => True, fun _ => True, fun _ _ => False, ⟨(), trivial, ?_⟩, ?_, ?_⟩
  · rintro ⟨_, h, _⟩; exact h
  · intro hE
    exact absurd ⟨(), ⟨⟨trivial, fun ⟨_, h, _⟩ => h⟩, fun _ _ => rfl⟩, trivial⟩ hE
  · intro x y; exact Or.inr (Or.inr rfl)

/-- (P2) read *de re*: every non-existent `φ`-thing has a greater conceivable
thing. -/
def P2deRe : Prop := ∀ x, φ C G x → ¬ E x → ∃ y, G y x ∧ C y

/-- Read *de re*, (P2) is satisfied by a model with nothing conceivable at all:
no denotation, no existence.  The simplification depends on the description. -/
theorem P2_de_re_insufficient :
    ∃ (C E : Unit → Prop) (G : Unit → Unit → Prop), P2deRe C E G ∧ ¬ ExistsG C E G := by
  refine ⟨fun _ => False, fun _ => False, fun _ _ => False, ?_, ?_⟩
  · intro x hx; exact absurd hx.1 id
  · rintro ⟨_, _, h⟩; exact h

/-- On the other hand, *de re* (P2) together with (P1) does give existence: the
uniqueness premise (P3) plays no role in either reading. -/
theorem exists_de_re (h1 : P1 C G) (h2 : P2deRe C E G) : ∃ x, φ C G x ∧ E x := by
  obtain ⟨x, hx⟩ := h1
  by_cases hE : E x
  · exact ⟨x, hx, hE⟩
  · exact absurd (h2 x hx hE) hx.2

end Scripture.Biblical.Theology.Anselm
