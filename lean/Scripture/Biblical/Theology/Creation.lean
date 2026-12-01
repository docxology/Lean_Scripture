/-!
# Layer 4 — Genesis 1:1 as a registered confessional axiom

"In the beginning God created the heaven and the earth."

Creation *ex nihilo* is not derivable from anything in the kernel; it is a
confession.  Following the specification, it is admitted as exactly **one**
custom axiom, `fiat_creation`, registered as **P-BIB-CREATION** in
`docs/PREMISES.md`.  Two safeguards keep this honest:

* **Relative consistency.** The axiom asserts the existence of a creation frame
  satisfying `ExNihilo`; `exNihilo_satisfiable` exhibits one inside Lean, so
  adding the axiom cannot make the theory inconsistent (it could be replaced by
  that definition without changing any provable statement about frames in
  general).
* **Visibility.** Every theorem that uses it shows `fiat_creation` under
  `#print axioms`, and CI Gate 3 fails if the axiom appears anywhere outside the
  ledger's allowance.

Layer: **L4**.
-/

namespace Scripture.Biblical.Theology.Creation

/-- An abstract creation frame. -/
structure CreationFrame where
  Being : Type
  creator : Being
  Creates : Being → Being → Prop
  heavens : Being
  earth : Being

/-- *Ex nihilo*: the creator makes heaven and earth and is made by nothing. -/
def ExNihilo (F : CreationFrame) : Prop :=
  F.Creates F.creator F.heavens ∧ F.Creates F.creator F.earth ∧ ∀ b, ¬ F.Creates b F.creator

/-- A model: three beings; only the first creates, and only the other two are created. -/
def toyFrame : CreationFrame where
  Being := Fin 3
  creator := 0
  Creates := fun a b => a = 0 ∧ b ≠ 0
  heavens := 1
  earth := 2

/-- **Relative consistency.** -/
theorem exNihilo_satisfiable : ∃ F, ExNihilo F :=
  ⟨toyFrame, by
    refine ⟨⟨rfl, show (1 : Fin 3) ≠ 0 by decide⟩, ⟨rfl, show (2 : Fin 3) ≠ 0 by decide⟩, ?_⟩
    intro b h
    exact h.2 rfl⟩

/-- **P-BIB-CREATION** — the single registered confessional axiom of the repository. -/
axiom fiat_creation : { F : CreationFrame // ExNihilo F }

/-- The frame the confession posits. -/
noncomputable def genesis : CreationFrame := fiat_creation.val

/-- Gen 1:1. -/
theorem in_the_beginning : genesis.Creates genesis.creator genesis.heavens ∧
    genesis.Creates genesis.creator genesis.earth :=
  ⟨fiat_creation.property.1, fiat_creation.property.2.1⟩

/-- The creator is uncreated. -/
theorem creator_uncreated : ∀ b, ¬ genesis.Creates b genesis.creator :=
  fiat_creation.property.2.2

/-- Conditional form, axiom-free: the same conclusions from the premise as a hypothesis. -/
theorem in_the_beginning_conditional (F : CreationFrame) (Γ : ExNihilo F) :
    F.Creates F.creator F.heavens ∧ F.Creates F.creator F.earth := ⟨Γ.1, Γ.2.1⟩

end Scripture.Biblical.Theology.Creation
