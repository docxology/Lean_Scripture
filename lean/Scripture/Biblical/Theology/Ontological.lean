import Scripture.Core.Logic.Modal

/-!
# Layer 4 — The ontological argument as a premise ledger

The modal theorems of `Scripture.Core.Logic.Modal`, restated as the doctrinal
claims they are usually taken to support.  Every statement carries its premise
set in its type: `ScottAxioms R P` (registered as **P-ONT-SCOTT** in
`docs/PREMISES.md`) or `AndersonAxioms R P` (**P-ONT-ANDERSON**), plus the
frame condition.  A reader can see — and CI checks — that nothing else is used.

Layer: **L4**.
-/

namespace Scripture.Biblical.Theology.Ontological

open Scripture.Core.Logic.Modal

variable {W D : Type} {R : W → W → Prop} {P : Pty W D → W → Prop}

/-- "God necessarily exists", relative to Scott's premises on a symmetric frame. -/
theorem god_necessarily_exists (Γ : ScottAxioms R P) (hS : Symmetric R) (w : W) :
    box R (fun v => ∃ x, G P x v) w :=
  scott_T3 Γ hS w

/-- The price of Scott's premises: every truth becomes necessary (no contingency,
hence no libertarian freedom), on the same frames. -/
theorem price_of_scott (Γ : ScottAxioms R P) (hS : Symmetric R) :
    ∀ (p : W → Prop) (w : W), p w → box R p w :=
  scott_modal_collapse Γ hS

/-- Anderson's premises secure necessary existence on reflexive, symmetric frames… -/
theorem god_necessarily_exists_anderson (Γ : AndersonAxioms R P) (hR : Reflexive R)
    (hS : Symmetric R) (w : W) : box R (fun v => ∃ x, GA R P x v) w :=
  anderson_T3 Γ hR hS w

/-- …without the price: some model of them leaves room for contingency. -/
theorem anderson_leaves_contingency :
    ∃ (W D : Type) (R : W → W → Prop) (P : Pty W D → W → Prop),
      Reflexive R ∧ Symmetric R ∧ AndersonAxioms R P ∧ ∃ (p : W → Prop) (w : W), p w ∧ ¬ box R p w :=
  anderson_avoids_collapse

end Scripture.Biblical.Theology.Ontological
