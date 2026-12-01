
/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/SurjectiveCantor.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.SurjectiveCantor


attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

/-! # Interactive and automated theorem proving
## SurjectiveCantor.lean (Figure 2 of [J75])
The surjective Cantor theorem is used in [J75] to illustrate some aspects of interactive and
automated theorem proving as relevant for the paper. -/

/-- Auxiliary: no proposition is equivalent to its own negation. -/
theorem noFixpoint {p : Prop} (h : p = ¬p) : False :=
  have k : ¬p := fun x => (iff_of_eq h).1 x x
  k ((iff_of_eq h).2 k)

/-! Surjective Cantor theorem: traditional interactive proof -/
theorem SurjectiveCantor {α : Type} : ¬ ∃ G : α → (α → Prop), ∀ F : α → Prop, ∃ X : α, G X = F := by
  intro h1
  let ⟨g, h2⟩ := h1                                   -- `g` is assumed surjective
  let F := fun X => ¬ g X X                           -- the diagonal property
  let ⟨a, h4⟩ := h2 F                                 -- `g a = F`
  have h5 : g a a = F a := congrFun h4 a
  exact noFixpoint h5

/-! Avoiding proof by contradiction (Fuenmayor & Benzmüller, 2021) -/
theorem SurjectiveCantor' {α : Type} : ¬ ∃ G : α → (α → Prop), ∀ F : α → Prop, ∃ X : α, G X = F :=
  have h5 : ∀ G : α → (α → Prop), ∃ F : α → Prop, ∀ X : α, ¬ (G X = F) :=
    fun g => ⟨fun Z => ¬ g Z Z, fun X h => noFixpoint (congrFun h X)⟩
  fun ⟨G, h⟩ => let ⟨F, hF⟩ := h5 G; let ⟨X, hX⟩ := h F; hF X hX

/-! Surjective Cantor theorem: automated proof by some internal/external theorem provers -/
-- SurjectiveCantor'' : ¬ ∃ G : α → (α → Prop), ∀ F : α → Prop, ∃ X : α, G X = F
--   `nitpick[expect=none]`: no counterexample found.
--   `sledgehammer`: most internal provers give up; `remote_leo2`/`remote_leo3` find a proof.
--   Abandoned in Isabelle with `oops`.  In Lean, `grind` likewise gives up: the proof needs the
--   diagonal witness supplied explicitly, as above.

/-! Surjective Cantor theorem (wrong formalization attempt): the types are crucial -/
-- SurjectiveCantor''' : ¬ ∃ G : α → β, ∀ F : β, ∃ X : α, G X = F
--   `nitpick`: countermodel found for card α = 1 and card β = 1 (G = λx. (a1 := b1)).
--   `nitpick[satisfy, expect=genuine]`: model found for card α = 1 and card β = 2.
--   `nitpick[card α=2, card β=3, expect=none]`: no counterexample found.
--   Abandoned in Isabelle with `oops`.


end Scripture.Biblical.Theology.Notes.SurjectiveCantor
