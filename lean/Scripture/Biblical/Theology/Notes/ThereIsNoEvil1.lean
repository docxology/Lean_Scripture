import Scripture.Biblical.Theology.Notes.GoedelVariantHOML2

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/ThereIsNoEvil1.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.ThereIsNoEvil1

open Scripture.Biblical.Theology.Notes.HOMLinHOL
open Scripture.Biblical.Theology.Notes.ModalFilter
open Scripture.Biblical.Theology.Notes.GoedelVariantHOML2

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt] [D_P]

/-! ## ThereIsNoEvil1.lean (Figure 10 of [J75])
Importing Gödel's modified axioms from Figure 7 we can prove that necessarily there exists
no entity that possesses all non-positive (= negative) properties. -/

/-- An entity possessing all non-positive properties -/
def Evil (x : e) : σ := ∀ᵐ (φ : e → σ), ¬ᵐ(P φ) →ᵐ φ x

theorem NecNoEvil [Premise_Ax2a] [Premise_Ax4] : ⌊□(¬ᵐ(∃ᴱ x, Evil x))⌋ :=
  fun _ v _ ⟨_, _, hE⟩ => hE (fun _ : e => ⊥ᵐ) (NegProps v).1


end Scripture.Biblical.Theology.Notes.ThereIsNoEvil1
