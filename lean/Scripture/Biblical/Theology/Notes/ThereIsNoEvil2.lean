import Scripture.Biblical.Theology.Notes.GoedelVariantHOML3

/-! Ported from C. Benzmüller (2026), arXiv:2609.26806, ancillary file `Notes/ThereIsNoEvil2.lean`
(CC BY 4.0).  Every `axiom` of the original is a class here: signature constants
(`i`, `e`, `R`, `existsAt`, `P`) are section instance variables, and each premise is a
`Premise_<name>` class that a theorem takes as an instance binder exactly when the original
theorem's `#print axioms` lists it (`tools/axioms-report.txt` of the source).  Proofs are
verbatim. -/

namespace Scripture.Biblical.Theology.Notes.ThereIsNoEvil2

open Scripture.Biblical.Theology.Notes.HOMLinHOL
open Scripture.Biblical.Theology.Notes.ModalFilter
open Scripture.Biblical.Theology.Notes.GoedelVariantHOML3

attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable [D_i] [D_e] [D_R] [D_existsAt] [D_P]

/-! ## ThereIsNoEvil2.lean (Figure 11 of [J75])
Importing Gödel's modified axioms from Figure 8 we can prove that necessarily there exists
no entity that possesses all non-positive (= negative) properties. -/

/-- An entity possessing all non-positive properties -/
def Evil (x : e) : σ := ∀ᵐ (φ : e → σ), ¬ᵐ(P φ) →ᵐ φ x

/-- Necessarily there is no actual Evil-like being.  The article presents this derivation
(Figure 11) as succeeding from `Ax1Gen` and `Ax2a`; the AFP source closes it with `oops`, no
trusted tactic having replayed the sledgehammer proof.  Here is one: at any world `v`,
`Ax1Gen` makes the universal property positive (as the conjunction of `∅`), so by the
exclusivity in `Ax2a` the empty property is not positive, and an Evil-like being would have
to possess it. -/
theorem NecNoEvil [Premise_Ax1Gen] [Premise_Ax2a] : ⌊□(¬ᵐ(∃ᴱ x, Evil x))⌋ := fun _ v _ ⟨_, _, hE⟩ =>
  have htop : P (fun _ : e => ⊤ᵐ) v :=
    Ax1Gen (fun _ => ⊥ᵐ) (fun _ => ⊤ᵐ) v
      ⟨fun _ h => h.elim, fun _ _ _ _ => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  have hnb : ¬ P (fun _ : e => ⊥ᵐ) v := fun hb =>
    (Ax2a (fun _ => ⊥ᵐ) v).2 ⟨hb, (show (~ᵐ(fun _ : e => ⊥ᵐ)) = (fun _ : e => ⊤ᵐ) by
      funext x v; simp) ▸ htop⟩
  hE (fun _ => ⊥ᵐ) hnb


end Scripture.Biblical.Theology.Notes.ThereIsNoEvil2
