import Scripture.Core.Logic.Modal

/-!
# Layer 4 — Gödel's original ontological axioms are inconsistent

Gödel's 1970 notes define essence *without* requiring the essence to be had:

  `Ess₀(φ, x) := ∀ψ (ψ(x) → □∀y (φ(y) → ψ(y)))`.

Scott's emendation (`Scripture.Core.Logic.Modal.Ess`) adds the conjunct `φ(x)`.
Without it the empty property `λy. ⊥` is vacuously an essence of every
individual, so necessary existence (`NE₀`) of anything Godlike demands that the
empty property be necessarily exemplified.  Benzmüller and Woltzenlogel Paleo
(IJCAI 2016) found this inconsistency with the higher-order prover LEO-II.

Here the kernel confirms it as an ordinary theorem.  The premises are taken as
hypotheses over an arbitrary shallow-embedded model — worlds `W`, constant
domain `D`, accessibility `R`, positivity `P`:

* A1 (only `P(¬φ) → ¬P(φ)` is used), A2, A3 (`P(G)`) and A5 (`P(NE₀)`);
* **no frame condition**: the proof works in **K**, and constructively.  The
  one structural fact it needs — no world is a dead end — is derived
  (`no_dead_end`): at a world with no successors every box is vacuous, so A2
  would make `¬G` positive alongside `G`.

So the axioms are satisfiable only by a model with no worlds at all
(`godel_original_no_world`).  Scott's corrected axioms, in contrast, have a
model (`Scripture.Core.Logic.Modal.scott_consistent`); the corrected essence
never makes the empty property an essence (`empty_not_scott_essence`).

Layer: **L4** (premises as hypotheses; only Lean's standard axioms).
-/

namespace Scripture.Biblical.Theology.GodelOriginal

open Scripture.Core.Logic.Modal

variable {W D : Type}

/-- Gödel's original essence: no conjunct `φ x`. -/
def Ess₀ (R : W → W → Prop) (φ : Pty W D) (x : D) : W → Prop :=
  fun w => ∀ ψ : Pty W D, ψ x w → box R (fun v => ∀ y, φ y v → ψ y v) w

/-- Necessary existence over the original essence. -/
def NE₀ (R : W → W → Prop) : Pty W D :=
  fun x w => ∀ φ, Ess₀ R φ x w → box R (fun v => ∃ y, φ y v) w

/-- The empty property. -/
def empty : Pty W D := fun _ _ => False

/-- The premise set used: A1, A2, A3 and A5 of Gödel's original system. -/
structure GodelOriginalAxioms (R : W → W → Prop) (P : Pty W D → W → Prop) : Prop where
  A1 : ∀ φ w, P (fun x v => ¬ φ x v) w ↔ ¬ P φ w
  A2 : ∀ φ ψ w, P φ w → box R (fun v => ∀ x, φ x v → ψ x v) w → P ψ w
  A3 : ∀ w, P (G P) w
  A5 : ∀ w, P (NE₀ R) w

/-- The empty property is an original essence of every individual, at every world. -/
theorem empty_is_original_essence (R : W → W → Prop) (x : D) (w : W) :
    Ess₀ R (empty : Pty W D) x w :=
  fun _ _ _ _ _ hy => hy.elim

/-- The corrected (Scott) essence never makes the empty property an essence. -/
theorem empty_not_scott_essence (R : W → W → Prop) (x : D) (w : W) :
    ¬ Ess R (empty : Pty W D) x w :=
  fun h => h.1

variable {R : W → W → Prop} {P : Pty W D → W → Prop}

/-- **No dead ends.** At a world with no accessible world every box is vacuous, so
A2 turns the positive property `G` into the positive property `¬G`, against
A1 and A3.  Seriality is thus derived, not assumed. -/
theorem no_dead_end (Γ : GodelOriginalAxioms R P) (v : W) (hdead : ∀ u, ¬ R v u) : False :=
  (Γ.A1 (G P) v).mp
    (Γ.A2 (G P) (fun x u => ¬ G P x u) v (Γ.A3 v) (fun u hu => absurd hu (hdead u))) (Γ.A3 v)

/-- A Godlike individual is impossible: by A5 it has `NE₀`; the empty property is
one of its original essences, so `□∃y ⊥` holds where it is, and that world must be
a dead end. -/
theorem godlike_absurd (Γ : GodelOriginalAxioms R P) (x : D) (v : W) (hG : G P x v) : False :=
  no_dead_end Γ v fun u hu =>
    let ⟨_, hy⟩ := hG (NE₀ R) (Γ.A5 v) empty (empty_is_original_essence R x v) u hu
    hy

/-- **Inconsistency.** Gödel's original premises are false at every world of every
model, on arbitrary frames (logic **K**), constructively: since no accessible
world can host a Godlike individual, A2 makes `¬G` positive, against A1 and A3. -/
theorem godel_original_inconsistent (Γ : GodelOriginalAxioms R P) (w : W) : False :=
  (Γ.A1 (G P) w).mp
    (Γ.A2 (G P) (fun x v => ¬ G P x v) w (Γ.A3 w)
      (fun v _ x hx _ => godlike_absurd Γ x v hx)) (Γ.A3 w)

/-- Hence the only models of the original premises have no worlds. -/
theorem godel_original_no_world (Γ : GodelOriginalAxioms R P) : ¬ Nonempty W :=
  fun ⟨w⟩ => godel_original_inconsistent Γ w

/-- The vacuous model with no worlds does satisfy them: the premises are
inconsistent, not ill-formed. -/
theorem godel_original_vacuous_model :
    ∃ (R : Empty → Empty → Prop) (P : Pty Empty Unit → Empty → Prop),
      GodelOriginalAxioms R P :=
  ⟨fun _ _ => True, fun _ _ => True,
    ⟨fun _ w => w.elim, fun _ _ w => w.elim, fun w => w.elim, fun w => w.elim⟩⟩

end Scripture.Biblical.Theology.GodelOriginal
