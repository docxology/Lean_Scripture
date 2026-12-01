/-!
# Layer 4 — Higher-order modal logic with explicit frames: Scott and Anderson

A shallow embedding of higher-order modal logic in the style of Benzmüller and
Woltzenlogel Paleo: propositions are predicates on worlds, properties are
`D → W → Prop` (constant domain), and positivity `P` is an intensional
property of properties.  The accessibility relation `R` is an explicit argument
of every theorem, so the frame conditions used are visible in each type.

**Scott's emendation of Gödel.**  The axioms are a structure `ScottAxioms R P`
taken as a hypothesis — the premise set Γ appears in the signature.

* `scott_T1`, `scott_C`, `scott_T2`: no frame condition;
* `scott_T3` (necessary existence `□∃x G x`): symmetry only (logic **KB**);
* `scott_modal_collapse` (`p → □p` for every `p`): symmetry only (Sobel's
  objection, mechanically confirmed);
* `scott_consistent`: the axioms have a model, so they do not prove `False`.

**Anderson's emendation (1990).**

* `anderson_T3`: necessary existence on reflexive, symmetric frames (**KTB**);
* `anderson_avoids_collapse`: a two-world universal frame satisfies all of
  Anderson's axioms while a contingent proposition is true but not necessary.

What the kernel certifies is `Γ ⊢ φ` for these Γ, never the truth of Γ.

Layer: **L4** (premises explicit; no custom axioms).
-/

namespace Scripture.Core.Logic.Modal

section Defs

variable {W D : Type}

def box (R : W → W → Prop) (p : W → Prop) : W → Prop := fun w => ∀ v, R w v → p v
def dia (R : W → W → Prop) (p : W → Prop) : W → Prop := fun w => ∃ v, R w v ∧ p v

def Symmetric (R : W → W → Prop) : Prop := ∀ w v, R w v → R v w
def Reflexive (R : W → W → Prop) : Prop := ∀ w, R w w

/-- World-relative properties of individuals. -/
abbrev Pty (W D : Type) := D → W → Prop

/-- Godlikeness (Scott): having every positive property. -/
def G (P : Pty W D → W → Prop) : Pty W D := fun x w => ∀ φ, P φ w → φ x w

/-- Essence (Scott): `φ` is had by `x` and necessarily entails every property of `x`. -/
def Ess (R : W → W → Prop) (φ : Pty W D) (x : D) : W → Prop :=
  fun w => φ x w ∧ ∀ ψ : Pty W D, ψ x w → box R (fun v => ∀ y, φ y v → ψ y v) w

/-- Necessary existence: every essence is necessarily exemplified. -/
def NE (R : W → W → Prop) : Pty W D :=
  fun x w => ∀ φ, Ess R φ x w → box R (fun v => ∃ y, φ y v) w

/-- Scott's axioms, as an explicit premise set. -/
structure ScottAxioms (R : W → W → Prop) (P : Pty W D → W → Prop) : Prop where
  A1 : ∀ φ w, P (fun x v => ¬ φ x v) w ↔ ¬ P φ w
  A2 : ∀ φ ψ w, P φ w → box R (fun v => ∀ x, φ x v → ψ x v) w → P ψ w
  A3 : ∀ w, P (G P) w
  A4 : ∀ φ w, P φ w → box R (P φ) w
  A5 : ∀ w, P (NE R) w

end Defs

section Scott

variable {W D : Type} {R : W → W → Prop} {P : Pty W D → W → Prop}

/-- T1: positive properties are possibly exemplified. -/
theorem scott_T1 (Γ : ScottAxioms R P) (φ : Pty W D) (w : W) (h : P φ w) :
    dia R (fun v => ∃ x, φ x v) w := by
  apply Classical.byContradiction
  intro hn
  have hbox : box R (fun v => ∀ x, φ x v → ¬ φ x v) w := by
    intro v hv x hx _
    exact hn ⟨v, hv, x, hx⟩
  have hneg := Γ.A2 φ (fun x v => ¬ φ x v) w h hbox
  exact (Γ.A1 φ w).mp hneg h

/-- C: a Godlike being possibly exists. -/
theorem scott_C (Γ : ScottAxioms R P) (w : W) : dia R (fun v => ∃ x, G P x v) w :=
  scott_T1 Γ (G P) w (Γ.A3 w)

/-- T2: being Godlike is an essence of any Godlike being. -/
theorem scott_T2 (Γ : ScottAxioms R P) (x : D) (w : W) (hG : G P x w) : Ess R (G P) x w := by
  refine ⟨hG, fun ψ hψ => ?_⟩
  have hPψ : P ψ w := by
    apply Classical.byContradiction
    intro hn
    have hneg : P (fun x v => ¬ ψ x v) w := (Γ.A1 ψ w).mpr hn
    exact hG _ hneg hψ
  intro v hv y hy
  exact hy ψ (Γ.A4 ψ w hPψ v hv)

/-- If a Godlike being exists at `w`, one necessarily exists at `w`. -/
theorem scott_exists_imp_nec (Γ : ScottAxioms R P) (w : W) (h : ∃ x, G P x w) :
    box R (fun v => ∃ y, G P y v) w := by
  obtain ⟨x, hx⟩ := h
  have hNE : NE R x w := hx (NE R) (Γ.A5 w)
  exact hNE (G P) (scott_T2 Γ x w hx)

/-- On symmetric frames a Godlike being actually exists at every world. -/
theorem scott_actual (Γ : ScottAxioms R P) (hS : Symmetric R) (w : W) : ∃ x, G P x w := by
  obtain ⟨v, hwv, hv⟩ := scott_C Γ w
  exact scott_exists_imp_nec Γ v hv w (hS w v hwv)

/-- **T3 (necessary existence) in KB.** -/
theorem scott_T3 (Γ : ScottAxioms R P) (hS : Symmetric R) (w : W) :
    box R (fun v => ∃ x, G P x v) w :=
  scott_exists_imp_nec Γ w (scott_actual Γ hS w)

/-- **Modal collapse in KB** (Sobel): every truth is necessary. -/
theorem scott_modal_collapse (Γ : ScottAxioms R P) (hS : Symmetric R) (p : W → Prop) (w : W)
    (hp : p w) : box R p w := by
  obtain ⟨x, hx⟩ := scott_actual Γ hS w
  have hess := (scott_T2 Γ x w hx).2 (fun _ v => p v) hp
  intro v hv
  obtain ⟨y, hy⟩ := scott_actual Γ hS v
  exact hess v hv y hy

/-- **Consistency.** Scott's axioms hold in a one-world model (so Γ does not prove `False`). -/
theorem scott_consistent :
    ∃ (W D : Type) (R : W → W → Prop) (P : Pty W D → W → Prop), ScottAxioms R P := by
  refine ⟨Unit, Unit, fun _ _ => True, fun φ _ => φ () (), ?_⟩
  refine ⟨fun φ w => Iff.rfl, ?_, ?_, ?_, ?_⟩
  · intro φ ψ w hφ hbox
    exact hbox () trivial () hφ
  · intro w φ hφ; exact hφ
  · intro φ w hφ v _; exact hφ
  · intro w φ hess v _
    exact ⟨(), hess.1⟩

end Scott

section Anderson

variable {W D : Type}

/-- Anderson-Godlikeness: necessarily having exactly the positive properties. -/
def GA (R : W → W → Prop) (P : Pty W D → W → Prop) : Pty W D :=
  fun x w => ∀ φ, box R (φ x) w ↔ P φ w

/-- Anderson-essence: `x` necessarily has `ψ` iff `φ` necessarily entails `ψ`. -/
def EssA (R : W → W → Prop) (φ : Pty W D) (x : D) : W → Prop :=
  fun w => ∀ ψ : Pty W D, box R (ψ x) w ↔ box R (fun v => ∀ y, φ y v → ψ y v) w

def NEA (R : W → W → Prop) : Pty W D :=
  fun x w => ∀ φ, EssA R φ x w → box R (fun v => ∃ y, φ y v) w

structure AndersonAxioms (R : W → W → Prop) (P : Pty W D → W → Prop) : Prop where
  A1 : ∀ φ w, P (fun x v => ¬ φ x v) w → ¬ P φ w
  A2 : ∀ φ ψ w, P φ w → box R (fun v => ∀ x, φ x v → ψ x v) w → P ψ w
  A3 : ∀ w, P (GA R P) w
  A4 : ∀ φ w, P φ w → box R (P φ) w
  A5 : ∀ w, P (NEA R) w

variable {R : W → W → Prop} {P : Pty W D → W → Prop}

theorem anderson_T1 (Γ : AndersonAxioms R P) (φ : Pty W D) (w : W) (h : P φ w) :
    dia R (fun v => ∃ x, φ x v) w := by
  apply Classical.byContradiction
  intro hn
  have hbox : box R (fun v => ∀ x, φ x v → ¬ φ x v) w :=
    fun v hv x hx _ => hn ⟨v, hv, x, hx⟩
  exact Γ.A1 φ w (Γ.A2 φ _ w h hbox) h

theorem anderson_T2 (Γ : AndersonAxioms R P) (hR : Reflexive R) (x : D) (w : W)
    (hG : GA R P x w) : EssA R (GA R P) x w := by
  intro ψ
  constructor
  · intro hbx
    have hPψ : P ψ w := (hG ψ).mp hbx
    intro v hv y hy
    have hPv : P ψ v := Γ.A4 ψ w hPψ v hv
    exact (hy ψ).mpr hPv v (hR v)
  · intro hent
    exact (hG ψ).mpr (Γ.A2 (GA R P) ψ w (Γ.A3 w) hent)

theorem anderson_exists_imp_nec (Γ : AndersonAxioms R P) (hR : Reflexive R) (w : W)
    (h : ∃ x, GA R P x w) : box R (fun v => ∃ y, GA R P y v) w := by
  obtain ⟨x, hx⟩ := h
  have hNE : NEA R x w := (hx (NEA R)).mpr (Γ.A5 w) w (hR w)
  exact hNE (GA R P) (anderson_T2 Γ hR x w hx)

/-- **Necessary existence under Anderson's axioms (KTB).** -/
theorem anderson_T3 (Γ : AndersonAxioms R P) (hR : Reflexive R) (hS : Symmetric R) (w : W) :
    box R (fun v => ∃ x, GA R P x v) w := by
  obtain ⟨v, hwv, hv⟩ := anderson_T1 Γ (GA R P) w (Γ.A3 w)
  have hw : ∃ x, GA R P x w := anderson_exists_imp_nec Γ hR v hv w (hS w v hwv)
  exact anderson_exists_imp_nec Γ hR w hw

/-- **Anderson avoids modal collapse.** On the two-world universal frame, with
positivity = "necessarily had by the one individual", every Anderson axiom
holds, yet "the actual world is `true`" is true at `true` and not necessary. -/
theorem anderson_avoids_collapse :
    ∃ (W D : Type) (R : W → W → Prop) (P : Pty W D → W → Prop),
      Reflexive R ∧ Symmetric R ∧ AndersonAxioms R P ∧
      ∃ (p : W → Prop) (w : W), p w ∧ ¬ box R p w := by
  refine ⟨Bool, Unit, fun _ _ => True, fun φ _ => ∀ v, φ () v,
    fun _ => trivial, fun _ _ _ => trivial, ?_, fun w => w = true, true, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro φ w hneg hpos
      exact hneg true (hpos true)
    · intro φ ψ w hφ hbox v
      exact hbox v trivial () (hφ v)
    · intro w v φ
      exact ⟨fun h u => h u trivial, fun h u _ => h u⟩
    · intro φ w hφ v _; exact hφ
    · intro w v φ hess u _
      have hself : box (fun _ _ : Bool => True) (φ ()) v :=
        (hess φ).mpr (fun _ _ y hy => hy)
      exact ⟨(), hself u trivial⟩
  · intro h
    exact Bool.false_ne_true (h false trivial)

end Anderson

end Scripture.Core.Logic.Modal
