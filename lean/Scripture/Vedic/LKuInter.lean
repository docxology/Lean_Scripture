import Scripture.Vedic.LKuCanonicalModel

set_option autoImplicit false

/-!
# Layer 3 — `inter` (condition (v), the frame condition of AP6) on the LKu⁺
canonical frame

`Scripture.Vedic.LKuCanonical` mechanizes six of the eight fields of
`Scripture.Vedic.LKu.LKuFrame` on the full canonical world set and leaves two
open.  One of them is `inter`, condition (v) of van Berkel, Ciabattoni,
Freschi, Gulisano & Olszewski, *Deontic Paradoxes in Mīmāṃsā Logics: There and
Back Again*, JLLI 32 (2023), Definition 2 — the frame condition behind axiom
(AP6):

  `(∃ v, X v ∧ Y v) → N_O(w)(X, W) → N_O(w)(Y, W) → N_O(w)(X ∩ Y, W)`.

The recorded obstruction was that the standard proof needs the `dia`-witness
`∃ u, u(φ ∧ ψ)` for the *witness formulas* `φ`, `ψ` of the two neighbourhoods,
and that the hypothesis `∃ v, X v ∧ Y v` does not determine it, since
`N_O(w)(X, W)` only guarantees `‖φ‖ ⊆ X`.  This module shows that the
obstruction dissolves on the existing definitions — no modified
canonical-neighbourhood definition is needed — because the witness is supplied
by the axioms themselves, in two independent readings:

* Semantically (`inter_hyp_redundant`), two neighbourhoods at the universal
  second argument cannot have disjoint first arguments in any frame: if
  `X ∩ Y = ∅` then `X ⊆ ¬Y`, so (i) turns `N_O(w)(X, W)` into
  `N_O(w)(¬Y, W)`, contradicting (iii) applied to `N_O(w)(Y, W)`.  Hence the
  nonemptiness premise of (v) is *automatic*, and (AP6)'s premise `◊(φ ∧ ψ)`
  is semantically entailed by `O(φ/⊤) ∧ O(ψ/⊤)` (`dia_and_of_ob_top`).
  Read through that lemma, (AP6) says exactly that `N_O(·, W)` is closed under
  binary intersection.
* Syntactically (`dia_and_mem_of_ob_top`), the same entailment is already a
  consequence of (AP1) and (AP3O): from `O(φ/⊤)` and `O(ψ/⊤)`, a putative
  `U¬(φ ∧ ψ)` yields `U(φ → ¬ψ)` by the tautology `¬(φ ∧ ψ) → (φ → ¬ψ)`,
  hence `O(¬ψ/⊤)` by (AP1), which (AP3O) refuses next to `O(ψ/⊤)`.  So
  (AP6)'s `◊`-conjunct is redundant as an axiom premise, and `ap6_step`
  applies to the two obligations alone.

`canonNo_inter` then runs the aggregation: (AP5) replaces the generators'
universal conditions by `⊤`, `ap6_step` yields `O(φ ∧ ψ / ⊤) ∈ w`, and
`‖φ ∧ ψ‖ = ‖φ‖ ∩ ‖ψ‖ ⊆ X ∩ Y` closes (v).  The proof never touches
`univ`-semantics, so it holds on the full world set and does not depend on the
generated submodel.

Layer: **L3**.  No declaration carries a `sorry`.
-/

namespace Scripture.Vedic.LKuInter

open Scripture.Vedic.LKu
open Scripture.Vedic.Lindenbaum
open Scripture.Vedic.LKuCanonical
open Scripture.Vedic.LKuCanonicalModel

/-! ## Redundancy of (v)'s nonemptiness premise

Condition (v) hypothesizes `∃ v, X v ∧ Y v`.  In a frame with (i) and (iii)
this is automatic whenever both neighbourhoods live at the universal second
argument: complementary first arguments cannot both be obligatory. -/

/-- In any LKu⁺-frame the nonemptiness premise of condition (v) is redundant:
two `N_O`-neighbourhoods at the universal second argument have intersecting
first arguments. -/
theorem inter_hyp_redundant {F : Frame} (hF : LKuFrame F) {w : F.W} {X Y : F.W → Prop}
    (h1 : F.no w X (fun _ => True)) (h2 : F.no w Y (fun _ => True)) :
    ∃ v, X v ∧ Y v := by
  refine Classical.byContradiction fun hne => ?_
  -- Disjointness makes `X` a subset of the complement of `Y`.
  have hsub : ∀ v, X v → (fun v => ¬ Y v) v := fun v hv hY => hne ⟨v, hv, hY⟩
  exact hF.complO w Y (fun _ => True) h2
    (hF.upO w X (fun _ => True) (fun v => ¬ Y v) h1 hsub)

/-- (AP6)'s diamond premise is semantically entailed by the two obligations it
is conjoined with: `O(φ/⊤) ∧ O(ψ/⊤)` at `w` already forces `φ` and `ψ` to
hold at a common world.  (AP6) therefore reduces to closure of `N_O(·, W)`
under binary intersection. -/
theorem dia_and_of_ob_top {F : Frame} (hF : LKuFrame F) (V : Val F) (w : F.W)
    {φ ψ : Formula} (h1 : Sat F V (.ob φ Formula.top) w)
    (h2 : Sat F V (.ob ψ Formula.top) w) :
    ∃ v, Sat F V φ v ∧ Sat F V ψ v := by
  have htop : (fun v => Sat F V Formula.top v) = (fun _ => True) :=
    funext fun v => propext (top_sat (F := F) (V := V) (w := v))
  have h1' : F.no w (fun v => Sat F V φ v) (fun _ => True) := by
    have h : F.no w (fun v => Sat F V φ v) (fun v => Sat F V Formula.top v) := h1
    rwa [htop] at h
  have h2' : F.no w (fun v => Sat F V ψ v) (fun _ => True) := by
    have h : F.no w (fun v => Sat F V ψ v) (fun v => Sat F V Formula.top v) := h2
    rwa [htop] at h
  exact inter_hyp_redundant hF h1' h2'

/-! ## Canonical-frame preparations -/

/-- Every world contains `⊤ = ¬⊥`, since `⊤` is a theorem. -/
theorem world_top_mem (w : World) : w.set Formula.top :=
  w.mem_thm (Deriv.taut taut_top)

/-- (AP5) at the canonical frame: an obligation whose condition holds at every
world is an obligation with the condition `⊤`. -/
theorem ob_top_of_univ_second (w : World) {φ θ : Formula} (hOb : w.set (.ob φ θ))
    (hθ : ∀ v : World, v.set θ) : w.set (.ob φ .top) := by
  have hiff : ∀ v : World, v.set θ ↔ v.set .top :=
    fun v => ⟨fun _ => world_top_mem v, fun _ => hθ v⟩
  obtain ⟨h1, h2⟩ := imp_pair_of_ext_eq hiff
  have hU : w.set (.univ (.and (.imp θ .top) (.imp .top θ))) :=
    w.mem_thm (Deriv.nec (deriv_and h1 h2))
  exact w.mp_mem (w.mem_thm (Deriv.ap5O φ θ .top)) (w.and_mem hU hOb)

/-- The `dia`-witness of condition (v), isolated: two canonical neighbourhoods
at the universal second argument have intersecting first arguments.  This is
`inter_hyp_redundant` with (i) discharged by `canonNo_up` and (iii) by
`canonNo_compl` — no reference to the condition's own hypothesis and none to
the generator formulas. -/
theorem canonNo_nonempty_inter (w : World) {X Y : World → Prop}
    (h1 : canonNo w X (fun _ => True)) (h2 : canonNo w Y (fun _ => True)) :
    ∃ v, X v ∧ Y v := by
  refine Classical.byContradiction fun hne => ?_
  have hsub : ∀ v, X v → (fun v => ¬ Y v) v := fun v hv hY => hne ⟨v, hv, hY⟩
  exact canonNo_compl w h2 (canonNo_up w h1 hsub)

/-- **The diamond premise of (AP6) is redundant, syntactically.**  Given
`O(φ/⊤)` and `O(ψ/⊤)` at a world, `◊(φ ∧ ψ)` is already in the world: a
putative `U¬(φ ∧ ψ)` entails `U(φ → ¬ψ)` through the tautology
`¬(φ ∧ ψ) → (φ → ¬ψ)` and (K), hence `O(¬ψ/⊤)` through (AP1), which (AP3O)
refuses next to `O(ψ/⊤)`.  Everything here is theory-level: no
`univ`-semantics is used. -/
theorem dia_and_mem_of_ob_top (w : World) {φ ψ : Formula}
    (h1 : w.set (.ob φ .top)) (h2 : w.set (.ob ψ .top)) :
    w.set (.dia (.and φ ψ)) := by
  refine Classical.byContradiction fun hn => ?_
  -- `¬◊(φ ∧ ψ)` is `U¬(φ ∧ ψ)`, definitionally.
  have hU : w.set (.univ (.neg (.and φ ψ))) :=
    (w.max (.univ (.neg (.and φ ψ)))).resolve_right
      (show ¬ w.set (Formula.neg (.univ (.neg (.and φ ψ)))) from hn)
  -- `¬(φ ∧ ψ) → (φ → ¬ψ)` is double-negation elimination, unfolded.
  have hK : w.set (.imp (.univ (.neg (.and φ ψ))) (.univ (.imp φ (.neg ψ)))) :=
    w.mp_mem (w.mem_thm (Deriv.kU (.neg (.and φ ψ)) (.imp φ (.neg ψ))))
      (w.mem_thm (Deriv.nec (Deriv.taut (taut_dne (φ := .imp φ (.neg ψ))))))
  have hUimp : w.set (.univ (.imp φ (.neg ψ))) := w.mp_mem hK hU
  -- (AP1) moves the obligation to `¬ψ`, (AP3O) refuses it.
  have hO : w.set (.ob (.neg ψ) .top) :=
    w.mp_mem (w.mem_thm (Deriv.ap1 φ (.neg ψ) .top)) (w.and_mem hUimp h1)
  exact w.neg_mp (w.and_mem h2 hO) (w.mem_thm (Deriv.ap3O ψ .top))

/-- The diamond premise of (AP6) as a derivable schema: the two obligations
imply the possibility of their conjunction. -/
theorem deriv_dia_and_of_ob_top (φ ψ : Formula) :
    Deriv (.imp (.and (.ob φ .top) (.ob ψ .top)) (.dia (.and φ ψ))) :=
  imp_of_ext_sub fun w h => dia_and_mem_of_ob_top w (w.and_left h) (w.and_right h)

/-! ## Condition (v) -/

/-- **`inter` on the canonical frame.**  If two canonical `N_O`-neighbourhoods
share the universal second argument, then the intersection of their first
arguments is again such a neighbourhood.  The standard proof's `dia`-witness is
supplied by `dia_and_mem_of_ob_top` at the two generator formulas, so the
nonemptiness hypothesis of (v) is not merely unused but unnecessary. -/
theorem canonNo_inter (w : World) {X Y : World → Prop}
    (h1 : canonNo w X (fun _ => True)) (h2 : canonNo w Y (fun _ => True)) :
    canonNo w (fun v => X v ∧ Y v) (fun _ => True) := by
  obtain ⟨φ₁, θ₁, hOb1, hX1, hZ1⟩ := h1
  obtain ⟨φ₂, θ₂, hOb2, hX2, hZ2⟩ := h2
  -- Both generators' conditions hold everywhere, so (AP5) moves them to `⊤`.
  have hθ1 : ∀ v : World, v.set θ₁ := fun v => (hZ1 v).mpr trivial
  have hθ2 : ∀ v : World, v.set θ₂ := fun v => (hZ2 v).mpr trivial
  have hT1 : w.set (.ob φ₁ .top) := ob_top_of_univ_second w hOb1 hθ1
  have hT2 : w.set (.ob φ₂ .top) := ob_top_of_univ_second w hOb2 hθ2
  -- (AP1)+(AP3O) give the `dia`-witness at the generators, (AP6) aggregates.
  have hdia : w.set (.dia (.and φ₁ φ₂)) := dia_and_mem_of_ob_top w hT1 hT2
  have hagg : w.set (.ob (.and φ₁ φ₂) .top) := ap6_step w hT1 hT2 hdia
  exact ⟨.and φ₁ φ₂, .top, hagg,
    fun v hv => ⟨hX1 v (v.and_left hv), hX2 v (v.and_right hv)⟩,
    fun v => ⟨fun _ => trivial, fun _ => world_top_mem v⟩⟩

/-- Condition (v) in the exact shape of the `LKuFrame.inter` field, so that it
plugs into the canonical frame's `inter` slot.  The nonemptiness hypothesis is
kept for the shape and ignored: `canonNo_inter` proves the stronger statement. -/
theorem canonNo_inter_holds (w : World) (X Y : World → Prop) (_hne : ∃ v, X v ∧ Y v)
    (h1 : canonNo w X (fun _ => True)) (h2 : canonNo w Y (fun _ => True)) :
    canonNo w (fun v => X v ∧ Y v) (fun _ => True) :=
  canonNo_inter w h1 h2

/-! ## Condition (v) on the generated submodel

The completeness argument's truth lemma works on `classFrame w0`, the
`URel`-class of a root world, where `univ` is class-universal.  There the same
aggregation argument applies;
the only extra ingredient is class-reflection, needed to turn a condition that
holds throughout the class into an `univ`-membership at a class world. -/

/-- **`inter` on the generated submodel**, in the exact shape of the
`LKuFrame.inter` field for `classFrame w0`: `N_O(·, W)` is closed under binary
intersection.  The nonemptiness hypothesis is ignored, as in
`canonNo_inter_holds`. -/
theorem classFrame_inter (w0 : World) (w : ClassWorld w0) (X Y : ClassWorld w0 → Prop)
    (_hne : ∃ v, X v ∧ Y v)
    (h1 : (classFrame w0).no w X (fun _ => True))
    (h2 : (classFrame w0).no w Y (fun _ => True)) :
    (classFrame w0).no w (fun v => X v ∧ Y v) (fun _ => True) := by
  obtain ⟨φ₁, θ₁, hOb1, hX1, hZ1⟩ := h1
  obtain ⟨φ₂, θ₂, hOb2, hX2, hZ2⟩ := h2
  have hθ1 : ∀ v : ClassWorld w0, v.val.set θ₁ := fun v => (hZ1 v).mpr trivial
  have hθ2 : ∀ v : ClassWorld w0, v.val.set θ₂ := fun v => (hZ2 v).mpr trivial
  -- (AP5) at the class: both readings hold throughout the class, so their
  -- conjunction is `univ`-true at `w` by class reflection.
  have hstep1 : ∀ v : ClassWorld w0,
      v.val.set (.and (.imp θ₁ .top) (.imp .top θ₁)) :=
    fun v => v.val.and_mem
      (class_imp_mem w0 (φ := θ₁) (ψ := .top) (fun v _ => world_top_mem v.val) v)
      (class_imp_mem w0 (φ := .top) (ψ := θ₁) (fun v _ => hθ1 v) v)
  have hstep2 : ∀ v : ClassWorld w0,
      v.val.set (.and (.imp θ₂ .top) (.imp .top θ₂)) :=
    fun v => v.val.and_mem
      (class_imp_mem w0 (φ := θ₂) (ψ := .top) (fun v _ => world_top_mem v.val) v)
      (class_imp_mem w0 (φ := .top) (ψ := θ₂) (fun v _ => hθ2 v) v)
  have hU1 : w.val.set (.univ (.and (.imp θ₁ .top) (.imp .top θ₁))) :=
    class_reflects w0 w hstep1
  have hU2 : w.val.set (.univ (.and (.imp θ₂ .top) (.imp .top θ₂))) :=
    class_reflects w0 w hstep2
  have hT1 : w.val.set (.ob φ₁ .top) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap5O φ₁ θ₁ .top)) (w.val.and_mem hU1 hOb1)
  have hT2 : w.val.set (.ob φ₂ .top) :=
    w.val.mp_mem (w.val.mem_thm (Deriv.ap5O φ₂ θ₂ .top)) (w.val.and_mem hU2 hOb2)
  have hdia : w.val.set (.dia (.and φ₁ φ₂)) := dia_and_mem_of_ob_top w.val hT1 hT2
  have hagg : w.val.set (.ob (.and φ₁ φ₂) .top) := ap6_step w.val hT1 hT2 hdia
  exact ⟨.and φ₁ φ₂, .top, hagg,
    fun v hv => ⟨hX1 v (v.val.and_left hv), hX2 v (v.val.and_right hv)⟩,
    fun v => ⟨fun _ => trivial, fun _ => world_top_mem v.val⟩⟩

end Scripture.Vedic.LKuInter
