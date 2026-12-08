import Scripture.Vedic.GbMDLCut

/-!
# Layer 3 — GbMDL: a synthetic probe of syntactic cut elimination

`GbMDLCut.four_not_invertible` is the proven negative that blocks the naive
permutative (G3c-style) route to *syntactic* cut elimination for GbMDL: rule
`4` (`Γ^□ ⇒ a / Γ ⇒ □a, Δ`) is not invertible, because the conclusion
`⇒ □p, p → p` is derivable (by `impR` from the initial sequent `p ⇒ p`, never
rule `4`) while its `4`-premise `⇒ p` is not.  This module evaluates the three
candidate routes recorded in the roadmap and kernel-checks what each yields.

* **Candidate (a) — restrict rule `4` to principal/initial premisses: dead.**
  Two kernel-checked obstructions.  First, `not_atom_mem_boxes` shows `boxes Γ`
  contains no atoms, so `four_premise_not_initial` shows the `4`-premise
  sequent `Γ^□ ⇒ [a]` is never an initial (`ax`) sequent — the "initial
  premiss" option of this route is empty.  Second, and more strongly,
  `four_not_invertible_pure` shows that even the *pure* restriction `Δ = []`
  (`Γ^□ ⇒ a / Γ ⇒ □a`) is still not invertible: the context `[⊥]` derives
  `[⊥] ⇒ □p` by `botL`, while `boxes [⊥] ⇒ [p]`, i.e. `⇒ p`, is not derivable
  (`not_deriv_atom0`).  Emptying the side context does not restore
  invertibility; the failure is caused by a non-boxed formula (`⊥`) rendering
  the context explosive.

* **Candidate (b) — restricted syntactic cut-admissibility: partial.**  The
  permutative route needs every rule height-preserving invertible.
  `impL_invertible`, `impR_invertible`, `t_invertible` establish this for the
  propositional rules and `T`: because weakening is admissible (`Der.mono`),
  each rule's premisses are recovered from its conclusion.  The documented
  obstruction is confined to rule `4` (the obligation rules `Mon`/`D₁`/`D₂`
  have premisses in different contexts and are not recovered by weakening).
  Assembling these invertibility lemmas into the permutation induction over a
  sub-calculus that avoids the non-invertible `4`-permutation is the remaining
  work; that induction is not carried out here.

* **Candidate (c) — translate into a calculus where cut eliminates: not
  attempted in detail.**  This is the paper's own route (Thm 1): pass to the
  variant calculus in which principal formulae are not copied into the
  premisses and invoke the Lellmann–Pattinson (ICLA 2013) criteria.  Building
  that variant calculus and its translation is beyond a single-file probe.

**Verdict.**  The attempt did not produce a syntactic cut-elimination
procedure.  It identified precise obstructions for candidate (a) and proved the
invertibility half of candidate (b).  The semantic `GbMDL.cut_admissible`
remains the available cut result.

Layer: **L3**.
-/

namespace Scripture.Vedic.GbMDL

open Scripture.Vedic.BMDL

/-! ## Candidate (a): restricting rule `4` is blocked two ways -/

/-- `boxes Γ` never contains an atom: every member of `boxes Γ` is a `.box`, so
an atom can never survive the filter. -/
theorem not_atom_mem_boxes (Γ : List Formula) (p : Nat) : Formula.atom p ∉ boxes Γ := by
  intro h
  have h2 : isBoxB (Formula.atom p) = true := (mem_boxes.mp h).2
  have h3 : isBoxB (Formula.atom p) = false := rfl
  rw [h3] at h2
  exact (by decide : false ≠ true) h2

/-- The `4`-premise sequent `Γ^□ ⇒ [a]` is never an initial (`ax`) sequent: an
initial sequent would require a shared atom, but `boxes Γ` contains none.  So
the "initial premiss" option of candidate route (a) is empty. -/
theorem four_premise_not_initial (Γ : List Formula) (a : Formula) :
    ¬ (∃ p : Nat, Formula.atom p ∈ boxes Γ ∧ Formula.atom p ∈ [a]) := by
  rintro ⟨p, hp, _⟩
  exact not_atom_mem_boxes Γ p hp

/-- **Even the pure restriction `Δ = []` of rule `4` is not invertible.**  The
context `[⊥]` derives `[⊥] ⇒ □p` by `botL`, while the `4`-premise
`boxes [⊥] ⇒ [p]`, i.e. `⇒ p`, is not derivable.  So emptying the side context
does not restore invertibility: the failure is caused by a non-boxed formula
(`⊥`) making the context explosive, not by the side context. -/
theorem four_not_invertible_pure :
    ¬ (∀ {Γ : List Formula} {a : Formula},
        GDeriv Γ [Formula.box a] → GDeriv (boxes Γ) [a]) := by
  intro hinv
  have hc : GDeriv [Formula.bot] [Formula.box (Formula.atom 0)] :=
    Der.botL (List.mem_cons_self : Formula.bot ∈ [Formula.bot])
  have hp := hinv hc
  have hb : boxes [Formula.bot] = [] := by decide
  rw [hb] at hp
  exact not_deriv_atom0 hp

/-! ## Candidate (b): the invertibility half of the permutative route -/

/-- **Left-implication is invertible** in the cut-free calculus: from a
derivation of the conclusion `Γ ⇒ Δ` (with `a → b` in `Γ`) the `impL` premisses
`Γ ⇒ a, Δ` and `b, Γ ⇒ Δ` are recovered by weakening. -/
theorem impL_invertible {Γ Δ : List Formula} {a b : Formula}
    (h : GDeriv Γ Δ) (hm : Formula.imp a b ∈ Γ) :
    GDeriv Γ (a :: Δ) ∧ GDeriv (b :: Γ) Δ :=
  ⟨h.mono (fun _ hx => hx) (fun _ hx => List.mem_cons_of_mem a hx),
   h.mono (fun _ hx => List.mem_cons_of_mem b hx) (fun _ hx => hx)⟩

/-- **Right-implication is invertible** in the cut-free calculus: the `impR`
premise `a, Γ ⇒ b, Δ` is recovered from `Γ ⇒ Δ` by weakening. -/
theorem impR_invertible {Γ Δ : List Formula} {a b : Formula}
    (h : GDeriv Γ Δ) (hm : Formula.imp a b ∈ Δ) :
    GDeriv (a :: Γ) (b :: Δ) :=
  h.mono (fun _ hx => List.mem_cons_of_mem a hx) (fun _ hx => List.mem_cons_of_mem b hx)

/-- **The `T` rule is invertible** in the cut-free calculus: the `T` premise
`a, Γ ⇒ Δ` is recovered from `Γ ⇒ Δ` by weakening. -/
theorem t_invertible {Γ Δ : List Formula} {a : Formula}
    (h : GDeriv Γ Δ) (hm : Formula.box a ∈ Γ) :
    GDeriv (a :: Γ) Δ :=
  h.mono (fun _ hx => List.mem_cons_of_mem a hx) (fun _ hx => hx)

end Scripture.Vedic.GbMDL