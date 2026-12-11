import Scripture.Vedic.GbMDLCutResidual

/-!
# Layer 3 — GbMDL: the weight-nine stripe is empty — every cut with a light premise is settled

`Scripture.Vedic.GbMDLCutResidual` raises the residual floor to eight
(`settled_of_weight_le_eight`) and isolates the first open stripe: a cut node of
weight at least `9`.  This module **closes that stripe**: every cut node of
weight at most nine is settled, so no residual lives at weight nine and the
threshold moves to ten.  The proof is not a search but a shape theorem.

## §1. The shape of a light premise

`weight t = 5 * cutCount t + ssize t` and `ssize` is at least one, so a cut of
weight `9 = 2 + 1 + 6` has one premise of weight at most `2` and the other of
weight `1` (`weight_ge_one`).  A derivation of weight at most `2` is a leaf
(`sCut` adds `8`, `sImpL` `3`, `sMon`/`sD2` `4`, so only `ax`/`botL` and the four
unary rules survive), and each unary rule is pinned down by its leaf premise.
`eq_ax_or_botL_of_weight_le_one` returns a leaf **with its atom as a named
witness**, which is what lets the case analysis below name the cut's atom
instead of leaving it implicit.

* `→R` over a leaf: the leaf is `ax` — the witness atom is at the head of the
  premise's left context, is the cut formula, or is an atom of the shared
  context — or `botL`, whose `⊥` is at the head or already in the cut's context.
* `T` over a leaf: `T`'s tail is the **plain** conclusion context (`Γ₁ ⊆ Γ`, not
  `Γ^□`), so the leaf is `ax` with `b = p` (`□p ∈ Γ`) or with the atom in `Γ₁`,
  and `botL` with `b = ⊥` (`□⊥ ∈ Γ`) or with `⊥ ∈ Γ₁`.  The `Γ₁` cases are
  already closed in the cut's conclusion context.
* `D₁` over a leaf: the leaf must be `botL` at `φ = ⊥`, because an empty right
  context is never `ax`; then `O(⊥/ψ)` is in the conclusion's left context and
  the conclusion is closed (`d1bot`).
* `4` over a leaf is **impossible**: its premise tail is a list of boxed
  formulas, so neither `ax` (no atom) nor `botL` (no `⊥`) can inhabit it —
  `not_atom_mem_boxes`, `not_bot_mem_boxes`.

Each row is closed by one of two moves, both kernel-checked below:

* the cut conclusion is closed — a `Discharge` at `Γ ⊢ Δ` — so the node is
  `Settled.sCut_closed`;
* the rule of the light premise is **re-fired at the cut's own conclusion**: the
  cut formula is dropped from the premise's context and the explicit tail is
  emptied, kept verbatim, or shrunk to the singleton `[atom r]` of the leaf's own
  witness.  An emptied tail gives an empty-tailed cut-free proof, packaged by
  `settled_of_cutfree_light`; a shrunk tail is packaged by
  `settled_of_sCut_sImpR_tail` (right premise) or
  `settled_of_sCut_left_sImpR_tail` (left premise), whose component transport is
  `noCopyAll_sImpR_tail_sub` — the component reads only the explicit tail and the
  premise.  `subset_of_subset_cons` is the list fact that collapses a tail
  `Δ₁ ⊆ a :: Δ` to `Δ₁ ⊆ Δ` whenever the principal `a` is in `Δ` (which the
  right premise supplies).

The re-firing is exactly the `RelocStep` discipline: same conclusion, strictly
smaller `weight` (the target has weight `2`, the cut at least `8`), `SatCl` from
cut-freeness, and the component transported from the cut node's own invariant —
no external promotion or inversion principle is used.

## What is proved

* `eq_ax_or_botL_of_weight_le_one` — a derivation of weight at most one is a
  leaf, with its atom exposed.
* `settled_of_cutfree_light` — a light cut-free empty-tailed proof of the cut's
  conclusion settles the cut node (`RelocStep` with `SatCl` from
  `satCl_of_cutfree` and the component from `emptyTails_noCopyAll`).
* `noCopyAll_sImpR_tail_sub` — shrinking `→R`'s explicit tail preserves
  `NoCopyAll`.
* `settled_of_sCut_sImpR_tail`, `settled_of_sCut_left_sImpR_tail` — the two
  shrunk-tail re-firings (right and left premise).
* `not_atom_mem_boxes`, `not_bot_mem_boxes`, `subset_of_subset_cons` — the list
  facts the rows consume.
* `settled_of_sCut_of_left_light` — a cut whose left premise has weight at most
  `1` and whose right premise has weight at most `2` is settled.
* `settled_of_sCut_of_right_light` — dually, left at most `2`, right at most `1`.
  The two rows cover the three weight pairs `(1,1)`, `(1,2)`, `(2,1)`.
* `settled_of_sCut_of_premise_sum_le_three` — a cut whose premise weights sum to
  at most `3` (hence weight at most `9`) is settled.
* `settled_of_weight_le_nine` — **the weight-nine stripe is empty**.
* `not_cutResidual_of_weight_le_nine`, `cutResidual_weight_ge_ten` — no residual
  at weight at most nine; **the residual threshold moves from nine to ten**.
* `cutResidual_premise_sum_ge_four` — a residual's premise weights sum to at
  least `4`, so its shape is `(1,3)`, `(2,2)` or `(3,1)`.
* `cutResidual_weight_ge_of_stripe` — **the extension mechanism**, in general
  form: if every cut node whose premise weights sum to at most `k` is settled,
  then every residual has weight at least `k + 7`.  This module is the instance
  `k = 3`; the next stripe is `k = 4`.
* `stripe_nine_exact` — the three statements assembled.
* `openCut_at_ten`, `openCut_premise_weights` — the weight-ten boundary witness:
  the open cut has weight exactly `10`, shape `(2,2)`, its conclusion is not
  closed, and it is settled by its reconstruction — the moved floor is attained
  by a *rebuilt*, not a closed, node.

## What remains, exactly

1. **The threshold is ten, and ten is not closed.**  A residual of weight ten
   needs premise weights summing to `4` (`cutResidual_premise_sum_ge_four` plus
   `weight_sCut`), i.e. one of the pairs `(1,3)`, `(2,2)`, `(3,1)`.
   The `(2,2)` pair is the open cut's shape and is settled
   (`settled_sderOpenCut`), but only by the supplied reconstruction
   `derOpenCutSat`, which is not built from the cut's premises at all — it is not
   an instance of §2's re-firing.  The `(1,3)` and `(3,1)` pairs contain a
   premise of weight three: a single `→L` over two leaves, or a unary rule over a
   unary rule.  Closing them is the same case split as §2 one level deeper, and
   it needs, in addition, the rule-permutation identities for the composite
   premise shapes: `RelocStep.promote_sImpL`, `RelocStep.promote_sImpR`,
   `RelocStep.promote_sT` and `RelocStep.promote_sCut` in `GbMDLPromote`, together
   with the boxed-rule relocations `RelocStep.promote_d1`, `RelocStep.promote_d2`,
   `RelocStep.promote_mon`, `RelocStep.promote_four` in `GbMDLInputSat`.  Where
   those do not apply, the obstruction is kernel-checked in `GbMDLDeepUse` §4
   (`deep_left_sImpL_commutation_obstructed`,
   `deep_left_sT_commutation_obstructed`,
   `deep_right_sImpR_commutation_obstructed`): the commuting reduction merges
   conclusions and loses the carried component.  The exact interface a solution
   must supply is `cutResidual_weight_ge_of_stripe` at `k = 4`: a `Settled`
   theorem for all cut nodes with premise weights summing to at most `4`,
   uniformly in the premises.
2. **No general emptiness is claimed.**  `Settled` is *not* proved to be the
   whole of `SDer`; what is proved is that its complement `CutResidual` has no
   representative below weight ten, and that any residual must have the premise
   shape `(1,3)`, `(2,2)` or `(3,1)`.  Equivalently, by
   `settled_iff_not_residual`, every weight-nine cut node lies in the class, and
   by `gderiv_of_settled` every such node's conclusion is cut-free
   `GbMDL`-derivable — the elimination is performed by the carried `RelocStep`,
   not by a global rank induction.
3. **The §2 re-firings are not a new invariant.**  Each is a concrete
   `RelocStep` at one node; they consume `NoCopyAll` exactly as
   `GbMDLOpenCut.Settled.sCut_rebuilt` demands, and they say nothing about the
   derivations *below* the premises (consistent with the class's design: a
   rebuilt cut discards its premises).  In particular the `T` row is settled
   without any boxed-tail argument — a point worth recording, since `4`, `D₁`,
   `D₂` and `Mon` *are* boxed-tail rules but `T` is not.

## Build order

1. §1's shape lemma `eq_ax_or_botL_of_weight_le_one`, the packaging lemma
   `settled_of_cutfree_light`, the tail transport `noCopyAll_sImpR_tail_sub`, the
   two re-firing lemmas `settled_of_sCut_sImpR_tail` /
   `settled_of_sCut_left_sImpR_tail`, and the list facts.
2. §2's two stripe rows: the case split over the light premise's last rule and
   its leaf subcase, closing each row by discharge or by re-firing.
3. §3's shape theorem, the stripe closure `settled_of_weight_le_nine`, the moved
   floor `cutResidual_weight_ge_ten`, the general lift
   `cutResidual_weight_ge_of_stripe`, and the boundary witnesses
   `openCut_at_ten` / `openCut_premise_weights`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile (probe-checked
with `#print axioms` for every declaration): each uses only a subset of
`[propext, Quot.sound, Classical.choice]`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLCutStripe

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLPromote
open Scripture.Vedic.GbMDLOpenCut
open Scripture.Vedic.GbMDLCutResidual

/-! ## 1. Packaging -/

/-- **A light premise is a leaf, with its atom exposed.**  A derivation of weight
at most one has `ssize ≤ 1`, so it is an initial sequent or an explosive one; the
atom is returned as a named witness so that the cut's atom can be named in the
case analysis of §2. -/
theorem eq_ax_or_botL_of_weight_le_one {Γ Δ : List Formula} (t : SDer true Γ Δ)
    (h : weight t ≤ 1) :
    (∃ (p : Nat) (hp : Formula.atom p ∈ Γ) (hq : Formula.atom p ∈ Δ), t = SDer.ax hp hq) ∨
      (∃ hb : Formula.bot ∈ Γ, t = SDer.botL hb) := by
  cases t with
  | ax hp hq => exact Or.inl ⟨_, hp, hq, rfl⟩
  | botL hb => exact Or.inr ⟨hb, rfl⟩
  | sImpL hm hsub s1 s2 =>
      rw [weight_sImpL] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega
  | sImpR hm hsub s =>
      rw [weight_sImpR] at h
      have h1 := weight_ge_one s
      omega
  | sFour hm hsub s =>
      rw [weight_sFour] at h
      have h1 := weight_ge_one s
      omega
  | sT hm hsub s =>
      rw [weight_sT] at h
      have h1 := weight_ge_one s
      omega
  | sMon hm hm' hsub s1 s2 s3 =>
      rw [weight_sMon] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      have h3 := weight_ge_one s3
      omega
  | sD1 hm hsub s =>
      rw [weight_sD1] at h
      have h1 := weight_ge_one s
      omega
  | sD2 hm hm' hsub s1 s2 s3 =>
      rw [weight_sD2] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      have h3 := weight_ge_one s3
      omega
  | sCut hc s1 s2 =>
      rw [weight_sCut] at h
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega

/-- **A light cut-free empty-tailed proof of the cut's conclusion settles the cut
node.**  It is a relocation step — `satCl_of_cutfree` for the saturation
component, `emptyTails_noCopyAll` for the component list — and its target is
settled by `settled_of_cutfree`.  The strict decrease is the caller's obligation;
in every use below the target has weight `2` and the cut at least `8`. -/
theorem settled_of_cutfree_light {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (s : SDer true Γ Δ) (hcut : cutCount s = 0) (htails : EmptyTails s)
    (hw : weight s < weight (SDer.sCut hc u v)) : Settled (SDer.sCut hc u v) :=
  .sCut_rebuilt hc u v
    { der := s
      weight_lt := hw
      satCl := fun _ => satCl_of_cutfree s hcut
      noCopyAll := fun _ _ => emptyTails_noCopyAll s htails }
    (settled_of_cutfree s hcut)

/-- Shrinking `→R`'s explicit tail preserves `NoCopyAll`: the component reads only
the tail and the premise, never the conclusion context. -/
theorem noCopyAll_sImpR_tail_sub {S Δ₁ Δ₁' : List Formula} {Γ Δ Γ' Δ' : List Formula}
    {x y x' y' : Formula} {p q : Nat}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {hm' : Formula.imp x' y' ∈ Δ'} {hsub' : ∀ z ∈ Δ₁', z ∈ Δ'}
    {h1 : Formula.atom q ∈ x :: Γ} {h2 : Formula.atom q ∈ y :: Δ₁}
    {h1' : Formula.atom p ∈ x' :: Γ'} {h2' : Formula.atom p ∈ y' :: Δ₁'}
    (hsubtail : ∀ z ∈ Δ₁', z ∈ Δ₁) :
    NoCopyAll S (SDer.sImpR (c := true) hm hsub (SDer.ax h1 h2)) →
      NoCopyAll S (SDer.sImpR (c := true) hm' hsub' (SDer.ax h1' h2')) := by
  intro h a ha
  have h' := h a ha
  simp only [NoCopy] at h' ⊢
  exact ⟨fun hz => h'.1 (hsubtail a hz), trivial⟩

/-- No atom inhabits the boxed tail `Γ^□`: its elements are boxed formulas. -/
theorem not_atom_mem_boxes {Γ : List Formula} {r : Nat}
    (h : Formula.atom r ∈ boxes Γ) : False := by
  rw [mem_boxes] at h
  simp [isBoxB] at h

/-- No `⊥` inhabits the boxed tail `Γ^□`. -/
theorem not_bot_mem_boxes {Γ : List Formula} (h : Formula.bot ∈ boxes Γ) : False := by
  rw [mem_boxes] at h
  simp [isBoxB] at h

/-- **The same-conclusion re-firing of `→R`.**  The cut formula is dropped from
the premise's left context and the initial sequent is rebuilt over a tail
contained in the original one, so the component is transported verbatim by
`noCopyAll_sImpR_tail_sub`. -/
theorem settled_of_sCut_sImpR_tail {Γ Δ : List Formula} {a x y : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)}
    {Δ₁ Δ₁' : List Formula} {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {r : Nat} {h1 : Formula.atom r ∈ x :: a :: Γ} {h2 : Formula.atom r ∈ y :: Δ₁}
    (hsubtail : ∀ z ∈ Δ₁', z ∈ Δ₁) (hsub' : ∀ z ∈ Δ₁', z ∈ Δ)
    (h1' : Formula.atom r ∈ x :: Γ) (h2' : Formula.atom r ∈ y :: Δ₁') :
    Settled (SDer.sCut hc u (SDer.sImpR hm hsub (SDer.ax h1 h2))) := by
  refine .sCut_rebuilt hc u _ ⟨.sImpR hm hsub' (.ax h1' h2'), ?_, ?_, ?_⟩ ?_
  · rw [weight_sCut]
    simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax, cutCount_botL, ssize_botL]
    omega
  · intro _
    exact satCl_of_cutfree _ (by simp)
  · intro S hS
    have hV : NoCopyAll S (SDer.sImpR hm hsub (SDer.ax h1 h2)) :=
      ((noCopyAll_cut_iff hc u (SDer.sImpR hm hsub (SDer.ax h1 h2))).mp hS).2
    exact noCopyAll_sImpR_tail_sub hsubtail hV
  · exact settled_of_cutfree _ (by simp)

/-! `Δ₁ ⊆ a :: Δ` with `a ∈ Δ` is `Δ₁ ⊆ Δ`: the principal occurrence is
already available in the conclusion context, so the tail loses nothing. -/
theorem subset_of_subset_cons {Δ₁ Δ : List Formula} {a : Formula}
    (h : ∀ z ∈ Δ₁, z ∈ a :: Δ) (ha : a ∈ Δ) : ∀ z ∈ Δ₁, z ∈ Δ := by
  intro z hz
  rcases List.mem_cons.mp (h z hz) with heq | hin
  · rw [heq]
    exact ha
  · exact hin


/-- The **left-premise** form of the re-firing: the cut's left premise is `→R`
over an initial sequent, so the reduction happens on the right context of the
cut's left premise. -/
theorem settled_of_sCut_left_sImpR_tail {Γ Δ : List Formula} {a x y : Formula}
    {hc : (true : Bool) = true} {v : SDer true (a :: Γ) Δ}
    {Δ₁ Δ₁' : List Formula} {hm : Formula.imp x y ∈ a :: Δ}
    {hsub : ∀ z ∈ Δ₁, z ∈ a :: Δ}
    {r : Nat} {h1 : Formula.atom r ∈ x :: Γ} {h2 : Formula.atom r ∈ y :: Δ₁}
    (hsubtail : ∀ z ∈ Δ₁', z ∈ Δ₁) (hm' : Formula.imp x y ∈ Δ)
    (hsub' : ∀ z ∈ Δ₁', z ∈ Δ)
    (h1' : Formula.atom r ∈ x :: Γ) (h2' : Formula.atom r ∈ y :: Δ₁') :
    Settled (SDer.sCut hc (SDer.sImpR hm hsub (SDer.ax h1 h2)) v) := by
  refine .sCut_rebuilt hc _ v ⟨.sImpR hm' hsub' (.ax h1' h2'), ?_, ?_, ?_⟩ ?_
  · rw [weight_sCut]
    simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax]
    omega
  · intro _
    exact satCl_of_cutfree _ (by simp)
  · intro S hS
    have hV : NoCopyAll S (SDer.sImpR hm hsub (SDer.ax h1 h2)) :=
      ((noCopyAll_cut_iff hc (SDer.sImpR hm hsub (SDer.ax h1 h2)) v).mp hS).1
    exact noCopyAll_sImpR_tail_sub hsubtail hV
  · exact settled_of_cutfree _ (by simp)

/-! ## 2. The two stripe rows -/

/-- **Left premise light, right premise at most two.**  Every row is closed by a
`Discharge` at the cut's conclusion or by re-firing the light premise's rule at
that conclusion; `4`'s row is impossible. -/
theorem settled_of_sCut_of_left_light {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    (hu : weight u ≤ 1) (hv : weight v ≤ 2) : Settled (SDer.sCut hc u v) := by
  rcases eq_ax_or_botL_of_weight_le_one u hu with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
  · by_cases hΔ : Formula.atom p ∈ Δ
    · exact .sCut_closed hc (.ax hp hΔ) _ _
    · have ha : a = Formula.atom p := by
        rcases List.mem_cons.mp hq with h | h
        · exact h.symm
        · exact absurd h hΔ
      subst ha
      cases v with
      | ax h1 h2 =>
          rcases List.mem_cons.mp h1 with hin | hin
          · cases hin
            exact .sCut_closed hc (.ax hp h2) _ _
          · exact .sCut_closed hc (.ax hin h2) _ _
      | botL hb =>
          rcases List.mem_cons.mp hb with hb' | hb'
          · cases hb'
          · exact .sCut_closed hc (.botL hb') _ _
      | sImpL hm hsub s1 s2 =>
          rw [weight_sImpL] at hv
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          omega
      | sImpR hm hsub s =>
          rw [weight_sImpR] at hv
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1, h2, rfl⟩ | ⟨hb, rfl⟩
          · rcases List.mem_cons.mp h1 with hx | hrest
            · cases hx
              rcases List.mem_cons.mp h2 with hy | hΔ₁
              · cases hy
                exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hm (fun z hz => by simp at hz)
                  (.ax List.mem_cons_self List.mem_cons_self)) (by simp) (by simp [EmptyTails])
                  (by rw [weight_sCut]
                      simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                        cutCount_botL, ssize_botL]
                      omega)
              · exact settled_of_sCut_sImpR_tail (u := .ax hp hq) (fun _ hz => hz) hsub
                  List.mem_cons_self (List.mem_cons_of_mem _ hΔ₁)
            · rcases List.mem_cons.mp hrest with hpa | hΓ
              · cases hpa
                rcases List.mem_cons.mp h2 with hy | hΔ₁
                · cases hy
                  exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hm (fun z hz => by simp at hz)
                    (.ax (List.mem_cons_of_mem _ hp) List.mem_cons_self)) (by simp)
                    (by simp [EmptyTails])
                    (by rw [weight_sCut]
                        simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                          cutCount_botL, ssize_botL]
                        omega)
                · exact .sCut_closed hc (.ax hp (hsub _ hΔ₁)) _ _
              · rcases List.mem_cons.mp h2 with hy | hΔ₁
                · cases hy
                  exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hm (fun z hz => by simp at hz)
                    (.ax (List.mem_cons_of_mem _ hΓ) List.mem_cons_self)) (by simp)
                    (by simp [EmptyTails])
                    (by rw [weight_sCut]
                        simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                          cutCount_botL, ssize_botL]
                        omega)
                · exact .sCut_closed hc (.ax hΓ (hsub _ hΔ₁)) _ _
          · rcases List.mem_cons.mp hb with hx | hrest
            · cases hx
              exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hm (fun z hz => by simp at hz)
                (.botL List.mem_cons_self)) (by simp) (by simp [EmptyTails])
                (by rw [weight_sCut]
                    simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                      cutCount_botL, ssize_botL]
                    omega)
            · rcases List.mem_cons.mp hrest with hpa | hΓ
              · cases hpa
              · exact .sCut_closed hc (.botL hΓ) _ _
      | sFour hm hsub s =>
          rw [weight_sFour] at hv
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1, h2, rfl⟩ | ⟨hb, rfl⟩
          · exact (not_atom_mem_boxes (hsub _ h1)).elim
          · exact (not_bot_mem_boxes (hsub _ hb)).elim
      | sT hm hsub s =>
          rcases List.mem_cons.mp hm with hb | hbΓ
          · cases hb
          · rw [weight_sT] at hv
            rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1, h2, rfl⟩ | ⟨hb, rfl⟩
            · rcases List.mem_cons.mp h1 with hb' | hr
              · cases hb'
                exact settled_of_cutfree_light (.sT (Γ₁ := []) hbΓ (fun z hz => by simp at hz)
                  (.ax List.mem_cons_self h2)) (by simp) (by simp [EmptyTails])
                  (by rw [weight_sCut]
                      simp only [weight, cutCount_sT, ssize_sT, cutCount_ax, ssize_ax]
                      omega)
              · rcases List.mem_cons.mp (hsub _ hr) with heq | hin
                · cases heq
                  exact .sCut_closed hc (.ax hp h2) _ _
                · exact .sCut_closed hc (.ax hin h2) _ _
            · rcases List.mem_cons.mp hb with hb' | hr
              · cases hb'
                exact .sCut_closed hc (.tbot (ψ := Formula.bot) hbΓ) _ _
              · rcases List.mem_cons.mp (hsub _ hr) with hbot | hin
                · cases hbot
                · exact .sCut_closed hc (.botL hin) _ _
      | sMon hm hm' hsub s1 s2 s3 =>
          rw [weight_sMon] at hv
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega
      | sD1 hm hsub s =>
          rw [weight_sD1] at hv
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1, h2, rfl⟩ | ⟨hb, rfl⟩
          · simp at h2
          · rcases List.mem_cons.mp hb with hbot | hr
            · cases hbot
              rcases List.mem_cons.mp hm with hbad | hmΓ
              · cases hbad
              · exact .sCut_closed hc (.d1bot hmΓ) _ _
            · exact (not_bot_mem_boxes (hsub _ hr)).elim
      | sD2 hm hm' hsub s1 s2 s3 =>
          rw [weight_sD2] at hv
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega
      | sCut hc' s1 s2 =>
          rw [weight_sCut] at hv
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          omega
  · exact .sCut_closed hc (.botL hb) _ _

/-- **Right premise light, left premise at most two.**  Dual to
`settled_of_sCut_of_left_light`.  Where the `→R` tail may still contain the cut
formula, the re-firing uses the singleton tail `[atom r]` of the leaf's own
witness, which is contained in both the original tail and the cut's right
context — so the component is transported (`noCopyAll_sImpR_tail_sub`) without
naming the tail list. -/
theorem settled_of_sCut_of_right_light {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    (hu : weight u ≤ 2) (hv : weight v ≤ 1) : Settled (SDer.sCut hc u v) := by
  rcases eq_ax_or_botL_of_weight_le_one v hv with ⟨q, h1, h2, rfl⟩ | ⟨hb, rfl⟩
  · by_cases hΓ : Formula.atom q ∈ Γ
    · exact .sCut_closed hc (.ax hΓ h2) _ _
    · have ha : a = Formula.atom q := by
        rcases List.mem_cons.mp h1 with h | h
        · exact h.symm
        · exact absurd h hΓ
      subst ha
      cases u with
      | ax hp hq =>
          rcases List.mem_cons.mp hq with hpq | hpq
          · cases hpq
            exact .sCut_closed hc (.ax hp h2) _ _
          · exact .sCut_closed hc (.ax hp hpq) _ _
      | botL hb' => exact .sCut_closed hc (.botL hb') _ _
      | sImpL hm hsub s1 s2 =>
          rw [weight_sImpL] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          omega
      | sImpR hm hsub s =>
          rw [weight_sImpR] at hu
          rcases List.mem_cons.mp hm with hbad | hmΔ
          · cases hbad
          · rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
            · rcases List.mem_cons.mp h1' with hx | hrest
              · cases hx
                rcases List.mem_cons.mp h2' with hy | hΔ₁
                · cases hy
                  exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hmΔ (fun z hz => by simp at hz)
                    (.ax List.mem_cons_self List.mem_cons_self)) (by simp) (by simp [EmptyTails])
                    (by rw [weight_sCut]
                        simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                          cutCount_botL, ssize_botL]
                        omega)
                · have hin : Formula.atom r ∈ Δ := by
                    rcases List.mem_cons.mp (hsub _ hΔ₁) with heq | hin
                    · rw [heq]
                      exact h2
                    · exact hin
                  refine settled_of_sCut_left_sImpR_tail (Δ₁' := [Formula.atom r])
                    (fun z hz => ?_) hmΔ (fun z hz => ?_)
                    h1' (List.mem_cons_of_mem _ List.mem_cons_self)
                  · rw [List.mem_singleton] at hz
                    rw [hz]
                    exact hΔ₁
                  · rw [List.mem_singleton] at hz
                    rw [hz]
                    exact hin
              · rcases List.mem_cons.mp h2' with hy | hΔ₁
                · cases hy
                  exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hmΔ (fun z hz => by simp at hz)
                    (.ax (List.mem_cons_of_mem _ hrest) List.mem_cons_self)) (by simp)
                    (by simp [EmptyTails])
                    (by rw [weight_sCut]
                        simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                          cutCount_botL, ssize_botL]
                        omega)
                · rcases List.mem_cons.mp (hsub _ hΔ₁) with heq | hin
                  · cases heq
                    exact absurd hrest hΓ
                  · exact .sCut_closed hc (.ax hrest hin) _ _
            · rcases List.mem_cons.mp hb' with hx | hrest
              · cases hx
                exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hmΔ (fun z hz => by simp at hz)
                  (.botL List.mem_cons_self)) (by simp) (by simp [EmptyTails])
                  (by rw [weight_sCut]
                      simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                        cutCount_botL, ssize_botL]
                      omega)
              · exact .sCut_closed hc (.botL hrest) _ _
      | sFour hm hsub s =>
          rw [weight_sFour] at hu
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
          · exact (not_atom_mem_boxes (hsub _ h1')).elim
          · exact (not_bot_mem_boxes (hsub _ hb')).elim
      | sT hm hsub s =>
          rw [weight_sT] at hu
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
          · rcases List.mem_cons.mp h1' with hb'' | hr
            · cases hb''
              rcases List.mem_cons.mp h2' with hq | hin
              · cases hq
                exact settled_of_cutfree_light (.sT (Γ₁ := []) hm (fun z hz => by simp at hz)
                  (.ax List.mem_cons_self h2)) (by simp) (by simp [EmptyTails])
                  (by rw [weight_sCut]
                      simp only [weight, cutCount_sT, ssize_sT, cutCount_ax, ssize_ax]
                      omega)
              · exact settled_of_cutfree_light (.sT (Γ₁ := []) hm (fun z hz => by simp at hz)
                  (.ax List.mem_cons_self hin)) (by simp) (by simp [EmptyTails])
                  (by rw [weight_sCut]
                      simp only [weight, cutCount_sT, ssize_sT, cutCount_ax, ssize_ax]
                      omega)
            · rcases List.mem_cons.mp h2' with hq | hin
              · cases hq
                exact absurd (hsub _ hr) hΓ
              · exact .sCut_closed hc (.ax (hsub _ hr) hin) _ _
          · rcases List.mem_cons.mp hb' with hb'' | hr
            · cases hb''
              exact .sCut_closed hc (.tbot (ψ := Formula.bot) hm) _ _
            · exact .sCut_closed hc (.botL (hsub _ hr)) _ _
      | sMon hm hm' hsub s1 s2 s3 =>
          rw [weight_sMon] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega
      | sD1 hm hsub s =>
          rw [weight_sD1] at hu
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
          · simp at h2'
          · rcases List.mem_cons.mp hb' with hb'' | hr
            · cases hb''
              exact .sCut_closed hc (.d1bot hm) _ _
            · exact (not_bot_mem_boxes (hsub _ hr)).elim
      | sD2 hm hm' hsub s1 s2 s3 =>
          rw [weight_sD2] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega
      | sCut hc' s1 s2 =>
          rw [weight_sCut] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          omega
  · rcases List.mem_cons.mp hb with hba | hΓ
    · cases hba
      cases u with
      | ax hp hq =>
          rcases List.mem_cons.mp hq with hq1 | hq2
          · cases hq1
          · exact .sCut_closed hc (.ax hp hq2) _ _
      | botL hb' => exact .sCut_closed hc (.botL hb') _ _
      | sImpL hm hsub s1 s2 =>
          rw [weight_sImpL] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          omega
      | sImpR hm hsub s =>
          rw [weight_sImpR] at hu
          rcases List.mem_cons.mp hm with hbad | hmΔ
          · cases hbad
          · rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
            · rcases List.mem_cons.mp h1' with hx | hrest
              · cases hx
                rcases List.mem_cons.mp h2' with hy | hΔ₁
                · cases hy
                  exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hmΔ (fun z hz => by simp at hz)
                    (.ax List.mem_cons_self List.mem_cons_self)) (by simp) (by simp [EmptyTails])
                    (by rw [weight_sCut]
                        simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                          cutCount_botL, ssize_botL]
                        omega)
                · have hin : Formula.atom r ∈ Δ := by
                    rcases List.mem_cons.mp (hsub _ hΔ₁) with heq | hin
                    · cases heq
                    · exact hin
                  refine settled_of_sCut_left_sImpR_tail (Δ₁' := [Formula.atom r])
                    (fun z hz => ?_) hmΔ (fun z hz => ?_)
                    h1' (List.mem_cons_of_mem _ List.mem_cons_self)
                  · rw [List.mem_singleton] at hz
                    rw [hz]
                    exact hΔ₁
                  · rw [List.mem_singleton] at hz
                    rw [hz]
                    exact hin
              · rcases List.mem_cons.mp h2' with hy | hΔ₁
                · cases hy
                  exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hmΔ (fun z hz => by simp at hz)
                    (.ax (List.mem_cons_of_mem _ hrest) List.mem_cons_self)) (by simp)
                    (by simp [EmptyTails])
                    (by rw [weight_sCut]
                        simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                          cutCount_botL, ssize_botL]
                        omega)
                · rcases List.mem_cons.mp (hsub _ hΔ₁) with heq | hin
                  · cases heq
                  · exact .sCut_closed hc (.ax hrest hin) _ _
            · rcases List.mem_cons.mp hb' with hx | hrest
              · cases hx
                exact settled_of_cutfree_light (.sImpR (Δ₁ := []) hmΔ (fun z hz => by simp at hz)
                  (.botL List.mem_cons_self)) (by simp) (by simp [EmptyTails])
                  (by rw [weight_sCut]
                      simp only [weight, cutCount_sImpR, ssize_sImpR, cutCount_ax, ssize_ax,
                        cutCount_botL, ssize_botL]
                      omega)
              · exact .sCut_closed hc (.botL hrest) _ _
      | sFour hm hsub s =>
          rw [weight_sFour] at hu
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
          · exact (not_atom_mem_boxes (hsub _ h1')).elim
          · exact (not_bot_mem_boxes (hsub _ hb')).elim
      | sT hm hsub s =>
          rw [weight_sT] at hu
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
          · rcases List.mem_cons.mp h1' with hb'' | hr
            · cases hb''
              rcases List.mem_cons.mp h2' with hbot | hin
              · cases hbot
              · exact settled_of_cutfree_light (.sT (Γ₁ := []) hm (fun z hz => by simp at hz)
                  (.ax List.mem_cons_self hin)) (by simp) (by simp [EmptyTails])
                  (by rw [weight_sCut]
                      simp only [weight, cutCount_sT, ssize_sT, cutCount_ax, ssize_ax]
                      omega)
            · rcases List.mem_cons.mp h2' with hbot | hin
              · cases hbot
              · exact .sCut_closed hc (.ax (hsub _ hr) hin) _ _
          · rcases List.mem_cons.mp hb' with hb'' | hr
            · cases hb''
              exact .sCut_closed hc (.tbot (ψ := Formula.bot) hm) _ _
            · exact .sCut_closed hc (.botL (hsub _ hr)) _ _
      | sMon hm hm' hsub s1 s2 s3 =>
          rw [weight_sMon] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega
      | sD1 hm hsub s =>
          rw [weight_sD1] at hu
          rcases eq_ax_or_botL_of_weight_le_one s (by omega) with ⟨r, h1', h2', rfl⟩ | ⟨hb', rfl⟩
          · simp at h2'
          · rcases List.mem_cons.mp hb' with hb'' | hr
            · cases hb''
              exact .sCut_closed hc (.d1bot hm) _ _
            · exact (not_bot_mem_boxes (hsub _ hr)).elim
      | sD2 hm hm' hsub s1 s2 s3 =>
          rw [weight_sD2] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega
      | sCut hc' s1 s2 =>
          rw [weight_sCut] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          omega
    · exact .sCut_closed hc (.botL hΓ) _ _

/-! ## 3. The stripe, and the moved floor -/

/-- **The shape theorem**: a cut whose premise weights sum to at most three —
hence a cut of weight at most nine — is settled.  The pair `(1,1)` is
`settled_of_weight_le_eight`; the pairs `(1,2)` and `(2,1)` are §2. -/
theorem settled_of_sCut_of_premise_sum_le_three {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    (h : weight u + weight v ≤ 3) : Settled (SDer.sCut hc u v) := by
  have h1 := weight_ge_one u
  have h2 := weight_ge_one v
  rcases Nat.lt_or_ge (weight u) 2 with hu | hu
  · exact settled_of_sCut_of_left_light u v (by omega) (by omega)
  · exact settled_of_sCut_of_right_light u v (by omega) (by omega)

/-- **The weight-nine stripe is empty.**  Every cut node of weight at most nine
is settled; the residual threshold moves to ten. -/
theorem settled_of_weight_le_nine {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 9) : Settled (SDer.sCut hc u v) := by
  refine settled_of_sCut_of_premise_sum_le_three u v ?_
  rw [weight_sCut] at hw
  omega

/-- No residual cut node has weight at most nine. -/
theorem not_cutResidual_of_weight_le_nine {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 9) : ¬ CutResidual hc u v :=
  fun hR => hR.not_settled (settled_of_weight_le_nine hw)

/-- **The residual threshold is ten**: an inhabited residual has weight at least
`10`. -/
theorem cutResidual_weight_ge_ten {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) : 10 ≤ weight (SDer.sCut hc u v) :=
  Nat.le_of_not_lt fun hlt => not_cutResidual_of_weight_le_nine (by omega) hR

/-- A residual's premise weights sum to at least four: the residual's premise
shape is `(1,3)`, `(2,2)` or `(3,1)`. -/
theorem cutResidual_premise_sum_ge_four {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) : 4 ≤ weight u + weight v := by
  have h := cutResidual_weight_ge_ten hR
  rw [weight_sCut] at h
  omega

/-- **The extension mechanism, in general form.**  If every cut node whose
premise weights sum to at most `k` is settled, then every residual has weight at
least `k + 7`.  This module proves the instance `k = 3`; the next stripe is
`k = 4` (premise pairs `(1,3)`, `(2,2)`, `(3,1)`), then `k = 5`. -/
theorem cutResidual_weight_ge_of_stripe {k : Nat}
    (H : ∀ {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
      (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ),
      weight u + weight v ≤ k → Settled (SDer.sCut hc u v))
    {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (hR : CutResidual hc u v) :
    k + 7 ≤ weight (SDer.sCut hc u v) := by
  refine Nat.le_of_not_lt fun hlt => hR.not_settled (H hc u v ?_)
  rw [weight_sCut] at hlt
  omega

/-- **The weight-nine stripe, assembled**: every cut of weight at most nine is
settled and residual-free, every residual has weight at least ten, and every
residual's premise weights sum to at least four. -/
theorem stripe_nine_exact :
    (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        weight (SDer.sCut hc u v) ≤ 9 → Settled (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → 10 ≤ weight (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → 4 ≤ weight u + weight v) :=
  ⟨fun hw => settled_of_weight_le_nine hw, fun hR => cutResidual_weight_ge_ten hR,
    fun hR => cutResidual_premise_sum_ge_four hR⟩

/-- **The moved floor is attained.**  The open cut's node has weight exactly
`10`, its conclusion is not closed, and it is settled by its reconstruction —
so the residual floor `10` is attained by a *settled* node, not vacuous. -/
theorem openCut_at_ten :
    weight sderOpenCut = 10 ∧
      (¬ Nonempty (Discharge true [] [Formula.imp (Formula.atom 0) (Formula.atom 0)])) ∧
      Settled sderOpenCut ∧
      ¬ CutResidual (a := Formula.atom 0) rfl sderOpenCutLeft sderOpenCutRight :=
  ⟨weight_sderOpenCut, not_discharge_openCut, settled_sderOpenCut, not_residual_openCut⟩

/-- The open cut is a weight-ten cut node of premise shape `(2,2)`.  This is the
shape the `k = 4` step must also cover, and it is settled only by the supplied
reconstruction `derOpenCutSat`, not by a re-firing of a premise's last rule. -/
theorem openCut_premise_weights :
    weight sderOpenCutLeft = 2 ∧ weight sderOpenCutRight = 2 := by
  constructor <;> simp [weight, sderOpenCutLeft, sderOpenCutRight]

end Scripture.Vedic.GbMDLCutStripe
