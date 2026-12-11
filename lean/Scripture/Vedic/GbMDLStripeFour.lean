import Scripture.Vedic.GbMDLCutStripe

/-!
# Layer 3 — GbMDL: the weight-ten stripe on the closable family — `(1,3)` and `(3,1)`

`Scripture.Vedic.GbMDLCutStripe` closes the weight-nine stripe
(`settled_of_weight_le_nine`) and lifts the residual floor to ten
(`cutResidual_weight_ge_ten`), leaving exactly one weight-ten shape: a cut whose
premise weights sum to four (`cutResidual_premise_sum_ge_four`), i.e. one of the
pairs `(1,3)`, `(2,2)`, `(3,1)`.  This module **decides the light-premise pairs**
— `(1,3)` and `(3,1)` — and names, kernel-checked, the exact family that
survives.

## §1. The mechanism: redundancy of the cut formula

A `RelocStep` at a cut node `cut u v` needs a **same-conclusion** cut-free
derivation of `Γ ⊢ Δ` that is lighter than the node, transports `SatCl` and
`NoCopyAll`, and is itself settled.  The uniform source of such a derivant is the
*re-firing* of a premise's last rule at the cut's conclusion, which needs the
premise's conclusion contexts to be **contained** in the cut's — `CtxLe` in the
direction of `GbMDLPromote`.  A leaf premise supplies exactly that:

* **Left leaf.**  `u = ax` carries `atom p ∈ Γ` and `atom p ∈ a :: Δ`.  If
  `atom p ∈ Δ` the conclusion is closed.  Otherwise the cut formula *is* `atom p`,
  and since `atom p ∈ Γ` the contexts `atom p :: Γ` and `Γ` have the same
  members: `CtxLe (atom p :: Γ) Δ Γ Δ`.  So `v`'s last rule re-fires at `Γ ⊢ Δ`:
  `reloc_sImpL` / `reloc_sImpR` / `reloc_sT` of `GbMDLPromote` weaken the premise
  contexts and keep the explicit tails verbatim, while `4`, `D₁`, `D₂` and `Mon`
  re-fire directly because their premises never read the right context.  The
  derivant has `v`'s own cut count and size, hence `weight` exactly `weight v`,
  and is cut-free because `weight v ≤ 3` forces `cutCount v = 0`.  (The
  other left leaf, `botL`, closes the conclusion outright.)  **The `(1,3)` pair is
  empty.**
* **Right leaf, `ax`.**  `v = ax` carries `atom q ∈ a :: Γ` and `atom q ∈ Δ`.  If
  `atom q ∈ Γ` the conclusion is closed; otherwise the cut formula is `atom q`,
  and `atom q ∈ Δ` gives `CtxLe Γ (atom q :: Δ) Γ Δ`, so `u`'s last rule
  re-fires at `Γ ⊢ Δ`.  **The `(3,1)` pair with an initial right premise is
  empty.**
* **Right leaf, `botL`.**  `v = botL` carries `⊥ ∈ a :: Γ`.  If `⊥ ∈ Γ` the
  conclusion is closed.  Otherwise `a = ⊥` and `u : Γ ⊢ ⊥ :: Δ`, while the
  redundancy `⊥ ∈ Δ` is *not* available.  The re-firing still works for the rules
  whose premises do not read the right context — `4`, `D₁`, `D₂`, `Mon`, and `→R`
  when its explicit tail avoids `⊥` — and fails for the three whose premises
  carry it: `→L`, `T`, and `→R` with `⊥` in its tail.  Those three are exactly
  the obstruction rows of `GbMDLDeepUse` §4
  (`deep_left_sImpL_commutation_obstructed`,
  `deep_left_sT_commutation_obstructed`,
  `deep_right_sImpR_commutation_obstructed`): the commuting merge re-fires the
  rule at a tail that contains the other premise's context, and the carried
  component is lost.

## §2. The result

`Obstructed u v` names the exact surviving family: the `(2,2)` pair
(`pairTwoTwo`) and the three `⊥`-head rules of the `(3,1)` pair (`botImpL`,
`botT`, `botImpR`).  `Obstructed` is a *sufficient* description of the shapes at
which the uniform re-firing has no redundancy to consume: it is reached by the
dichotomy exactly in the `Or.inr` case (so a `⊥`-headed pair with `⊥ ∈ Γ` is
settled by closedness and never lands there), and all four of its shapes are
inhabited: `obstructed_openCut` (`pairTwoTwo`), `botImpL_witness_weights`
(`botImpL`), `obstructed_botT_inhabited` (`botT`), and
`obstructed_botImpR_inhabited` (`botImpR`).  The scale turns into the stripe:

* `settled_or_obstructed_of_premise_sum_le_four` — **the rung's classification**:
  every cut whose premise weights sum to at most four is settled or obstructed.
* `settled_of_premise_sum_le_four_of_not_obstructed` — the rung on the closable
  family: `¬ Obstructed` plus premise sum `≤ 4` gives `Settled`.
* `settled_of_weight_le_ten_of_not_obstructed` — the weight form: every cut of
  weight at most ten outside the family is settled, since
  `weight (cut u v) = weight u + weight v + 6`.
* `cutResidual_obstructed_of_weight_le_ten` — **the exact boundary**: a residual
  of weight at most ten lies in `Obstructed`.  Hence `cutResidual_weights_at_ten`
  pins its premise shape to `(2,2)` or `(3,1)`.
* `cutResidual_weight_ge_eleven_of_not_obstructed` — **the floor corollary on the
  closable family**: a residual outside `Obstructed` weighs at least `11`.
* `obstructed_openCut` — the `(2,2)` half of the family is inhabited: the open
  cut's pair is in it.
* `botImpL_witness_weights` — the `(3,1)` half is inhabited too, with premise
  weights exactly `(3,1)` and a conclusion that is *not* closed
  (`not_discharge_botImpL_witness`): the remaining family is the only place a
  weight-ten residual can hide.
* `obstructed_botT_inhabited`, `obstructed_botImpR_inhabited` — the `T` and
  `→R`-with-`⊥`-tail shapes are inhabited as well, again at premise weights
  `(3,1)`.

## What remains, exactly?

1. **`pairTwoTwo` — the `(2,2)` shape is not closed.**  Both premises are
   unary-over-leaf, and each carries the cut formula in its *own* context; neither
   `CtxLe` direction is available (`not_ctxLe_cut`, `not_ctxLe_sImpR`,
   `not_ctxLe_sT`, `not_ctxLe_sD1`, `not_ctxLe_sFour` in `GbMDLPromote` refute the
   parent-shell relations, and `GbMDLPromote`'s "What remains" records that no
   rule shell supplies the weakening hypothesis at its principal).  The open cut
   `sderOpenCut` is of this shape, and it is settled only by the *supplied
   reconstruction* `derOpenCutSat`, which is not built from the cut's premises.
   Closing this family uniformly needs a device that inspects below the premises'
   roots (the `GbMDLCbB` / `GbMDLNestedCut` route) or a general reconstruction
   principle for the conclusion.
2. **`botImpL`, `botT`, `botImpR` — the `⊥`-head `(3,1)` shapes are not closed.**
   In the dichotomy's obstructed branch the cut formula is the head `⊥` of the
   right premise's left context with `⊥ ∉ Γ` (the `⊥ ∈ Γ` case is closed by
   `sCut_closed`); then `⊥ ∈ Δ` is unavailable, so the re-firing cannot drop the `⊥` that the
   cut's right context injects into the premises of `→L`, `T`, and of `→R` when
   its tail contains `⊥`.  The commuting merge is kernel-refuted in
   `GbMDLDeepUse` §4 (the merged tail carries the other premise's context and
   `NoCopyAll` fails).  The family is inhabited with premise weights `(3,1)` and
   a non-closed conclusion (`botImpL_witness_weights`); many of its instances may
   well be settled, but no uniform `RelocStep` is constructed here, and the
   dichotomy returns the family rather than a settlement for exactly these roots.
3. **The unconditional `k = 4` instance of `cutResidual_weight_ge_of_stripe` is
   therefore not claimed.**  That theorem needs *every* cut of premise sum `≤ 4`
   to be settled, i.e. it needs (1) and (2).  What is proved here is the rung on
   the complement of `Obstructed`, with the boundary exact.

## Build order

1. §1's context and weight facts (`mem_of_mem_cons_of_ne`,
   `mem_boxes_cons_of_not_box`, `boxes_atom_cons_sub`, the constructor
   disjointness lemmas, `cutCount_eq_zero_of_weight_le_three`), the family
   `Obstructed`, and the two packaging lemmas
   `settled_of_sCut_rebuilt_left` / `_right`.
2. §2's rows: `settled_of_sCut_of_left_light_of_right_three` (the `(1,3)` row),
   `settled_of_sCut_of_left_three_of_right_ax`, and
   `settled_or_obstructed_of_sCut_botL` (the `(3,1)` row).
3. §3's classification, the weight-level rung, the residual boundary, the floor
   corollary, the weight split at ten, the four inhabitation witnesses
   (`obstructed_openCut`, `botImpL_witness_weights` with
   `not_discharge_botImpL_witness`, `obstructed_botT_inhabited`,
   `obstructed_botImpR_inhabited`), and the assembly `stripe_four_exact`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile (probe-checked
with `#print axioms` for every declaration): each uses only a subset of
`[propext, Quot.sound, Classical.choice]`.

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLStripeFour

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
open Scripture.Vedic.GbMDLCutStripe

/-! ## 1. Context and weight facts -/

/-- `→` is never an atom. -/
theorem imp_ne_atom {x y : Formula} {p : Nat} : Formula.imp x y ≠ Formula.atom p := by
  intro h
  cases h

/-- `□` is never an atom. -/
theorem box_ne_atom {b : Formula} {p : Nat} : Formula.box b ≠ Formula.atom p := by
  intro h
  cases h

/-- `O(φ/ψ)` is never an atom. -/
theorem ob_ne_atom {φ ψ : Formula} {p : Nat} : Formula.ob φ ψ ≠ Formula.atom p := by
  intro h
  cases h

/-- `→` is never `⊥`. -/
theorem imp_ne_bot {x y : Formula} : Formula.imp x y ≠ Formula.bot := by
  intro h
  cases h

/-- `□` is never `⊥`. -/
theorem box_ne_bot {b : Formula} : Formula.box b ≠ Formula.bot := by
  intro h
  cases h

/-- `O(φ/ψ)` is never `⊥`. -/
theorem ob_ne_bot {φ ψ : Formula} : Formula.ob φ ψ ≠ Formula.bot := by
  intro h
  cases h

/-- An atom is never `⊥`. -/
theorem atom_ne_bot {p : Nat} : Formula.atom p ≠ Formula.bot := by
  intro h
  cases h

/-- Membership in a cons, with the head ruled out. -/
theorem mem_of_mem_cons_of_ne {a b : Formula} {Γ : List Formula} (h : a ∈ b :: Γ)
    (hne : a ≠ b) : a ∈ Γ := by
  rcases List.mem_cons.mp h with heq | hin
  · exact absurd heq hne
  · exact hin

/-- A non-boxed head does not contribute boxed formulas to a tail. -/
theorem mem_boxes_cons_of_not_box {x b : Formula} {Γ : List Formula}
    (hb : isBoxB b = false) (h : x ∈ boxes (b :: Γ)) : x ∈ boxes Γ := by
  rw [mem_boxes] at h ⊢
  refine ⟨?_, h.2⟩
  rcases List.mem_cons.mp h.1 with heq | hin
  · subst heq
    rw [hb] at h
    exact absurd h.2 (by simp)
  · exact hin

/-- `Γ₁ ⊆ Γ^□` transports across an atom-headed left context: the atom is not
boxed, so the boxed tail is unchanged. -/
theorem boxes_atom_cons_sub {Γ₁ Γ : List Formula} {p : Nat}
    (h : ∀ z ∈ Γ₁, z ∈ boxes (Formula.atom p :: Γ)) : ∀ z ∈ Γ₁, z ∈ boxes Γ :=
  fun z hz => mem_boxes_cons_of_not_box (b := Formula.atom p) rfl (h z hz)

/-- A derivation of weight at most three has no cut node: one cut already costs
`5` in `weight = 5 * cutCount + ssize`, and `ssize` is positive. -/
theorem cutCount_eq_zero_of_weight_le_three {c : Bool} {Γ Δ : List Formula}
    {t : SDer c Γ Δ} (h : weight t ≤ 3) : cutCount t = 0 := by
  have h1 := ssize_pos t
  simp only [weight] at h
  omega

/-! ## 2. The exact remaining family -/

/-- **The exact family the rung does not close.**  Four shapes:

* `pairTwoTwo` — the `(2,2)` premise pair: both premises weigh two, i.e. both are
  a single unary rule over a leaf.  This is the open cut's shape; it is settled
  there only by an independent reconstruction, never by re-firing.
* `botImpL`, `botT`, `botImpR` — the `(3,1)` pair whose right premise is `⊥L`
  **at its head** (`a = ⊥`) and whose left premise's root is one of the three
  rules whose premises carry the cut's right context: `→L`, `T`, and `→R`
  with `⊥` in its explicit tail.  These are the three rows kernel-refuted in
  `GbMDLDeepUse` §4.  When `⊥ ∈ Γ` as well, the cut conclusion is closed and the
  dichotomy settles the node (`sCut_closed`); `Obstructed` is therefore reached
  by the classification only in the `⊥ ∉ Γ` case. -/
inductive Obstructed : {Γ Δ : List Formula} → {a : Formula} →
    SDer true Γ (a :: Δ) → SDer true (a :: Γ) Δ → Prop where
  /-- The `(2,2)` pair: both premises weigh two. -/
  | pairTwoTwo {Γ Δ : List Formula} {a : Formula} (u : SDer true Γ (a :: Δ))
      (v : SDer true (a :: Γ) Δ) (hu : weight u = 2) (hv : weight v = 2) :
      Obstructed u v
  /-- `(3,1)` with `→L` over a `⊥`-headed right context: both premises of the
  `→L` carry `⊥` in their right contexts. -/
  | botImpL {Γ Δ : List Formula} {x y : Formula} {Γ₁ : List Formula}
      (hm : Formula.imp x y ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ)
      (s1 : SDer true Γ₁ (x :: Formula.bot :: Δ))
      (s2 : SDer true (y :: Γ₁) (Formula.bot :: Δ))
      (hb : Formula.bot ∈ Formula.bot :: Γ) :
      Obstructed (SDer.sImpL hm hsub s1 s2) (SDer.botL hb)
  /-- `(3,1)` with `T` over a `⊥`-headed right context: the `T` premise carries
  the `⊥`. -/
  | botT {Γ Δ : List Formula} {b : Formula} {Γ₁ : List Formula}
      (hm : Formula.box b ∈ Γ) (hsub : ∀ z ∈ Γ₁, z ∈ Γ)
      (s : SDer true (b :: Γ₁) (Formula.bot :: Δ))
      (hb : Formula.bot ∈ Formula.bot :: Γ) :
      Obstructed (SDer.sT hm hsub s) (SDer.botL hb)
  /-- `(3,1)` with `→R` whose explicit tail carries `⊥`. -/
  | botImpR {Γ Δ : List Formula} {x y : Formula} {Δ₁ : List Formula}
      (hm : Formula.imp x y ∈ Formula.bot :: Δ) (hsub : ∀ z ∈ Δ₁, z ∈ Formula.bot :: Δ)
      (hbTail : Formula.bot ∈ Δ₁)
      (s : SDer true (x :: Γ) (y :: Δ₁))
      (hb : Formula.bot ∈ Formula.bot :: Γ) :
      Obstructed (SDer.sImpR hm hsub s) (SDer.botL hb)

/-! ## 3. Packaging: a cut-free no-heavier re-firing settles the node -/

/-- **Rebuilding the cut on its left premise.**  A same-conclusion derivation `w`
of the cut's conclusion that is no heavier than `u`, transports `SatCl` and
`NoCopyAll` from `u`, and is cut-free settles the node: `w` is the relocation
target and `settled_of_cutfree` settles it. -/
theorem settled_of_sCut_rebuilt_left {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    {w : SDer true Γ Δ} (hw : weight w ≤ weight u) (hsat : SatCl u → SatCl w)
    (hnc : ∀ S : List Formula, NoCopyAll S u → NoCopyAll S w) (hcut : cutCount w = 0) :
    Settled (SDer.sCut hc u v) := by
  refine .sCut_rebuilt hc u v ⟨w, ?_, ?_, ?_⟩ (settled_of_cutfree w hcut)
  · rw [weight_sCut]
    have hv := weight_ge_one v
    omega
  · intro hs
    have h' := hs
    simp only [SatCl] at h'
    exact hsat h'.2.1
  · intro S hs
    exact hnc S ((noCopyAll_cut_iff hc u v).mp hs).1

/-- **Rebuilding the cut on its right premise**, dually. -/
theorem settled_of_sCut_rebuilt_right {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    {w : SDer true Γ Δ} (hw : weight w ≤ weight v) (hsat : SatCl v → SatCl w)
    (hnc : ∀ S : List Formula, NoCopyAll S v → NoCopyAll S w) (hcut : cutCount w = 0) :
    Settled (SDer.sCut hc u v) := by
  refine .sCut_rebuilt hc u v ⟨w, ?_, ?_, ?_⟩ (settled_of_cutfree w hcut)
  · rw [weight_sCut]
    have hu := weight_ge_one u
    omega
  · intro hs
    have h' := hs
    simp only [SatCl] at h'
    exact hsat h'.2.2
  · intro S hs
    exact hnc S ((noCopyAll_cut_iff hc u v).mp hs).2

/-! ## 4. The `(1,3)` row: a leaf left premise against a `weight ≤ 3` right
premise -/

/-- **The `(1,3)` row is empty.**  A cut with a leaf left premise and a right
premise of weight at most three is settled: the cut formula is redundant in the
premise's context (`atom p ∈ Γ`), which is exactly the `CtxLe` its last rule
needs, and the rule re-fires at the cut's own conclusion. -/
theorem settled_of_sCut_of_left_light_of_right_three {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    (hu : weight u ≤ 1) (hv : weight v ≤ 3) : Settled (SDer.sCut hc u v) := by
  rcases eq_ax_or_botL_of_weight_le_one u hu with ⟨p, hp, hq, rfl⟩ | ⟨hb, rfl⟩
  · by_cases hΔ : Formula.atom p ∈ Δ
    · exact .sCut_closed hc (.ax hp hΔ) _ _
    · have ha : a = Formula.atom p := by
        rcases List.mem_cons.mp hq with h' | h'
        · exact h'.symm
        · exact absurd h' hΔ
      subst ha
      have hcutv : cutCount v = 0 := cutCount_eq_zero_of_weight_le_three hv
      have hctx : CtxLe (Formula.atom p :: Γ) Δ Γ Δ :=
        ⟨fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hp
          · exact hz, fun z hz => hz⟩
      cases v with
      | ax h1 h2 =>
          rcases List.mem_cons.mp h1 with heq | hin
          · exact (hΔ (heq ▸ h2)).elim
          · exact .sCut_closed hc (.ax hin h2) _ _
      | botL hb' =>
          exact .sCut_closed hc (.botL (hctx.left _ hb')) _ _
      | sImpL hm hsub s1 s2 =>
          have hm' := mem_of_mem_cons_of_ne hm imp_ne_atom
          refine settled_of_sCut_rebuilt_right (u := .ax hp hq)
            (w := reloc_sImpL hm' hsub s1 s2 hctx) ?_ ?_ ?_ ?_
          · have h1 := cutCount_reloc_sImpL hm' hm hsub s1 s2 hctx
            have h2 := ssize_reloc_sImpL hm' hm hsub s1 s2 hctx
            simp only [weight]
            omega
          · intro hcl
            exact (satCl_reloc_sImpL hm' hm hsub s1 s2 hctx).mpr hcl
          · intro S hnc
            exact (noCopyAll_reloc_sImpL hm' hm hsub s1 s2 hctx S).mpr hnc
          · rw [cutCount_reloc_sImpL hm' hm hsub s1 s2 hctx]
            exact hcutv
      | sImpR hm hsub s =>
          refine settled_of_sCut_rebuilt_right (u := .ax hp hq)
            (w := reloc_sImpR hm hsub s hctx) ?_ ?_ ?_ ?_
          · have h1 := cutCount_reloc_sImpR hm hm hsub s hctx
            have h2 := ssize_reloc_sImpR hm hm hsub s hctx
            simp only [weight]
            omega
          · intro hcl
            exact (satCl_reloc_sImpR hm hm hsub s hctx).mpr hcl
          · intro S hnc
            exact (noCopyAll_reloc_sImpR hm hm hsub s hctx S).mpr hnc
          · rw [cutCount_reloc_sImpR hm hm hsub s hctx]
            exact hcutv
      | sFour hm hsub s =>
          have hsub' := boxes_atom_cons_sub hsub
          refine settled_of_sCut_rebuilt_right (u := .ax hp hq)
            (w := SDer.sFour hm hsub' s) ?_ ?_ ?_ ?_
          · simp only [weight, cutCount_sFour, ssize_sFour] <;> omega
          · intro hcl
            simpa only [SatCl] using hcl
          · intro S hnc a ha
            simpa only [noCopy_sFour_iff] using hnc a ha
          · simpa only [cutCount_sFour] using hcutv
      | sT hm hsub s =>
          have hm' := mem_of_mem_cons_of_ne hm box_ne_atom
          refine settled_of_sCut_rebuilt_right (u := .ax hp hq)
            (w := reloc_sT hm' hsub s hctx) ?_ ?_ ?_ ?_
          · have h1 := cutCount_reloc_sT hm' hm hsub s hctx
            have h2 := ssize_reloc_sT hm' hm hsub s hctx
            simp only [weight]
            omega
          · intro hcl
            exact (satCl_reloc_sT hm' hm hsub s hctx).mpr hcl
          · intro S hnc
            exact (noCopyAll_reloc_sT hm' hm hsub s hctx S).mpr hnc
          · rw [cutCount_reloc_sT hm' hm hsub s hctx]
            exact hcutv
      | sMon h1 h2 hsub s1 s2 s3 =>
          have h1' := mem_of_mem_cons_of_ne h1 ob_ne_atom
          have hsub' := boxes_atom_cons_sub hsub
          refine settled_of_sCut_rebuilt_right (u := .ax hp hq)
            (w := SDer.sMon h1' h2 hsub' s1 s2 s3) ?_ ?_ ?_ ?_
          · simp only [weight, cutCount_sMon, ssize_sMon] <;> omega
          · intro hcl
            simpa only [SatCl] using hcl
          · intro S hnc a ha
            simpa only [noCopy_sMon_iff] using hnc a ha
          · simpa only [cutCount_sMon] using hcutv
      | sD1 h1 hsub s =>
          have h1' := mem_of_mem_cons_of_ne h1 ob_ne_atom
          have hsub' := boxes_atom_cons_sub hsub
          refine settled_of_sCut_rebuilt_right (u := .ax hp hq)
            (w := SDer.sD1 (Δ := Δ) h1' hsub' s) ?_ ?_ ?_ ?_
          · simp only [weight, cutCount_sD1, ssize_sD1] <;> omega
          · intro hcl
            simpa only [SatCl] using hcl
          · intro S hnc a ha
            simpa only [noCopy_sD1_iff] using hnc a ha
          · simpa only [cutCount_sD1] using hcutv
      | sD2 h1 h2 hsub s1 s2 s3 =>
          have h1' := mem_of_mem_cons_of_ne h1 ob_ne_atom
          have h2' := mem_of_mem_cons_of_ne h2 ob_ne_atom
          have hsub' := boxes_atom_cons_sub hsub
          refine settled_of_sCut_rebuilt_right (u := .ax hp hq)
            (w := SDer.sD2 (Δ := Δ) h1' h2' hsub' s1 s2 s3) ?_ ?_ ?_ ?_
          · simp only [weight, cutCount_sD2, ssize_sD2] <;> omega
          · intro hcl
            simpa only [SatCl] using hcl
          · intro S hnc a ha
            simpa only [noCopy_sD2_iff] using hnc a ha
          · simpa only [cutCount_sD2] using hcutv
      | sCut hc' s1 s2 =>
          rw [weight_sCut] at hv
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          omega
  · exact .sCut_closed hc (.botL hb) _ _

/-! ## 5. The `(3,1)` row: a `weight ≤ 3` left premise against a leaf right
premise -/

/-- **`(3,1)` with an initial right premise is empty.**  The right premise's
witness atom lies in `Δ`, so the cut formula is redundant on the right and the
left premise's last rule re-fires at the cut's conclusion. -/
theorem settled_of_sCut_of_left_three_of_right_ax {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ)) {q : Nat}
    {h1 : Formula.atom q ∈ a :: Γ} {h2 : Formula.atom q ∈ Δ} (hu : weight u ≤ 3) :
    Settled (SDer.sCut hc u (SDer.ax h1 h2)) := by
  by_cases hΓ : Formula.atom q ∈ Γ
  · exact .sCut_closed hc (.ax hΓ h2) _ _
  · have ha : a = Formula.atom q := by
      rcases List.mem_cons.mp h1 with h' | h'
      · exact h'.symm
      · exact absurd h' hΓ
    subst ha
    have hcut : cutCount u = 0 := cutCount_eq_zero_of_weight_le_three hu
    have hctx : CtxLe Γ (Formula.atom q :: Δ) Γ Δ :=
      ⟨fun z hz => hz, fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h2
        · exact hz⟩
    cases u with
    | ax hp hq =>
        rcases List.mem_cons.mp hq with heq | hin
        · exact (hΓ (heq ▸ hp)).elim
        · exact .sCut_closed hc (.ax hp hin) _ _
    | botL hb =>
        exact .sCut_closed hc (.botL hb) _ _
    | sImpL hm hsub s1 s2 =>
        refine settled_of_sCut_rebuilt_left (v := .ax h1 h2)
          (w := reloc_sImpL hm hsub s1 s2 hctx) ?_ ?_ ?_ ?_
        · have hc1 := cutCount_reloc_sImpL hm hm hsub s1 s2 hctx
          have hs1 := ssize_reloc_sImpL hm hm hsub s1 s2 hctx
          simp only [weight]
          omega
        · intro hcl
          exact (satCl_reloc_sImpL hm hm hsub s1 s2 hctx).mpr hcl
        · intro S hnc
          exact (noCopyAll_reloc_sImpL hm hm hsub s1 s2 hctx S).mpr hnc
        · rw [cutCount_reloc_sImpL hm hm hsub s1 s2 hctx]
          exact hcut
    | sImpR hm hsub s =>
        have hm' := mem_of_mem_cons_of_ne hm imp_ne_atom
        refine settled_of_sCut_rebuilt_left (v := .ax h1 h2)
          (w := reloc_sImpR hm' hsub s hctx) ?_ ?_ ?_ ?_
        · have hc1 := cutCount_reloc_sImpR hm' hm hsub s hctx
          have hs1 := ssize_reloc_sImpR hm' hm hsub s hctx
          simp only [weight]
          omega
        · intro hcl
          exact (satCl_reloc_sImpR hm' hm hsub s hctx).mpr hcl
        · intro S hnc
          exact (noCopyAll_reloc_sImpR hm' hm hsub s hctx S).mpr hnc
        · rw [cutCount_reloc_sImpR hm' hm hsub s hctx]
          exact hcut
    | sFour hm hsub s =>
        have hm' := mem_of_mem_cons_of_ne hm box_ne_atom
        refine settled_of_sCut_rebuilt_left (v := .ax h1 h2)
          (w := SDer.sFour hm' hsub s) ?_ ?_ ?_ ?_
        · simp only [weight, cutCount_sFour, ssize_sFour] <;> omega
        · intro hcl
          simpa only [SatCl] using hcl
        · intro S hnc a ha
          simpa only [noCopy_sFour_iff] using hnc a ha
        · simpa only [cutCount_sFour] using hcut
    | sT hm hsub s =>
        refine settled_of_sCut_rebuilt_left (v := .ax h1 h2)
          (w := reloc_sT hm hsub s hctx) ?_ ?_ ?_ ?_
        · have hc1 := cutCount_reloc_sT hm hm hsub s hctx
          have hs1 := ssize_reloc_sT hm hm hsub s hctx
          simp only [weight]
          omega
        · intro hcl
          exact (satCl_reloc_sT hm hm hsub s hctx).mpr hcl
        · intro S hnc
          exact (noCopyAll_reloc_sT hm hm hsub s hctx S).mpr hnc
        · rw [cutCount_reloc_sT hm hm hsub s hctx]
          exact hcut
    | sMon h1' h2' hsub s1 s2 s3 =>
        have h2'' := mem_of_mem_cons_of_ne h2' ob_ne_atom
        refine settled_of_sCut_rebuilt_left (v := .ax h1 h2)
          (w := SDer.sMon h1' h2'' hsub s1 s2 s3) ?_ ?_ ?_ ?_
        · simp only [weight, cutCount_sMon, ssize_sMon] <;> omega
        · intro hcl
          simpa only [SatCl] using hcl
        · intro S hnc a ha
          simpa only [noCopy_sMon_iff] using hnc a ha
        · simpa only [cutCount_sMon] using hcut
    | sD1 h1' hsub s =>
        refine settled_of_sCut_rebuilt_left (v := .ax h1 h2)
          (w := SDer.sD1 (Δ := Δ) h1' hsub s) ?_ ?_ ?_ ?_
        · simp only [weight, cutCount_sD1, ssize_sD1] <;> omega
        · intro hcl
          simpa only [SatCl] using hcl
        · intro S hnc a ha
          simpa only [noCopy_sD1_iff] using hnc a ha
        · simpa only [cutCount_sD1] using hcut
    | sD2 h1' h2' hsub s1 s2 s3 =>
        refine settled_of_sCut_rebuilt_left (v := .ax h1 h2)
          (w := SDer.sD2 (Δ := Δ) h1' h2' hsub s1 s2 s3) ?_ ?_ ?_ ?_
        · simp only [weight, cutCount_sD2, ssize_sD2] <;> omega
        · intro hcl
          simpa only [SatCl] using hcl
        · intro S hnc a ha
          simpa only [noCopy_sD2_iff] using hnc a ha
        · simpa only [cutCount_sD2] using hcut
    | sCut hc' s1 s2 =>
        rw [weight_sCut] at hu
        have h1' := weight_ge_one s1
        have h2' := weight_ge_one s2
        omega

/-- The `→R` row of the `⊥L`-headed `(3,1)` pair.  A `⊥` in the explicit tail is
the obstruction (`botImpR`); a `⊥`-free tail is contained in the cut's right
context, so `→R` re-fires at the cut's conclusion with the same premise. -/
theorem settled_or_obstructed_of_sCut_botL_sImpR {Γ Δ : List Formula} {x y : Formula}
    {Δ₁ : List Formula} {hc : (true : Bool) = true} {hb : Formula.bot ∈ Formula.bot :: Γ}
    (hm : Formula.imp x y ∈ Formula.bot :: Δ)
    (hsub : ∀ z ∈ Δ₁, z ∈ Formula.bot :: Δ) (s : SDer true (x :: Γ) (y :: Δ₁))
    (hu : weight (SDer.sImpR hm hsub s) ≤ 3) :
    Settled (SDer.sCut hc (SDer.sImpR hm hsub s) (SDer.botL hb)) ∨
      Obstructed (a := Formula.bot) (SDer.sImpR hm hsub s) (SDer.botL hb) := by
  by_cases htail : Formula.bot ∈ Δ₁
  · exact Or.inr (.botImpR hm hsub htail s hb)
  · have hm' := mem_of_mem_cons_of_ne hm imp_ne_bot
    have hsub' : ∀ z ∈ Δ₁, z ∈ Δ := fun z hz => by
      rcases List.mem_cons.mp (hsub z hz) with heq | hin
      · exact absurd (heq ▸ hz) htail
      · exact hin
    have hcs : cutCount s = 0 :=
      cutCount_eq_zero_of_weight_le_three (by
        rw [weight_sImpR] at hu
        have h1 := weight_ge_one s
        omega)
    refine Or.inl (settled_of_sCut_rebuilt_left (v := .botL hb)
      (w := SDer.sImpR hm' hsub' s) ?_ ?_ ?_ ?_)
    · simp only [weight, cutCount_sImpR, ssize_sImpR] <;> omega
    · intro hcl
      simpa only [SatCl] using hcl
    · intro S hnc a ha
      simpa only [noCopy_sImpR_iff] using hnc a ha
    · simpa only [cutCount_sImpR] using hcs

/-- **`(3,1)` with a `⊥L` right premise at its head**: settled or exactly
obstructed.  The redundancy `⊥ ∈ Δ` fails, so the three rules whose premises read
the cut's right context are the obstruction rows; everything else re-fires. -/
theorem settled_or_obstructed_of_sCut_botL {Γ Δ : List Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (Formula.bot :: Δ))
    {hb : Formula.bot ∈ Formula.bot :: Γ} (hu : weight u ≤ 3) :
    Settled (SDer.sCut hc u (SDer.botL hb)) ∨
      Obstructed (a := Formula.bot) u (SDer.botL hb) := by
  cases u with
  | ax hp hq =>
      rcases List.mem_cons.mp hq with heq | hin
      · exact (atom_ne_bot heq).elim
      · exact Or.inl (.sCut_closed hc (.ax hp hin) _ _)
  | botL hb' =>
      exact Or.inl (.sCut_closed hc (.botL hb') _ _)
  | sImpL hm hsub s1 s2 =>
      exact Or.inr (.botImpL hm hsub s1 s2 hb)
  | sImpR hm hsub s =>
      exact settled_or_obstructed_of_sCut_botL_sImpR hm hsub s hu
  | sFour hm hsub s =>
      have hm' := mem_of_mem_cons_of_ne hm box_ne_bot
      have hcs : cutCount s = 0 :=
        cutCount_eq_zero_of_weight_le_three (by
          rw [weight_sFour] at hu
          have h1 := weight_ge_one s
          omega)
      refine Or.inl (settled_of_sCut_rebuilt_left (v := .botL hb)
        (w := SDer.sFour hm' hsub s) ?_ ?_ ?_ ?_)
      · simp only [weight, cutCount_sFour, ssize_sFour] <;> omega
      · intro hcl
        simpa only [SatCl] using hcl
      · intro S hnc a ha
        simpa only [noCopy_sFour_iff] using hnc a ha
      · simpa only [cutCount_sFour] using hcs
  | sT hm hsub s =>
      exact Or.inr (.botT hm hsub s hb)
  | sMon h1' h2' hsub s1 s2 s3 =>
      have h2'' := mem_of_mem_cons_of_ne h2' ob_ne_bot
      have hcs : cutCount (SDer.sMon h1' h2'' hsub s1 s2 s3) = 0 :=
        cutCount_eq_zero_of_weight_le_three (by
          rw [weight_sMon] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega)
      refine Or.inl (settled_of_sCut_rebuilt_left (v := .botL hb)
        (w := SDer.sMon h1' h2'' hsub s1 s2 s3) ?_ ?_ ?_ ?_)
      · simp only [weight, cutCount_sMon, ssize_sMon] <;> omega
      · intro hcl
        simpa only [SatCl] using hcl
      · intro S hnc a ha
        simpa only [noCopy_sMon_iff] using hnc a ha
      · simpa only [cutCount_sMon] using hcs
  | sD1 h1' hsub s =>
      have hcs : cutCount s = 0 :=
        cutCount_eq_zero_of_weight_le_three (by
          rw [weight_sD1] at hu
          have h1 := weight_ge_one s
          omega)
      refine Or.inl (settled_of_sCut_rebuilt_left (v := .botL hb)
        (w := SDer.sD1 (Δ := Δ) h1' hsub s) ?_ ?_ ?_ ?_)
      · simp only [weight, cutCount_sD1, ssize_sD1] <;> omega
      · intro hcl
        simpa only [SatCl] using hcl
      · intro S hnc a ha
        simpa only [noCopy_sD1_iff] using hnc a ha
      · simpa only [cutCount_sD1] using hcs
  | sD2 h1' h2' hsub s1 s2 s3 =>
      have hcs : cutCount (SDer.sD2 (Δ := Δ) h1' h2' hsub s1 s2 s3) = 0 :=
        cutCount_eq_zero_of_weight_le_three (by
          rw [weight_sD2] at hu
          have h1 := weight_ge_one s1
          have h2 := weight_ge_one s2
          have h3 := weight_ge_one s3
          omega)
      refine Or.inl (settled_of_sCut_rebuilt_left (v := .botL hb)
        (w := SDer.sD2 (Δ := Δ) h1' h2' hsub s1 s2 s3) ?_ ?_ ?_ ?_)
      · simp only [weight, cutCount_sD2, ssize_sD2] <;> omega
      · intro hcl
        simpa only [SatCl] using hcl
      · intro S hnc a ha
        simpa only [noCopy_sD2_iff] using hnc a ha
      · simpa only [cutCount_sD2] using hcs
  | sCut hc' s1 s2 =>
      rw [weight_sCut] at hu
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega

/-! ## 6. The stripe classification -/

/-- **The rung's classification**: every cut whose premise weights sum to at most
four is settled, except for the four shapes of `Obstructed`.  The `(1,3)` pair is
`settled_of_sCut_of_left_light_of_right_three`; the `(3,1)` pair is
`settled_of_sCut_of_left_three_of_right_ax` or
`settled_or_obstructed_of_sCut_botL`; the `(2,2)` pair is the obstruction. -/
theorem settled_or_obstructed_of_premise_sum_le_four {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    (h : weight u + weight v ≤ 4) :
    Settled (SDer.sCut hc u v) ∨ Obstructed u v := by
  have hu1 := weight_ge_one u
  have hv1 := weight_ge_one v
  rcases Nat.lt_or_ge (weight u) 2 with hu | hu
  · exact Or.inl (settled_of_sCut_of_left_light_of_right_three u v (by omega) (by omega))
  · rcases Nat.lt_or_ge (weight v) 2 with hv | hv
    · rcases eq_ax_or_botL_of_weight_le_one v (by omega) with ⟨q, h1, h2, rfl⟩ | ⟨hb, rfl⟩
      · exact Or.inl (settled_of_sCut_of_left_three_of_right_ax u (by omega))
      · by_cases hbot : Formula.bot ∈ Γ
        · exact Or.inl (.sCut_closed hc (.botL hbot) u _)
        · have ha : a = Formula.bot := by
            rcases List.mem_cons.mp hb with h' | h'
            · exact h'.symm
            · exact absurd h' hbot
          subst ha
          exact settled_or_obstructed_of_sCut_botL u (by omega)
    · exact Or.inr (.pairTwoTwo u v (by omega) (by omega))

/-- **The rung on the closable family**: a cut whose premise weights sum to at
most four and whose shape is not in `Obstructed` is settled. -/
theorem settled_of_premise_sum_le_four_of_not_obstructed {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} (u : SDer true Γ (a :: Δ)) (v : SDer true (a :: Γ) Δ)
    (h : weight u + weight v ≤ 4) (hno : ¬ Obstructed u v) :
    Settled (SDer.sCut hc u v) :=
  (settled_or_obstructed_of_premise_sum_le_four u v h).resolve_right hno

/-- **The weight form of the rung**: every cut of weight at most ten outside
`Obstructed` is settled.  `weight (cut u v) = weight u + weight v + 6`, so weight
`≤ 10` is premise sum `≤ 4`. -/
theorem settled_of_weight_le_ten_of_not_obstructed {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 10) (hno : ¬ Obstructed u v) :
    Settled (SDer.sCut hc u v) := by
  refine settled_of_premise_sum_le_four_of_not_obstructed u v ?_ hno
  rw [weight_sCut] at hw
  omega

/-! ## 7. The residual boundary and the floor -/

/-- No residual of weight at most ten lies outside the obstructed family. -/
theorem not_cutResidual_of_weight_le_ten_of_not_obstructed {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hw : weight (SDer.sCut hc u v) ≤ 10) (hno : ¬ Obstructed u v) :
    ¬ CutResidual hc u v :=
  fun hR => hR.not_settled (settled_of_weight_le_ten_of_not_obstructed hw hno)

/-- **The exact boundary**: a residual of weight at most ten is obstructed.  The
`(1,3)` pair and the `ax`-headed `(3,1)` pair are settled, so only the `(2,2)`
pair and the `⊥`-headed `(3,1)` rules survive. -/
theorem cutResidual_obstructed_of_weight_le_ten {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (hw : weight (SDer.sCut hc u v) ≤ 10) :
    Obstructed u v := by
  have hw' := hw
  rw [weight_sCut] at hw'
  rcases settled_or_obstructed_of_premise_sum_le_four u v (by omega) with hs | ho
  · exact absurd hs hR.not_settled
  · exact ho

/-- **The floor corollary on the closable family**: a residual outside
`Obstructed` weighs at least eleven — the threshold moves from ten to eleven
wherever the rung applies. -/
theorem cutResidual_weight_ge_eleven_of_not_obstructed {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (hno : ¬ Obstructed u v) :
    11 ≤ weight (SDer.sCut hc u v) :=
  Nat.le_of_not_lt fun hlt =>
    hR.not_settled (settled_of_weight_le_ten_of_not_obstructed (by omega) hno)

/-- The obstructed pair's weights at the weight-ten boundary are pinned: `(2,2)`
for the two-sided family and `(3,1)` for the `⊥L`-headed one. -/
theorem obstructed_premise_weights {Γ Δ : List Formula} {a : Formula}
    {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ} (h : Obstructed u v)
    (hsum : weight u + weight v = 4) :
    (weight u = 2 ∧ weight v = 2) ∨ (weight u = 3 ∧ weight v = 1) := by
  cases h with
  | pairTwoTwo u v hu hv => exact Or.inl ⟨hu, hv⟩
  | botImpL hm hsub s1 s2 hb =>
      refine Or.inr ⟨?_, weight_botL⟩
      rw [weight_sImpL]
      rw [weight_sImpL] at hsum
      rw [weight_botL] at hsum
      have h1 := weight_ge_one s1
      have h2 := weight_ge_one s2
      omega
  | botT hm hsub s hb =>
      refine Or.inr ⟨?_, weight_botL⟩
      rw [weight_sT]
      rw [weight_sT] at hsum
      rw [weight_botL] at hsum
      have h1 := weight_ge_one s
      omega
  | botImpR hm hsub htail s hb =>
      refine Or.inr ⟨?_, weight_botL⟩
      rw [weight_sImpR]
      rw [weight_sImpR] at hsum
      rw [weight_botL] at hsum
      have h1 := weight_ge_one s
      omega

/-- **The boundary's premise shape**: a residual of weight at most ten has premise
weights `(2,2)` or `(3,1)` — the `(1,3)` shape is gone. -/
theorem cutResidual_weights_at_ten {Γ Δ : List Formula} {a : Formula}
    {hc : (true : Bool) = true} {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ}
    (hR : CutResidual hc u v) (hw : weight (SDer.sCut hc u v) ≤ 10) :
    (weight u = 2 ∧ weight v = 2) ∨ (weight u = 3 ∧ weight v = 1) := by
  have h4 := cutResidual_premise_sum_ge_four hR
  have hw' := hw
  rw [weight_sCut] at hw'
  have hsum : weight u + weight v = 4 := by omega
  exact obstructed_premise_weights (cutResidual_obstructed_of_weight_le_ten hR hw) hsum

/-- The remaining family is inhabited: the open cut's two weight-two premises are
in `Obstructed`. -/
theorem obstructed_openCut :
    Obstructed (a := Formula.atom 0) sderOpenCutLeft sderOpenCutRight :=
  .pairTwoTwo sderOpenCutLeft sderOpenCutRight openCut_premise_weights.1
    openCut_premise_weights.2

/-- **The weight-ten stripe, assembled**: the classification of every cut of
premise sum at most four, the rung on the closable family (both in premise-sum and
in weight form), the absence of residuals outside the family at weight at most
ten, the floor at eleven on the family, and the pinned `(2,2)`/`(3,1)` boundary. -/
theorem stripe_four_exact :
    (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        weight u + weight v ≤ 4 → Settled (SDer.sCut hc u v) ∨ Obstructed u v) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        weight u + weight v ≤ 4 → ¬ Obstructed u v → Settled (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        weight (SDer.sCut hc u v) ≤ 10 → ¬ Obstructed u v →
          Settled (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → weight (SDer.sCut hc u v) ≤ 10 → Obstructed u v) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → ¬ Obstructed u v → 11 ≤ weight (SDer.sCut hc u v)) ∧
      (∀ {Γ Δ : List Formula} {a : Formula} {hc : (true : Bool) = true}
        {u : SDer true Γ (a :: Δ)} {v : SDer true (a :: Γ) Δ},
        CutResidual hc u v → weight (SDer.sCut hc u v) ≤ 10 →
          (weight u = 2 ∧ weight v = 2) ∨ (weight u = 3 ∧ weight v = 1)) :=
  ⟨fun h => settled_or_obstructed_of_premise_sum_le_four _ _ h,
    fun h hno => settled_of_premise_sum_le_four_of_not_obstructed _ _ h hno,
    fun hw hno => settled_of_weight_le_ten_of_not_obstructed hw hno,
    fun hR hw => cutResidual_obstructed_of_weight_le_ten hR hw,
    fun hR hno => cutResidual_weight_ge_eleven_of_not_obstructed hR hno,
    fun hR hw => cutResidual_weights_at_ten hR hw⟩


/-- A concrete `⊥`-headed `(3,1)` pair: `Γ = [atom 0, atom 0 → atom 4]`,
`Δ = [atom 4]`, the left premise is `→L` over two initial sequents whose witness
atom is the `→L`'s own antecedent, the right premise is `⊥L` at the head. -/
theorem obstructed_botImpL_inhabited :
    ∃ (u : SDer true [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)]
          (Formula.bot :: [Formula.atom 4]))
      (v : SDer true
          (Formula.bot :: [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
          [Formula.atom 4]),
      Obstructed u v :=
  ⟨SDer.sImpL (Γ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
      (Δ := Formula.bot :: [Formula.atom 4]) (Γ₁ := [Formula.atom 0]) (x := Formula.atom 0)
      (y := Formula.atom 4)
      (by decide)
      (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · simp at hz)
      (SDer.ax (p := 0) (Γ := [Formula.atom 0])
        (Δ := Formula.atom 0 :: Formula.bot :: [Formula.atom 4]) (by decide) (by decide))
      (SDer.ax (p := 4) (Γ := Formula.atom 4 :: [Formula.atom 0])
        (Δ := Formula.bot :: [Formula.atom 4]) (by decide) (by decide)),
    SDer.botL
      (Γ := Formula.bot :: [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
      (Δ := [Formula.atom 4]) (by decide),
    .botImpL (Γ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
      (Δ := [Formula.atom 4]) (x := Formula.atom 0) (y := Formula.atom 4) (Γ₁ := [Formula.atom 0])
      (by decide) _ _ _ (by decide)⟩

/-- The witness's conclusion is not closed: the left context offers only the
atoms `0` and `4` packaged as `atom 0` and an implication, the right context only
`atom 4`, and neither `atom 0` nor `⊥` nor an `O`-formula inhabits it. -/
theorem not_discharge_botImpL_witness :
    ¬ Nonempty (Discharge true [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)]
      [Formula.atom 4]) := by
  rintro ⟨d⟩
  cases d with
  | ax hp hq =>
      simp at hp hq
      omega
  | botL hb => simp at hb
  | d1bot hm => simp at hm
  | tbot hm => simp at hm
  | monbot h1 h2 => simp at h1
  | d2bot h1 h2 => simp at h1

/-- **The `⊥`-headed `(3,1)` obstruction is inhabited with premise weights
`(3,1)`, and its conclusion is not closed**: no `Discharge` settles the cut node
by closedness, so the remaining family is the only place a weight-ten residual
can hide once `(1,3)` and the `ax`-headed `(3,1)` are gone. -/
theorem botImpL_witness_weights :
    (∃ (u : SDer true [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)]
          (Formula.bot :: [Formula.atom 4]))
        (v : SDer true
          (Formula.bot :: [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
          [Formula.atom 4]),
        Obstructed u v ∧ weight u = 3 ∧ weight v = 1) ∧
      ¬ Nonempty (Discharge true
        [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)] [Formula.atom 4]) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, not_discharge_botImpL_witness⟩
  · exact SDer.sImpL (Γ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
      (Δ := Formula.bot :: [Formula.atom 4]) (Γ₁ := [Formula.atom 0]) (x := Formula.atom 0)
      (y := Formula.atom 4)
      (by decide)
      (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact List.mem_cons_self
        · simp at hz)
      (SDer.ax (p := 0) (Γ := [Formula.atom 0])
        (Δ := Formula.atom 0 :: Formula.bot :: [Formula.atom 4]) (by decide) (by decide))
      (SDer.ax (p := 4) (Γ := Formula.atom 4 :: [Formula.atom 0])
        (Δ := Formula.bot :: [Formula.atom 4]) (by decide) (by decide))
  · exact SDer.botL
      (Γ := Formula.bot :: [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
      (Δ := [Formula.atom 4]) (by decide)
  · exact .botImpL (Γ := [Formula.atom 0, Formula.imp (Formula.atom 0) (Formula.atom 4)])
      (Δ := [Formula.atom 4]) (x := Formula.atom 0) (y := Formula.atom 4) (Γ₁ := [Formula.atom 0])
      (by decide) _ _ _ (by decide)
  · rw [weight_sImpL, weight_ax, weight_ax]
  · exact weight_botL

/-- The `botT` shape is inhabited with premise weights `(3,1)`:
`Γ = [□⊥]`, `Δ = [atom 0 → atom 0]`, the `T` premise is `→R` over an initial
sequent, and the right premise is `⊥L` at the head. -/
theorem obstructed_botT_inhabited :
    ∃ (u : SDer true [Formula.box Formula.bot]
          (Formula.bot :: [Formula.imp (Formula.atom 0) (Formula.atom 0)]))
      (v : SDer true (Formula.bot :: [Formula.box Formula.bot])
          [Formula.imp (Formula.atom 0) (Formula.atom 0)]),
      Obstructed u v ∧ weight u = 3 ∧ weight v = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact SDer.sT (Γ := [Formula.box Formula.bot])
      (Δ := Formula.bot :: [Formula.imp (Formula.atom 0) (Formula.atom 0)])
      (Γ₁ := []) (b := Formula.bot) (by decide) (by simp)
      (.sImpR (Γ := [Formula.bot])
        (Δ := Formula.bot :: [Formula.imp (Formula.atom 0) (Formula.atom 0)])
        (Δ₁ := []) (x := Formula.atom 0) (y := Formula.atom 0)
        (by decide) (by simp)
        (.ax (p := 0) (Γ := Formula.atom 0 :: Formula.bot :: [])
          (Δ := Formula.atom 0 :: []) (by decide) (by decide)))
  · exact SDer.botL (Γ := Formula.bot :: [Formula.box Formula.bot])
      (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)]) (by decide)
  · exact .botT (Γ := [Formula.box Formula.bot])
      (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 0)]) (b := Formula.bot) (Γ₁ := [])
      (by decide) (by simp) _ (by decide)
  · rw [weight_sT, weight_sImpR, weight_ax]
  · exact weight_botL

/-- The `botImpR` shape is inhabited with premise weights `(3,1)`:
`Γ = [O(⊥/atom 0)]`, `Δ = [atom 0 → atom 1]`, the `→R` premise is `D₁` over
`⊥L`, its explicit tail is `[⊥]`, and the right premise is `⊥L` at the head. -/
theorem obstructed_botImpR_inhabited :
    ∃ (u : SDer true [Formula.ob Formula.bot (Formula.atom 0)]
          (Formula.bot :: [Formula.imp (Formula.atom 0) (Formula.atom 1)]))
      (v : SDer true (Formula.bot :: [Formula.ob Formula.bot (Formula.atom 0)])
          [Formula.imp (Formula.atom 0) (Formula.atom 1)]),
      Obstructed u v ∧ weight u = 3 ∧ weight v = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact SDer.sImpR (Γ := [Formula.ob Formula.bot (Formula.atom 0)])
      (Δ := Formula.bot :: [Formula.imp (Formula.atom 0) (Formula.atom 1)])
      (Δ₁ := [Formula.bot]) (x := Formula.atom 0) (y := Formula.atom 1)
      (by decide) (by simp)
      (.sD1 (Δ := Formula.atom 1 :: [Formula.bot]) (Γ₁ := []) (φ := Formula.bot)
        (ψ := Formula.atom 0)
        (by decide) (by simp)
        (.botL (Γ := Formula.bot :: []) (Δ := []) (by decide)))
  · exact SDer.botL (Γ := Formula.bot :: [Formula.ob Formula.bot (Formula.atom 0)])
      (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 1)]) (by decide)
  · exact .botImpR (Γ := [Formula.ob Formula.bot (Formula.atom 0)])
      (Δ := [Formula.imp (Formula.atom 0) (Formula.atom 1)]) (x := Formula.atom 0)
      (y := Formula.atom 1) (Δ₁ := [Formula.bot])
      (by decide) (by simp) (by decide) _ (by decide)
  · rw [weight_sImpR, weight_sD1, weight_botL]
  · exact weight_botL
end Scripture.Vedic.GbMDLStripeFour
