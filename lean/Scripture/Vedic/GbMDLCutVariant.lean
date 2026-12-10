import Scripture.Vedic.GbMDLMulticut

/-!
# Layer 3 — GbMDL: the box-cut permutation case, its reduction, and the rank-zero multicut

`Scripture.Vedic.GbMDLMulticut` isolates the last open step of syntactic cut
elimination for GbMDL.  A cut whose formula is a box `□b` and whose right
premise ends with rule `4` introducing `□b` cannot be permuted with a *single*
cut: rule `4` filters the left context to its boxed formulas, so the two
premises' left contexts cannot be made equal.  This module records the design
facts of the two candidate routes and kernel-checks the pieces that close.

## The `4`/`4` reduction (route: rank-indexed multicut)

* `boxes_append`, `boxes_boxes` — the boxed-context filter distributes over
  append and is idempotent.  These are the structural facts the `4`/`4` case
  needs: a boxed context is closed under itself, so a `4`-premise can be re-fed
  to rule `4` *at the boxed context*.

* `four_self_reduces` — a `4`-premise over a boxed context derives the box at
  that same boxed context: `Γ^□ ⇒ b` yields `Γ^□ ⇒ □b` by rule `4` applied at
  `Γ^□` (using `boxes_boxes`).

* `four_four_reduces`, `four_four_finish` — the principal `4`/`4` clash.  The
  multicut on `□b` between the re-pointed left `4`-premise and the right
  `4`-premise lands on the **boxed** merged context `Γ_L^□ Γ_R^□ ⇒ c`; one more
  `4` then yields the merged conclusion `Γ_L Γ_R ⇒ Δ_L Δ_R` (because `□c` is in
  `Δ_R`).  The new cut on `□b` has the same rank but strictly smaller premises,
  so the inner size induction of a rank-indexed multicut elimination applies.
  This replaces the contextual-invertibility principle, which is false.

## Two negatives that constrain any route

* `four_context_box_not_invertible` — the point left open in
  `GbMDLMulticut` is closed negatively: the contextual form of rule `4` fails
  even when the contextual formula is itself a box.  Witness: `[⊥]` derives
  `[⊥] ⇒ □p, □p` by `botL`, while `[] ⇒ □p, p` fails in the one-world m-frame.
  Hence no induction may route through "contextual invertibility of `4`", even
  for box cut formulas.

* `premise_sharing_four_unsound` — the "premise-sharing"/shadow repair of rule
  `4` (copy the principal `□a` into the premise: `Γ^□, □a ⇒ a / Γ ⇒ □a, Δ`)
  is not merely non-invertible but **unsound**: `□p ⇒ p` is valid in every
  m-frame by reflexivity (T), so the rule would derive `⇒ □p`, which fails in
  the one-world m-frame.  The Lellmann–Pattinson route therefore has to use the
  saturated rule set (cut/contraction closure of the five modal rules), not a
  single premise-sharing shadow rule.

## The rank-zero base of the strengthened invariant

* `gderiv_multicut_rank_zero` — the **context-merging** multicut on an atom or
  `⊥` is eliminable syntactically: from `Γ ⇒ a, Δ` and `a, Γ' ⇒ Δ'` obtain
  `Γ Γ' ⇒ Δ Δ'`, with `rank a = 0`.  The proof mirrors the rank-zero single-cut
  argument but merges contexts, which is the invariant the box case needs.
  `gderiv_rank_zero_cut_multicut` recovers the existing `gderiv_rank_zero_cut`
  as the special case `Γ' = Γ`, `Δ' = Δ` by weakening.

Layer: **L3**.
-/

namespace Scripture.Vedic.GbMDL

open Scripture.Vedic.BMDL

/-! ## The boxed context -/

/-- The boxed-context filter distributes over append. -/
theorem boxes_append (Γ Γ' : List Formula) : boxes (Γ ++ Γ') = boxes Γ ++ boxes Γ' := by
  unfold boxes
  exact List.filter_append Γ Γ'

/-- The boxed-context filter is idempotent: boxed contexts are closed under
themselves. -/
theorem boxes_boxes (Γ : List Formula) : boxes (boxes Γ) = boxes Γ := by
  unfold boxes
  rw [List.filter_filter]
  suffices h : (fun a => isBoxB a && isBoxB a) = isBoxB by rw [h]
  funext x
  cases x <;> rfl

/-! ## Sequents as sets -/

/-- Derivability depends only on the membership of the two contexts.  Every
rule tests membership only, so permutation, duplication and contraction are all
absorbed; this is the set-level congruence that the multicut reductions use to
match permuted contexts. -/
theorem gderiv_congr {Γ Δ Γ' Δ' : List Formula}
    (hΓ : ∀ x, x ∈ Γ ↔ x ∈ Γ') (hΔ : ∀ x, x ∈ Δ ↔ x ∈ Δ') :
    GDeriv Γ Δ ↔ GDeriv Γ' Δ' := by
  constructor
  · intro h
    exact h.mono (fun x hx => (hΓ x).mp hx) (fun x hx => (hΔ x).mp hx)
  · intro h
    exact h.mono (fun x hx => (hΓ x).mpr hx) (fun x hx => (hΔ x).mpr hx)

/-! ## The `4`/`4` reduction -/

/-- A `4`-premise over a boxed context derives the box at that same boxed
context, by rule `4` applied at `Γ^□` and `boxes_boxes`. -/
theorem four_self_reduces {Γ : List Formula} {b : Formula}
    (A : GDeriv (boxes Γ) [b]) : GDeriv (boxes Γ) [Formula.box b] := by
  have hA : GDeriv (boxes (boxes Γ)) [b] := by rwa [boxes_boxes]
  exact Der.four (Γ := boxes Γ) (Δ := [Formula.box b]) (a := b) List.mem_cons_self hA

/-- The principal `4`/`4` clash reduces to a multicut on the same box formula,
between strictly smaller derivations, with the merged **boxed** contexts. -/
theorem four_four_reduces {Γ_L Γ_R : List Formula} {b c : Formula}
    (A : GDeriv (boxes Γ_L) [b]) (B : GDeriv (Formula.box b :: boxes Γ_R) [c]) :
    GMulti (boxes Γ_L ++ boxes Γ_R) [c] := by
  have h1 : GMulti (boxes Γ_L) [Formula.box b] := GMulti.ofDer (four_self_reduces A)
  have h2 : GMulti (List.replicate 1 (Formula.box b) ++ boxes Γ_R) [c] := by
    simpa using (GMulti.ofDer B : GMulti (Formula.box b :: boxes Γ_R) [c])
  exact GMulti.multi (Formula.box b) 1 h1 h2

/-- The finishing step of the `4`/`4` reduction: from the boxed merged sequent
(the inner induction's result) the merged conclusion follows by one application
of rule `4`, since `□c` lies in the right context `Δ_R`. -/
theorem four_four_finish {Γ_L Γ_R Δ_L Δ_R : List Formula} {c : Formula}
    (hc : Formula.box c ∈ Δ_R) (D : GDeriv (boxes Γ_L ++ boxes Γ_R) [c]) :
    GDeriv (Γ_L ++ Γ_R) (Δ_L ++ Δ_R) :=
  Der.four (Γ := Γ_L ++ Γ_R) (Δ := Δ_L ++ Δ_R) (a := c)
    (List.mem_append_right _ hc)
    (by simpa [boxes_append] using D)

/-! ## The refuted contextual-invertibility principle, for box formulas too -/

/-- **The box instance of contextual rule-`4` invertibility is false.**  From a
derivation of `Γ ⇒ □b, Δ` with `□b ∈ Δ` one cannot recover `Γ^□ ⇒ □b, b`, even
when the contextual formula is a box.  The witness is `⊥` in the context:
`[⊥] ⇒ □p, □p` is derivable by `botL`, while `[] ⇒ □p, p` fails in the
one-world m-frame. -/
theorem four_context_box_not_invertible :
    ¬ (∀ {Γ Δ : List Formula} {b : Formula},
        GDeriv Γ (Formula.box b :: Δ) → Formula.box b ∈ Δ →
          GDeriv (boxes Γ) (Formula.box b :: [b])) := by
  intro H
  have hpre : GDeriv [Formula.bot]
      (Formula.box (Formula.atom 0) :: [Formula.box (Formula.atom 0)]) :=
    Der.botL (List.mem_cons_self (a := Formula.bot))
  have hmem : Formula.box (Formula.atom 0) ∈ [Formula.box (Formula.atom 0)] :=
    List.mem_cons_self
  have hcon : GDeriv (boxes [Formula.bot])
      (Formula.box (Formula.atom 0) :: [Formula.atom 0]) :=
    H (Γ := [Formula.bot]) (Δ := [Formula.box (Formula.atom 0)])
      (b := Formula.atom 0) hpre hmem
  have hb : boxes [Formula.bot] = [] := by decide
  rw [hb] at hcon
  have hs : SValid [] (Formula.box (Formula.atom 0) :: [Formula.atom 0]) :=
    Der.sound hcon
  obtain ⟨δ, hδ, hδt⟩ := hs 1 oneWorld oneWorld_mframe (fun _ _ => false) 0 (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
  rcases hδ with rfl | rfl
  · have hf : oneWorld.eval (fun _ _ => false) (Formula.box (Formula.atom 0)) 0 = true := hδt
    have hp : oneWorld.eval (fun _ _ => false) (Formula.atom 0) 0 = true :=
      (box_iff.mp hf) 0 (by rfl : oneWorld.R 0 0 = true)
    exact Bool.false_ne_true hp
  · have hf : oneWorld.eval (fun _ _ => false) (Formula.atom 0) 0 = true := hδt
    exact Bool.false_ne_true hf

/-! ## The premise-sharing shadow rule for `4` is unsound -/

/-- **The premise-sharing version of rule `4` is unsound.**  Read as
`Γ^□, □a ⇒ a / Γ ⇒ □a, Δ`, it would be sound only if validity of the premise
implied validity of the conclusion.  It does not: `□p ⇒ p` is valid in every
m-frame by reflexivity, while `⇒ □p` fails in the one-world m-frame. -/
theorem premise_sharing_four_unsound :
    ¬ (∀ {Γ Δ : List Formula} {a : Formula},
        SValid (Formula.box a :: boxes Γ) [a] → SValid Γ (Formula.box a :: Δ)) := by
  intro H
  have hpre : SValid (Formula.box (Formula.atom 0) :: boxes ([] : List Formula))
      [Formula.atom 0] := by
    intro n F hF val w hw
    have hb : F.eval val (Formula.box (Formula.atom 0)) w = true := hw _ List.mem_cons_self
    have hp : F.eval val (Formula.atom 0) w = true := (box_iff.mp hb) w (hF.refl w)
    exact ⟨Formula.atom 0, List.mem_cons_self, hp⟩
  have hcon : SValid ([] : List Formula) [Formula.box (Formula.atom 0)] :=
    H (Γ := ([] : List Formula)) (Δ := ([] : List Formula))
      (a := Formula.atom 0) hpre
  have hv : Valid (Formula.box (Formula.atom 0)) := (valid_iff_svalid _).mpr hcon
  have hf := hv 1 oneWorld oneWorld_mframe (fun _ _ => false) 0
  have hp : oneWorld.eval (fun _ _ => false) (Formula.atom 0) 0 = true :=
    (box_iff.mp hf) 0 (by rfl : oneWorld.R 0 0 = true)
  exact Bool.false_ne_true hp

/-! ## Rank-zero multicut elimination (the base of the strengthened invariant) -/

/-- Auxiliary statement for an atomic cut formula: the left premise's right
context `Δ0` is related to the cut shape `p :: Δ` only by membership, so the
cut formula may occur at any position in nested applications. -/
theorem gderiv_atom_multicut_aux (p : Nat) :
    ∀ {Γ Δ0 : List Formula}, GDeriv Γ Δ0 →
      ∀ {Δ Γ₂ Δ₂ : List Formula},
        (∀ x, x ∈ Δ0 ↔ x ∈ Formula.atom p :: Δ) →
        GDeriv (Formula.atom p :: Γ₂) Δ₂ →
        GDeriv (Γ ++ Γ₂) (Δ ++ Δ₂) := by
  intro Γ Δ0 h1
  induction h1 with
  | @ax Γ' Δ' q hq hq' =>
      intro Δ Γ₂ Δ₂ hiff h2
      by_cases hqp : Formula.atom q = Formula.atom p
      · have hqΓ : Formula.atom p ∈ Γ' := by rw [← hqp]; exact hq
        exact h2.mono
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact List.mem_append_left _ hqΓ
            · exact List.mem_append_right _ hx)
          (fun x hx => List.mem_append_right _ hx)
      · have hqΔ : Formula.atom q ∈ Δ := mem_of_mem_cons_of_ne ((hiff _).mp hq') hqp
        exact Der.ax (List.mem_append_left _ hq) (List.mem_append_left _ hqΔ)
  | botL hb =>
      intro Δ Γ₂ Δ₂ hiff h2
      exact Der.botL (List.mem_append_left _ hb)
  | @impL Γ' Δ' a b hm s1 s2 ih1 ih2 =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hiff1 : ∀ x, x ∈ a :: Δ' ↔ x ∈ Formula.atom p :: a :: Δ :=
        fun x => (mem_cons_congr (a := a) hiff x).trans (mem_cons_swap a (Formula.atom p) Δ x)
      have r1 : GDeriv (Γ' ++ Γ₂) ((a :: Δ) ++ Δ₂) := ih1 hiff1 h2
      have r2 : GDeriv ((b :: Γ') ++ Γ₂) (Δ ++ Δ₂) := ih2 hiff h2
      exact Der.impL (List.mem_append_left _ hm) r1 r2
  | @impR Γ' Δ' a b hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hiff1 : ∀ x, x ∈ b :: Δ' ↔ x ∈ Formula.atom p :: b :: Δ :=
        fun x => (mem_cons_congr (a := b) hiff x).trans (mem_cons_swap b (Formula.atom p) Δ x)
      have r : GDeriv ((a :: Γ') ++ Γ₂) ((b :: Δ) ++ Δ₂) := ih hiff1 h2
      have hmΔ : Formula.imp a b ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff _).mp hm) (not_imp_eq_atom a b p)
      exact Der.impR (List.mem_append_left _ hmΔ) r
  | @four Γ' Δ' a hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hmΔ : Formula.box a ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff _).mp hm) (not_box_eq_atom a p)
      exact Der.four (List.mem_append_left _ hmΔ)
        (s.mono (boxes_sub (fun x hx => List.mem_append_left _ hx)) (fun x hx => hx))
  | @t Γ' Δ' a hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      exact Der.t (List.mem_append_left _ hm) (ih hiff h2)
  | @mon Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hB : ∀ x ∈ boxes Γ', x ∈ boxes (Γ' ++ Γ₂) :=
        boxes_sub (fun x hx => List.mem_append_left _ hx)
      have hm2' : Formula.ob θ χ ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff _).mp hm2) (not_ob_eq_atom θ χ p)
      exact Der.mon (List.mem_append_left _ hm1) (List.mem_append_left _ hm2')
        (s1.mono (sub_cons hB) (fun x hx => hx))
        (s2.mono (sub_cons hB) (fun x hx => hx))
        (s3.mono (sub_cons hB) (fun x hx => hx))
  | @d1 Γ' Δ' φ ψ hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      exact Der.d1 (List.mem_append_left _ hm)
        (s.mono (sub_cons (boxes_sub (fun x hx => List.mem_append_left _ hx))) (fun x hx => hx))
  | @d2 Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hB : ∀ x ∈ boxes Γ', x ∈ boxes (Γ' ++ Γ₂) :=
        boxes_sub (fun x hx => List.mem_append_left _ hx)
      exact Der.d2 (List.mem_append_left _ hm1) (List.mem_append_left _ hm2)
        (s1.mono (sub_cons (sub_cons hB)) (fun x hx => hx))
        (s2.mono (sub_cons hB) (fun x hx => hx))
        (s3.mono (sub_cons hB) (fun x hx => hx))
  | cut hc s1 s2 ih1 ih2 =>
      intro Δ Γ₂ Δ₂ hiff h2
      cases hc

/-- Context-merging multicut on an atom. -/
theorem gderiv_atom_multicut (p : Nat) {Γ Δ Γ₂ Δ₂ : List Formula}
    (h1 : GDeriv Γ (Formula.atom p :: Δ)) (h2 : GDeriv (Formula.atom p :: Γ₂) Δ₂) :
    GDeriv (Γ ++ Γ₂) (Δ ++ Δ₂) :=
  gderiv_atom_multicut_aux p h1 (fun _ => Iff.rfl) h2

/-- Auxiliary statement for a `⊥` cut formula. -/
theorem gderiv_bot_multicut_aux :
    ∀ {Γ Δ0 : List Formula}, GDeriv Γ Δ0 →
      ∀ {Δ Γ₂ Δ₂ : List Formula},
        (∀ x, x ∈ Δ0 ↔ x ∈ Formula.bot :: Δ) →
        GDeriv (Formula.bot :: Γ₂) Δ₂ →
        GDeriv (Γ ++ Γ₂) (Δ ++ Δ₂) := by
  intro Γ Δ0 h1
  induction h1 with
  | @ax Γ' Δ' q hq hq' =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hqΔ : Formula.atom q ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff _).mp hq') (not_atom_eq_bot q)
      exact Der.ax (List.mem_append_left _ hq) (List.mem_append_left _ hqΔ)
  | botL hb =>
      intro Δ Γ₂ Δ₂ hiff h2
      exact Der.botL (List.mem_append_left _ hb)
  | @impL Γ' Δ' a b hm s1 s2 ih1 ih2 =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hiff1 : ∀ x, x ∈ a :: Δ' ↔ x ∈ Formula.bot :: a :: Δ :=
        fun x => (mem_cons_congr (a := a) hiff x).trans (mem_cons_swap a Formula.bot Δ x)
      have r1 : GDeriv (Γ' ++ Γ₂) ((a :: Δ) ++ Δ₂) := ih1 hiff1 h2
      have r2 : GDeriv ((b :: Γ') ++ Γ₂) (Δ ++ Δ₂) := ih2 hiff h2
      exact Der.impL (List.mem_append_left _ hm) r1 r2
  | @impR Γ' Δ' a b hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hiff1 : ∀ x, x ∈ b :: Δ' ↔ x ∈ Formula.bot :: b :: Δ :=
        fun x => (mem_cons_congr (a := b) hiff x).trans (mem_cons_swap b Formula.bot Δ x)
      have r : GDeriv ((a :: Γ') ++ Γ₂) ((b :: Δ) ++ Δ₂) := ih hiff1 h2
      have hmΔ : Formula.imp a b ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff _).mp hm) (not_imp_eq_bot a b)
      exact Der.impR (List.mem_append_left _ hmΔ) r
  | @four Γ' Δ' a hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hmΔ : Formula.box a ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff _).mp hm) (not_box_eq_bot a)
      exact Der.four (List.mem_append_left _ hmΔ)
        (s.mono (boxes_sub (fun x hx => List.mem_append_left _ hx)) (fun x hx => hx))
  | @t Γ' Δ' a hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      exact Der.t (List.mem_append_left _ hm) (ih hiff h2)
  | @mon Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hB : ∀ x ∈ boxes Γ', x ∈ boxes (Γ' ++ Γ₂) :=
        boxes_sub (fun x hx => List.mem_append_left _ hx)
      have hm2' : Formula.ob θ χ ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff _).mp hm2) (not_ob_eq_bot θ χ)
      exact Der.mon (List.mem_append_left _ hm1) (List.mem_append_left _ hm2')
        (s1.mono (sub_cons hB) (fun x hx => hx))
        (s2.mono (sub_cons hB) (fun x hx => hx))
        (s3.mono (sub_cons hB) (fun x hx => hx))
  | @d1 Γ' Δ' φ ψ hm s ih =>
      intro Δ Γ₂ Δ₂ hiff h2
      exact Der.d1 (List.mem_append_left _ hm)
        (s.mono (sub_cons (boxes_sub (fun x hx => List.mem_append_left _ hx))) (fun x hx => hx))
  | @d2 Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ Γ₂ Δ₂ hiff h2
      have hB : ∀ x ∈ boxes Γ', x ∈ boxes (Γ' ++ Γ₂) :=
        boxes_sub (fun x hx => List.mem_append_left _ hx)
      exact Der.d2 (List.mem_append_left _ hm1) (List.mem_append_left _ hm2)
        (s1.mono (sub_cons (sub_cons hB)) (fun x hx => hx))
        (s2.mono (sub_cons hB) (fun x hx => hx))
        (s3.mono (sub_cons hB) (fun x hx => hx))
  | cut hc s1 s2 ih1 ih2 =>
      intro Δ Γ₂ Δ₂ hiff h2
      cases hc

/-- Context-merging multicut on `⊥`. -/
theorem gderiv_bot_multicut {Γ Δ Γ₂ Δ₂ : List Formula}
    (h1 : GDeriv Γ (Formula.bot :: Δ)) (h2 : GDeriv (Formula.bot :: Γ₂) Δ₂) :
    GDeriv (Γ ++ Γ₂) (Δ ++ Δ₂) :=
  gderiv_bot_multicut_aux h1 (fun _ => Iff.rfl) h2

/-- **Rank-zero multicut elimination.**  The context-merging multicut on a
formula of rank zero (an atom or `⊥`) is eliminable syntactically.  This is the
base of the strengthened invariant that the rank-indexed elimination needs: the
merged contexts are what the `4`/`4` clash requires. -/
theorem gderiv_multicut_rank_zero {a : Formula} (h0 : rank a = 0)
    {Γ Δ Γ₂ Δ₂ : List Formula} (h1 : GDeriv Γ (a :: Δ)) (h2 : GDeriv (a :: Γ₂) Δ₂) :
    GDeriv (Γ ++ Γ₂) (Δ ++ Δ₂) := by
  rcases (rank_eq_zero_iff a).mp h0 with rfl | ⟨p, rfl⟩
  · exact gderiv_bot_multicut h1 h2
  · exact gderiv_atom_multicut p h1 h2

/-- The rank-zero multicut subsumes the rank-zero single cut of
`GbMDLMulticut.gderiv_rank_zero_cut`: the special case of equal contexts,
contracted by weakening. -/
theorem gderiv_rank_zero_cut_multicut {a : Formula} (h0 : rank a = 0)
    {Γ Δ : List Formula} (h1 : GDeriv Γ (a :: Δ)) (h2 : GDeriv (a :: Γ) Δ) :
    GDeriv Γ Δ :=
  (gderiv_multicut_rank_zero h0 h1 h2).mono
    (fun x hx => by rcases List.mem_append.mp hx with h | h <;> exact h)
    (fun x hx => by rcases List.mem_append.mp hx with h | h <;> exact h)

end Scripture.Vedic.GbMDL
