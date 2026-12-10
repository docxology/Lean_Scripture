import Scripture.Vedic.GbMDLCutSynth

/-!
# Layer 3 — GbMDL: the multicut route to syntactic cut elimination

`Scripture.Vedic.GbMDLCut.four_not_invertible` shows that the naive
permutative (G3c-style) route to syntactic cut elimination fails for GbMDL:
rule `4` (`Γ^□ ⇒ a / Γ ⇒ □a, Δ`) is not invertible, so a cut cannot always be
permuted past it.  The *multicut* route replaces the single cut by a rule that
cuts a whole list of formulas at once; the working hypothesis is that the
permutation cases which fail for the single cut are absorbed by the multicut's
ability to carry the cut formulas in the context.  This module records exactly
what kernel-checking establishes on that route.

## Shape achieved

**Shape 3, honest partial**, with one non-trivial positive theorem: *syntactic
cut elimination for cut formulas of rank zero* (`gderiv_rank_zero_cut`,
combining `gderiv_atom_cut` for atoms and `gderiv_bot_cut` for `⊥`).  The full
elimination problem is not closed; the contextual principle that the
permutation step needs is isolated and refuted in general
(`four_context_not_invertible`), while the specific instance of that principle
needed for box cut formulas is refuted in `GbMDLCutVariant.four_context_box_not_invertible`.

## Step 1 — measures

* `rank : Formula → Nat` is the syntactic depth.  It matches **every**
  constructor of `Scripture.Vedic.BMDL.Formula` (`atom`, `bot`, `imp`, `box`,
  `ob`), so it is a total computable function with no match gaps.  Atoms and
  `⊥` have rank `0`; the other constructors add one over their immediate
  subformulas (maximum where there are two).  The immediate-subformula
  strictness (`rank_lt_of_mem_kids`) and the subformula-universe bound
  (`rank_le_of_mem_sub`) are proved.

* The requested functional measure `crk : Der true Γ Δ → Nat` **cannot be
  defined**, for a reason stronger than convenience: `Der` is a `Prop`, and
  Lean's kernel only permits eliminating a `Prop` into `Prop`.  The attempt is
  rejected with
  `recursor Scripture.Vedic.GbMDL.Der.casesOn can only eliminate into Prop`.
  Moreover, even a postulated `f : Der true Γ Δ → Nat` is necessarily
  *constant* (`derivation_measure_is_constant`), because all proofs of a
  proposition are equal: no structure of a derivation can be observed at all.

  The faithful replacement is a reified, `Type`-valued derivation
  `TDer c Γ Δ` with an interpretation `TDer.toDer : TDer c Γ Δ → Der c Γ Δ`.
  On `TDer` the measures are genuine functions: `size` (number of rule nodes)
  and `crk` (`true`-derivations only: the maximum of `rank a` over cut nodes,
  `0` when there is no cut).  Their defining equations are proved.

## Step 2 — subderivation lemmas

For every rule of `Der`, the relational facts required by an elimination are
proved on the reified derivations: the `crk` recursion equations
(`crk_ax`, …, `crk_cut`), the "premise rank ≤ conclusion rank" lemmas
(`crk_impL_left_le`, …, `crk_cut_rank_le`), the corresponding `size`
equations, and the strict decrease of `size` along every rule premise
(`size_impL_left_lt`, …, `size_cut_right_lt`).  `crk ax = 0` and
`crk botL = 0` are the requested trivial cases.

## Step 3 — the elimination theorem

* **Positive.**  `gderiv_atom_cut` proves, syntactically and end to end, that
  `GDeriv` is closed under cuts on an **atomic** formula: from cut-free
  derivations of `Γ ⇒ p, Δ` and `p, Γ ⇒ Δ` one obtains a cut-free derivation
  of `Γ ⇒ Δ`.  The proof is a structural induction on the left premise in
  which every case that would normally need rule-`4` invertibility is absorbed
  by *re-pointing* rule `4` (and `Mon`, `D₁`, `D₂`) to the cut's right context
  — possible because those rules' conclusions accept any right context
  containing their principal formula (`four_repoint`).  This is precisely the
  "absorb the permutation" mechanism the multicut route relies on, and it works
  for rank-`0` cut formulas.  The `⊥` case (`gderiv_bot_cut`) is the same
  argument with `⊥` in place of the atom.  `gderiv_rank_zero_cut` combines the
  two: for any `a` with `rank a = 0`, the atomic/`⊥` cut is admissible.

* **Negative.**  A cut formula of rank `> 0` is not covered.  The specific
  permutation that the next rank level needs is the contextual invertibility of
  rule `4` (`FourContextInvertible`): from a cut-free derivation of `Γ ⇒ a, Δ`
  with `□b ∈ Δ`, recover `Γ^□ ⇒ a, b`.  This principle is **false**
  (`four_context_not_invertible`, by the witness `[p] ⇒ [p, □p]` versus
  `[] ⇒ p`), and it in fact implies the already-refuted plain invertibility of
  rule `4` (`four_context_implies_four_invertible` combined with
  `GbMDLCut.four_not_invertible`).  It is exactly the premise that the permuted
  cut needs in the case where the right premise of the cut ends with rule `4`
  whose principal `□b` lies in the cut's right context and the cut formula `a`
  is a box: then `Γ^□ ⇒ a, b` would have to follow from the left premise.  The
  counterexample above refutes the principle only for an atomic `a` — which is
  why it does not contradict `gderiv_atom_cut` — and `GbMDLCutVariant.four_context_box_not_invertible`
  refutes the box instance as well; the rank step therefore runs through the
  multicut reduction (`GbMDLCutVariant.four_four_reduces`), not contextual inversion.

  The other unclosed cluster is the obligation rules: in the principal cases
  where both premises end with `Mon`/`D₁`/`D₂` and the cut formula is
  `O(θ/χ)`, the rule premises are of the form `…^□ ⇒ [·]` or `…^□ ⇒`; the cut
  formula is dropped by the `boxes` filter, and the ranks of the side formulas
  in the premises are not controlled by `rank (O(θ/χ))`.  In the reductions we
  checked, each attempt either required a cut on a formula of *larger* rank or
  required contracting a formula absent from the target context.  We did not
  prove that no reduction exists; we record that we did not find one.

## The multicut relation

`GMulti` is the least relation containing `GDeriv` and closed under the
multicut rule that cuts `k` copies of one formula at once:
`Γ₁ ⇒ a, Δ₁` and `a, …, a, Γ₂ ⇒ Δ₂` yield `Γ₁ Γ₂ ⇒ Δ₁ Δ₂`.  The rule is
semantically sound (`svalid_multicut`), hence `GMulti` is sound and
`gmulti_iff_gderiv` shows it derives exactly the cut-free derivable sequents.
The forward direction of that equivalence uses `GbMDL.completeness` and is
therefore **semantic**, not a syntactic elimination procedure; it is labelled
accordingly.  `GMulti.append_weaken` is proved syntactically.

Layer: **L3**.
-/

namespace Scripture.Vedic.GbMDL

open Scripture.Vedic.BMDL

/-! ## 1. The syntactic rank of a formula -/

/-- Syntactic depth of a bMDL formula.  Atoms and `⊥` have rank `0`; `imp`,
`box` and `ob` add one over the ranks of their immediate subformulas, taking
the maximum where there are two.  All five constructors of
`Scripture.Vedic.BMDL.Formula` are matched, so `rank` is total and computable. -/
def rank : Formula → Nat
  | .atom _ => 0
  | .bot => 0
  | .imp a b => 1 + max (rank a) (rank b)
  | .box a => 1 + rank a
  | .ob a b => 1 + max (rank a) (rank b)

@[simp] theorem rank_atom (p : Nat) : rank (Formula.atom p) = 0 := rfl
@[simp] theorem rank_bot : rank Formula.bot = 0 := rfl
@[simp] theorem rank_imp (a b : Formula) :
    rank (Formula.imp a b) = 1 + max (rank a) (rank b) := rfl
@[simp] theorem rank_box (a : Formula) : rank (Formula.box a) = 1 + rank a := rfl
@[simp] theorem rank_ob (a b : Formula) :
    rank (Formula.ob a b) = 1 + max (rank a) (rank b) := rfl

/-- Rank zero is exactly `⊥` or an atom: no other constructor produces rank
zero, so this lemma also certifies that the `rank` match has no gaps. -/
theorem rank_eq_zero_iff (φ : Formula) :
    rank φ = 0 ↔ φ = Formula.bot ∨ ∃ p, φ = Formula.atom p := by
  cases φ with
  | atom p =>
      constructor
      · intro _; exact Or.inr ⟨p, rfl⟩
      · intro _; rfl
  | bot =>
      constructor
      · intro _; exact Or.inl rfl
      · intro _; rfl
  | imp a b =>
      constructor
      · intro h; exfalso; simp only [rank_imp] at h; omega
      · intro h; rcases h with h | ⟨p, h⟩ <;> cases h
  | box a =>
      constructor
      · intro h; exfalso; simp only [rank_box] at h; omega
      · intro h; rcases h with h | ⟨p, h⟩ <;> cases h
  | ob a b =>
      constructor
      · intro h; exfalso; simp only [rank_ob] at h; omega
      · intro h; rcases h with h | ⟨p, h⟩ <;> cases h

/-- Every immediate subformula has strictly smaller rank. -/
theorem rank_lt_of_mem_kids {φ y : Formula} (h : y ∈ kids φ) : rank y < rank φ := by
  cases φ with
  | atom p => simp [kids] at h
  | bot => simp [kids] at h
  | imp a b =>
      simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rw [h]; simp only [rank_imp]
        have hle : rank a ≤ max (rank a) (rank b) := Nat.le_max_left _ _
        omega
      · rw [h]; simp only [rank_imp]
        have hle : rank b ≤ max (rank a) (rank b) := Nat.le_max_right _ _
        omega
  | box a =>
      simp only [kids, List.mem_singleton] at h
      rw [h]; simp only [rank_box]; omega
  | ob a b =>
      simp only [kids, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | h
      · rw [h]; simp only [rank_ob]
        have hle : rank a ≤ max (rank a) (rank b) := Nat.le_max_left _ _
        omega
      · rw [h]; simp only [rank_ob]
        have hle : rank b ≤ max (rank a) (rank b) := Nat.le_max_right _ _
        omega

/-- Every member of the subformula universe has rank at most the rank of the
enclosing formula. -/
theorem rank_le_of_mem_sub {x φ : Formula} (h : x ∈ sub φ) : rank x ≤ rank φ := by
  induction φ generalizing x with
  | atom p =>
      simp only [sub, List.mem_singleton] at h
      rw [h]; exact Nat.le_refl _
  | bot =>
      simp only [sub, List.mem_singleton] at h
      rw [h]; exact Nat.le_refl _
  | imp a b iha ihb =>
      simp only [sub, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · rw [h]; exact Nat.le_refl _
      · have h1 := iha h
        simp only [rank_imp]
        have hle : rank a ≤ max (rank a) (rank b) := Nat.le_max_left _ _
        omega
      · have h1 := ihb h
        simp only [rank_imp]
        have hle : rank b ≤ max (rank a) (rank b) := Nat.le_max_right _ _
        omega
  | box a ih =>
      simp only [sub, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact Nat.le_refl _
      · have h1 := ih h
        simp only [rank_box]
        omega
  | ob a b iha ihb =>
      simp only [sub, List.mem_cons, List.mem_append] at h
      rcases h with h | h | h
      · rw [h]; exact Nat.le_refl _
      · have h1 := iha h
        simp only [rank_ob]
        have hle : rank a ≤ max (rank a) (rank b) := Nat.le_max_left _ _
        omega
      · have h1 := ihb h
        simp only [rank_ob]
        have hle : rank b ≤ max (rank a) (rank b) := Nat.le_max_right _ _
        omega

/-! ## 2. Cut rank: why the measure must be reified -/

/-- **The functional cut measure cannot be a function of the derivation.**
Even setting aside that `Der` is a `Prop` (the kernel refuses to eliminate it
into `Nat`), *any* function out of a derivation into `Nat` is constant: all
proofs of a proposition are equal.  Hence no measure can inspect the shape of a
`Der`-derivation; the measure has to be defined on a reified (`Type`-valued)
derivation. -/
theorem derivation_measure_is_constant {Γ Δ : List Formula} (f : Der true Γ Δ → Nat)
    (d1 d2 : Der true Γ Δ) : f d1 = f d2 :=
  congrArg f (Subsingleton.elim d1 d2)

/-- Reified (`Type`-valued) GbMDL derivations.  This is `Der` with the proof
arguments kept as data, so that structural measures are expressible. -/
inductive TDer (c : Bool) : List Formula → List Formula → Type where
  | ax {Γ Δ : List Formula} {p : Nat} : Formula.atom p ∈ Γ → Formula.atom p ∈ Δ → TDer c Γ Δ
  | botL {Γ Δ : List Formula} : Formula.bot ∈ Γ → TDer c Γ Δ
  | impL {Γ Δ : List Formula} {a b : Formula} : Formula.imp a b ∈ Γ →
      TDer c Γ (a :: Δ) → TDer c (b :: Γ) Δ → TDer c Γ Δ
  | impR {Γ Δ : List Formula} {a b : Formula} : Formula.imp a b ∈ Δ →
      TDer c (a :: Γ) (b :: Δ) → TDer c Γ Δ
  | four {Γ Δ : List Formula} {a : Formula} : Formula.box a ∈ Δ →
      TDer c (boxes Γ) [a] → TDer c Γ Δ
  | t {Γ Δ : List Formula} {a : Formula} : Formula.box a ∈ Γ →
      TDer c (a :: Γ) Δ → TDer c Γ Δ
  | mon {Γ Δ : List Formula} {φ ψ θ χ : Formula} : Formula.ob φ ψ ∈ Γ →
      Formula.ob θ χ ∈ Δ → TDer c (φ :: boxes Γ) [θ] → TDer c (ψ :: boxes Γ) [χ] →
      TDer c (χ :: boxes Γ) [ψ] → TDer c Γ Δ
  | d1 {Γ Δ : List Formula} {φ ψ : Formula} : Formula.ob φ ψ ∈ Γ →
      TDer c (φ :: boxes Γ) [] → TDer c Γ Δ
  | d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula} : Formula.ob φ ψ ∈ Γ →
      Formula.ob θ χ ∈ Γ → TDer c (φ :: θ :: boxes Γ) [] → TDer c (ψ :: boxes Γ) [χ] →
      TDer c (χ :: boxes Γ) [ψ] → TDer c Γ Δ
  | cut {Γ Δ : List Formula} {a : Formula} : c = true →
      TDer c Γ (a :: Δ) → TDer c (a :: Γ) Δ → TDer c Γ Δ

/-- Forget the reified structure. -/
theorem TDer.toDer {c : Bool} {Γ Δ : List Formula} (t : TDer c Γ Δ) : Der c Γ Δ :=
  match t with
  | .ax h1 h2 => .ax h1 h2
  | .botL hb => .botL hb
  | .impL hm s1 s2 => .impL hm (TDer.toDer s1) (TDer.toDer s2)
  | .impR hm s => .impR hm (TDer.toDer s)
  | .four hm s => .four hm (TDer.toDer s)
  | .t hm s => .t hm (TDer.toDer s)
  | .mon h1 h2 s1 s2 s3 =>
      .mon h1 h2 (TDer.toDer s1) (TDer.toDer s2) (TDer.toDer s3)
  | .d1 h1 s => .d1 h1 (TDer.toDer s)
  | .d2 h1 h2 s1 s2 s3 =>
      .d2 h1 h2 (TDer.toDer s1) (TDer.toDer s2) (TDer.toDer s3)
  | .cut hc s1 s2 => .cut hc (TDer.toDer s1) (TDer.toDer s2)

/-- Number of rule nodes of a reified derivation. -/
def size {c : Bool} : {Γ Δ : List Formula} → TDer c Γ Δ → Nat
  | _, _, .ax _ _ => 1
  | _, _, .botL _ => 1
  | _, _, .impL _ s1 s2 => size s1 + size s2 + 1
  | _, _, .impR _ s => size s + 1
  | _, _, .four _ s => size s + 1
  | _, _, .t _ s => size s + 1
  | _, _, .mon _ _ s1 s2 s3 => size s1 + size s2 + size s3 + 1
  | _, _, .d1 _ s => size s + 1
  | _, _, .d2 _ _ s1 s2 s3 => size s1 + size s2 + size s3 + 1
  | _, _, .cut _ s1 s2 => size s1 + size s2 + 1

/-- Cut rank of a reified derivation with cut: the maximum of `rank a` over
all `cut` nodes, `0` when there is none. -/
def crk : {Γ Δ : List Formula} → TDer true Γ Δ → Nat
  | _, _, .ax _ _ => 0
  | _, _, .botL _ => 0
  | _, _, .impL _ s1 s2 => max (crk s1) (crk s2)
  | _, _, .impR _ s => crk s
  | _, _, .four _ s => crk s
  | _, _, .t _ s => crk s
  | _, _, .mon _ _ s1 s2 s3 => max (crk s1) (max (crk s2) (crk s3))
  | _, _, .d1 _ s => crk s
  | _, _, .d2 _ _ s1 s2 s3 => max (crk s1) (max (crk s2) (crk s3))
  | _, _, @TDer.cut _ _ _ a _ s1 s2 => max (max (crk s1) (crk s2)) (rank a)

/-! ### Recursion equations for `crk` -/

@[simp] theorem crk_ax {Γ Δ : List Formula} {p : Nat} (h1 : Formula.atom p ∈ Γ)
    (h2 : Formula.atom p ∈ Δ) : crk (TDer.ax h1 h2) = 0 := rfl

@[simp] theorem crk_botL {Γ Δ : List Formula} (hb : Formula.bot ∈ Γ) :
    crk (TDer.botL (Δ := Δ) hb) = 0 := rfl

@[simp] theorem crk_impL {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Γ}
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (b :: Γ) Δ} :
    crk (TDer.impL hm s1 s2) = max (crk s1) (crk s2) := rfl

@[simp] theorem crk_impR {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Δ}
    {s : TDer true (a :: Γ) (b :: Δ)} :
    crk (TDer.impR hm s) = crk s := rfl

@[simp] theorem crk_four {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Δ}
    {s : TDer true (boxes Γ) [a]} :
    crk (TDer.four hm s) = crk s := rfl

@[simp] theorem crk_t {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Γ}
    {s : TDer true (a :: Γ) Δ} :
    crk (TDer.t hm s) = crk s := rfl

@[simp] theorem crk_mon {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) =
      max (crk s1) (max (crk s2) (crk s3)) := rfl

@[simp] theorem crk_d1 {Γ Δ : List Formula} {φ ψ : Formula} {h1 : Formula.ob φ ψ ∈ Γ}
    {s : TDer true (φ :: boxes Γ) []} :
    crk (TDer.d1 (Δ := Δ) h1 s) = crk s := rfl

@[simp] theorem crk_d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) =
      max (crk s1) (max (crk s2) (crk s3)) := rfl

@[simp] theorem crk_cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (a :: Γ) Δ} :
    crk (TDer.cut hc s1 s2) = max (max (crk s1) (crk s2)) (rank a) := rfl

/-! ### Subderivation bounds for `crk` -/

theorem crk_impL_left_le {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Γ}
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (b :: Γ) Δ} :
    crk s1 ≤ crk (TDer.impL hm s1 s2) := by
  rw [crk_impL]; exact Nat.le_max_left _ _

theorem crk_impL_right_le {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Γ}
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (b :: Γ) Δ} :
    crk s2 ≤ crk (TDer.impL hm s1 s2) := by
  rw [crk_impL]; exact Nat.le_max_right _ _

theorem crk_impR_le {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Δ}
    {s : TDer true (a :: Γ) (b :: Δ)} :
    crk s ≤ crk (TDer.impR hm s) := by
  rw [crk_impR]; exact Nat.le_refl _

theorem crk_four_le {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Δ}
    {s : TDer true (boxes Γ) [a]} :
    crk s ≤ crk (TDer.four hm s) := by
  rw [crk_four]; exact Nat.le_refl _

theorem crk_t_le {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Γ}
    {s : TDer true (a :: Γ) Δ} :
    crk s ≤ crk (TDer.t hm s) := by
  rw [crk_t]; exact Nat.le_refl _

theorem crk_mon_left_le {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk s1 ≤ crk (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [crk_mon]; exact Nat.le_max_left _ _

theorem crk_mon_mid_le {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk s2 ≤ crk (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [crk_mon]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem crk_mon_right_le {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk s3 ≤ crk (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [crk_mon]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem crk_d1_le {Γ Δ : List Formula} {φ ψ : Formula} {h1 : Formula.ob φ ψ ∈ Γ}
    {s : TDer true (φ :: boxes Γ) []} :
    crk s ≤ crk (TDer.d1 (Δ := Δ) h1 s) := by
  rw [crk_d1]; exact Nat.le_refl _

theorem crk_d2_left_le {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk s1 ≤ crk (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [crk_d2]; exact Nat.le_max_left _ _

theorem crk_d2_mid_le {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk s2 ≤ crk (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [crk_d2]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem crk_d2_right_le {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    crk s3 ≤ crk (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [crk_d2]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem crk_cut_left_le {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (a :: Γ) Δ} :
    crk s1 ≤ crk (TDer.cut hc s1 s2) := by
  rw [crk_cut]
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem crk_cut_right_le {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (a :: Γ) Δ} :
    crk s2 ≤ crk (TDer.cut hc s1 s2) := by
  rw [crk_cut]
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem crk_cut_rank_le {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (a :: Γ) Δ} :
    rank a ≤ crk (TDer.cut hc s1 s2) := by
  rw [crk_cut]
  exact Nat.le_max_right _ _

/-! ### Recursion equations and strict decrease for `size` -/

@[simp] theorem size_impL {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Γ}
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (b :: Γ) Δ} :
    size (TDer.impL hm s1 s2) = size s1 + size s2 + 1 := rfl

@[simp] theorem size_impR {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Δ}
    {s : TDer true (a :: Γ) (b :: Δ)} :
    size (TDer.impR hm s) = size s + 1 := rfl

@[simp] theorem size_four {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Δ}
    {s : TDer true (boxes Γ) [a]} :
    size (TDer.four hm s) = size s + 1 := rfl

@[simp] theorem size_t {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Γ}
    {s : TDer true (a :: Γ) Δ} :
    size (TDer.t hm s) = size s + 1 := rfl

@[simp] theorem size_mon {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) =
      size s1 + size s2 + size s3 + 1 := rfl

@[simp] theorem size_d1 {Γ Δ : List Formula} {φ ψ : Formula} {h1 : Formula.ob φ ψ ∈ Γ}
    {s : TDer true (φ :: boxes Γ) []} :
    size (TDer.d1 (Δ := Δ) h1 s) = size s + 1 := rfl

@[simp] theorem size_d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) =
      size s1 + size s2 + size s3 + 1 := rfl

@[simp] theorem size_cut {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (a :: Γ) Δ} :
    size (TDer.cut hc s1 s2) = size s1 + size s2 + 1 := rfl

theorem size_impL_left_lt {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Γ}
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (b :: Γ) Δ} :
    size s1 < size (TDer.impL hm s1 s2) := by
  rw [size_impL]; omega

theorem size_impL_right_lt {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Γ}
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (b :: Γ) Δ} :
    size s2 < size (TDer.impL hm s1 s2) := by
  rw [size_impL]; omega

theorem size_impR_lt {Γ Δ : List Formula} {a b : Formula} {hm : Formula.imp a b ∈ Δ}
    {s : TDer true (a :: Γ) (b :: Δ)} :
    size s < size (TDer.impR hm s) := by
  rw [size_impR]; omega

theorem size_four_lt {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Δ}
    {s : TDer true (boxes Γ) [a]} :
    size s < size (TDer.four hm s) := by
  rw [size_four]; omega

theorem size_t_lt {Γ Δ : List Formula} {a : Formula} {hm : Formula.box a ∈ Γ}
    {s : TDer true (a :: Γ) Δ} :
    size s < size (TDer.t hm s) := by
  rw [size_t]; omega

theorem size_mon_left_lt {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size s1 < size (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [size_mon]; omega

theorem size_mon_mid_lt {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size s2 < size (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [size_mon]; omega

theorem size_mon_right_lt {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Δ}
    {s1 : TDer true (φ :: boxes Γ) [θ]} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size s3 < size (TDer.mon (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [size_mon]; omega

theorem size_d1_lt {Γ Δ : List Formula} {φ ψ : Formula} {h1 : Formula.ob φ ψ ∈ Γ}
    {s : TDer true (φ :: boxes Γ) []} :
    size s < size (TDer.d1 (Δ := Δ) h1 s) := by
  rw [size_d1]; omega

theorem size_d2_left_lt {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size s1 < size (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [size_d2]; omega

theorem size_d2_mid_lt {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size s2 < size (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [size_d2]; omega

theorem size_d2_right_lt {Γ Δ : List Formula} {φ ψ θ χ : Formula}
    {h1 : Formula.ob φ ψ ∈ Γ} {h2 : Formula.ob θ χ ∈ Γ}
    {s1 : TDer true (φ :: θ :: boxes Γ) []} {s2 : TDer true (ψ :: boxes Γ) [χ]}
    {s3 : TDer true (χ :: boxes Γ) [ψ]} :
    size s3 < size (TDer.d2 (Δ := Δ) h1 h2 s1 s2 s3) := by
  rw [size_d2]; omega

theorem size_cut_left_lt {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (a :: Γ) Δ} :
    size s1 < size (TDer.cut hc s1 s2) := by
  rw [size_cut]; omega

theorem size_cut_right_lt {Γ Δ : List Formula} {a : Formula} (hc : (true : Bool) = true)
    {s1 : TDer true Γ (a :: Δ)} {s2 : TDer true (a :: Γ) Δ} :
    size s2 < size (TDer.cut hc s1 s2) := by
  rw [size_cut]; omega
/-! ## 3. Rank-zero cut elimination (the positive result)

The cut formula is an atom or `⊥`.  The proof is a structural induction on the
left premise; every rule that would discard the cut formula from its right
context is re-pointed to the cut's right context, and every rule that retains it
is handled by the induction hypothesis.  No rule invertibility is used. -/

theorem mem_of_mem_cons_of_ne {x y : Formula} {Δ : List Formula}
    (h : x ∈ y :: Δ) (hne : x ≠ y) : x ∈ Δ := by
  rcases List.mem_cons.mp h with h' | h'
  · exact absurd h' hne
  · exact h'

theorem not_imp_eq_atom (a b : Formula) (p : Nat) : Formula.imp a b ≠ Formula.atom p := by
  intro h; cases h

theorem not_box_eq_atom (a : Formula) (p : Nat) : Formula.box a ≠ Formula.atom p := by
  intro h; cases h

theorem not_ob_eq_atom (a b : Formula) (p : Nat) : Formula.ob a b ≠ Formula.atom p := by
  intro h; cases h

theorem mem_cons_congr {a : Formula} {L1 L2 : List Formula}
    (h : ∀ x, x ∈ L1 ↔ x ∈ L2) : ∀ x, x ∈ a :: L1 ↔ x ∈ a :: L2 := by
  intro x
  rw [List.mem_cons, List.mem_cons]
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ((h x).mp hx)
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr ((h x).mpr hx)

theorem mem_cons_swap (a b : Formula) (L : List Formula) (x : Formula) :
    x ∈ a :: b :: L ↔ x ∈ b :: a :: L := by
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx)
  · rintro (rfl | rfl | hx)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hx)

theorem perm_cons_swap_cons {a y : Formula} {Δ0 Δ : List Formula}
    (h : ∀ x, x ∈ Δ0 ↔ x ∈ y :: Δ) :
    ∀ x, x ∈ a :: Δ0 ↔ x ∈ y :: a :: Δ := by
  intro x
  exact (mem_cons_congr (a := a) h x).trans (mem_cons_swap a y Δ x)

theorem gderiv_atom_cut_aux (p : Nat) :
    ∀ {Γ Δ0 : List Formula}, GDeriv Γ Δ0 →
      ∀ {Δ : List Formula}, (∀ x, x ∈ Δ0 ↔ x ∈ Formula.atom p :: Δ) →
        GDeriv (Formula.atom p :: Γ) Δ → GDeriv Γ Δ := by
  intro Γ Δ0 h1
  induction h1 with
  | @ax Γ' Δ' q hq hq' =>
      intro Δ hiff h2
      by_cases hqp : Formula.atom q = Formula.atom p
      · rw [hqp] at hq
        exact h2.mono (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hq
          · exact hx) (fun x hx => hx)
      · exact Der.ax hq (mem_of_mem_cons_of_ne ((hiff (Formula.atom q)).mp hq') hqp)
  | botL hb => intro Δ hiff h2; exact Der.botL hb
  | @impL Γ' Δ' a b hm s1 s2 ih1 ih2 =>
      intro Δ hiff h2
      have hiff1 : ∀ x, x ∈ a :: Δ' ↔ x ∈ Formula.atom p :: a :: Δ :=
        perm_cons_swap_cons hiff
      have h2a : GDeriv (Formula.atom p :: Γ') (a :: Δ) :=
        h2.mono (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
      have r1 : GDeriv Γ' (a :: Δ) := ih1 hiff1 h2a
      have h2b : GDeriv (Formula.atom p :: b :: Γ') Δ :=
        h2.mono (fun x hx => by
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) (fun x hx => hx)
      have r2 : GDeriv (b :: Γ') Δ := ih2 hiff h2b
      exact Der.impL hm r1 r2
  | @impR Γ' Δ' a b hm s ih =>
      intro Δ hiff h2
      have hiff1 : ∀ x, x ∈ b :: Δ' ↔ x ∈ Formula.atom p :: b :: Δ :=
        perm_cons_swap_cons hiff
      have h2a : GDeriv (Formula.atom p :: a :: Γ') (b :: Δ) :=
        h2.mono (fun x hx => by
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          (fun x hx => List.mem_cons_of_mem _ hx)
      have r : GDeriv (a :: Γ') (b :: Δ) := ih hiff1 h2a
      have hmΔ : Formula.imp a b ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff (Formula.imp a b)).mp hm) (not_imp_eq_atom a b p)
      exact Der.impR hmΔ r
  | @four Γ' Δ' a hm s ih =>
      intro Δ hiff h2
      have hmΔ : Formula.box a ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff (Formula.box a)).mp hm) (not_box_eq_atom a p)
      exact Der.four hmΔ s
  | @t Γ' Δ' a hm s ih =>
      intro Δ hiff h2
      have h2a : GDeriv (Formula.atom p :: a :: Γ') Δ :=
        h2.mono (fun x hx => by
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) (fun x hx => hx)
      have r : GDeriv (a :: Γ') Δ := ih hiff h2a
      exact Der.t hm r
  | @mon Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ hiff h2
      have hmΔ : Formula.ob θ χ ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff (Formula.ob θ χ)).mp hm2) (not_ob_eq_atom θ χ p)
      exact Der.mon hm1 hmΔ s1 s2 s3
  | @d1 Γ' Δ' φ ψ hm s ih =>
      intro Δ hiff h2
      exact Der.d1 hm s
  | @d2 Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ hiff h2
      exact Der.d2 hm1 hm2 s1 s2 s3
  | cut hc s1 s2 ih1 ih2 =>
      intro Δ hiff h2
      cases hc

theorem gderiv_atom_cut (p : Nat) {Γ Δ : List Formula}
    (h1 : GDeriv Γ (Formula.atom p :: Δ)) (h2 : GDeriv (Formula.atom p :: Γ) Δ) :
    GDeriv Γ Δ :=
  gderiv_atom_cut_aux p h1 (fun _ => Iff.rfl) h2

/-! ## 4. The multicut relation and its soundness -/

inductive GMulti : List Formula → List Formula → Prop where
  | ofDer {Γ Δ : List Formula} : GDeriv Γ Δ → GMulti Γ Δ
  | multi {Γ1 Δ1 Γ2 Δ2 : List Formula} (a : Formula) (k : Nat) :
      GMulti Γ1 (a :: Δ1) → GMulti (List.replicate k a ++ Γ2) Δ2 →
      GMulti (Γ1 ++ Γ2) (Δ1 ++ Δ2)

theorem eq_of_mem_replicate {a x : Formula} :
    ∀ {k : Nat}, x ∈ List.replicate k a → x = a
  | 0, h => by simp at h
  | k + 1, h => by
      rcases List.mem_cons.mp h with rfl | h
      · rfl
      · exact eq_of_mem_replicate h

theorem svalid_multicut {Γ1 Δ1 Γ2 Δ2 : List Formula} {a : Formula} {k : Nat}
    (h1 : SValid Γ1 (a :: Δ1)) (h2 : SValid (List.replicate k a ++ Γ2) Δ2) :
    SValid (Γ1 ++ Γ2) (Δ1 ++ Δ2) := by
  intro n F hF val w hw
  have hG1 : ∀ x ∈ Γ1, F.eval val x w = true := fun x hx => hw x (List.mem_append_left _ hx)
  have hG2 : ∀ x ∈ Γ2, F.eval val x w = true := fun x hx => hw x (List.mem_append_right _ hx)
  by_cases ha : F.eval val a w = true
  · obtain ⟨δ, hδ, hδt⟩ := h2 n F hF val w (fun x hx => by
      rcases List.mem_append.mp hx with hx | hx
      · rw [eq_of_mem_replicate hx]; exact ha
      · exact hG2 x hx)
    exact ⟨δ, List.mem_append_right _ hδ, hδt⟩
  · obtain ⟨δ, hδ, hδt⟩ := h1 n F hF val w hG1
    rcases List.mem_cons.mp hδ with rfl | hδ
    · exact absurd hδt ha
    · exact ⟨δ, List.mem_append_left _ hδ, hδt⟩

theorem GMulti.sound {Γ Δ : List Formula} (h : GMulti Γ Δ) : SValid Γ Δ := by
  induction h with
  | ofDer hd => exact hd.sound
  | multi a k h1 h2 ih1 ih2 => exact svalid_multicut ih1 ih2

theorem multi_elim_semantic {Γ Δ : List Formula} (h : GMulti Γ Δ) : GDeriv Γ Δ :=
  completeness h.sound

theorem GMulti.append_weaken {Γ Δ : List Formula} (h : GMulti Γ Δ) :
    ∀ E F : List Formula, GMulti (Γ ++ E) (Δ ++ F) := by
  induction h with
  | ofDer hd =>
      intro E F
      exact .ofDer (hd.mono (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_left _ hx))
  | @multi Γ1 Δ1 Γ2 Δ2 a k h1 h2 ih1 ih2 =>
      intro E F
      have hprem2 : GMulti (List.replicate k a ++ (Γ2 ++ E)) (Δ2 ++ F) := by
        simpa [List.append_assoc] using ih2 E F
      have hstep : GMulti (Γ1 ++ (Γ2 ++ E)) (Δ1 ++ (Δ2 ++ F)) :=
        GMulti.multi (Γ1 := Γ1) (Δ1 := Δ1) (Γ2 := Γ2 ++ E) (Δ2 := Δ2 ++ F) a k h1 hprem2
      simpa [List.append_assoc] using hstep

theorem gmulti_iff_gderiv {Γ Δ : List Formula} : GMulti Γ Δ ↔ GDeriv Γ Δ :=
  ⟨multi_elim_semantic, GMulti.ofDer⟩

/-! ## 5. The rule-`4` obstruction to the permutation route -/

def FourContextInvertible : Prop :=
  ∀ {Γ Δ : List Formula} {a b : Formula},
    GDeriv Γ (a :: Δ) → Formula.box b ∈ Δ → GDeriv (boxes Γ) (a :: [b])

theorem four_repoint {Γ Δ : List Formula} {b : Formula}
    (hb : Formula.box b ∈ Δ) (hd : GDeriv (boxes Γ) [b]) : GDeriv Γ Δ :=
  Der.four hb hd

theorem four_context_not_invertible : ¬ FourContextInvertible := by
  intro H
  have h1 : GDeriv [Formula.atom 0] [Formula.atom 0, Formula.box (Formula.atom 0)] :=
    Der.ax List.mem_cons_self List.mem_cons_self
  have h2 : Formula.box (Formula.atom 0) ∈ [Formula.box (Formula.atom 0)] :=
    List.mem_cons_self
  have h3 : GDeriv (boxes [Formula.atom 0]) [Formula.atom 0, Formula.atom 0] := H h1 h2
  have hb : boxes [Formula.atom 0] = [] := rfl
  rw [hb] at h3
  have h4 : GDeriv [] [Formula.atom 0] :=
    h3.mono (fun x hx => by cases hx) (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · cases hx)
  exact not_deriv_atom0 h4

theorem four_context_implies_four_invertible (H : FourContextInvertible) :
    ∀ {Γ Δ : List Formula} {a : Formula},
      Formula.box a ∈ Δ → GDeriv Γ Δ → GDeriv (boxes Γ) [a] := by
  intro Γ Δ a hmem hd
  have h1 : GDeriv Γ (a :: Δ) :=
    hd.mono (fun x hx => hx) (fun x hx => List.mem_cons_of_mem a hx)
  have h2 : GDeriv (boxes Γ) (a :: [a]) := H h1 hmem
  exact h2.mono (fun x hx => hx) (fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_self
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      · cases hx)


theorem not_atom_eq_bot (q : Nat) : Formula.atom q ≠ Formula.bot := by intro h; cases h

theorem not_imp_eq_bot (a b : Formula) : Formula.imp a b ≠ Formula.bot := by intro h; cases h

theorem not_box_eq_bot (a : Formula) : Formula.box a ≠ Formula.bot := by intro h; cases h

theorem not_ob_eq_bot (a b : Formula) : Formula.ob a b ≠ Formula.bot := by intro h; cases h

theorem gderiv_bot_cut_aux :
    ∀ {Γ Δ0 : List Formula}, GDeriv Γ Δ0 →
      ∀ {Δ : List Formula}, (∀ x, x ∈ Δ0 ↔ x ∈ Formula.bot :: Δ) →
        GDeriv (Formula.bot :: Γ) Δ → GDeriv Γ Δ := by
  intro Γ Δ0 h1
  induction h1 with
  | @ax Γ' Δ' q hq hq' =>
      intro Δ hiff h2
      exact Der.ax hq (mem_of_mem_cons_of_ne ((hiff (Formula.atom q)).mp hq') (not_atom_eq_bot q))
  | botL hb => intro Δ hiff h2; exact Der.botL hb
  | @impL Γ' Δ' a b hm s1 s2 ih1 ih2 =>
      intro Δ hiff h2
      have hiff1 : ∀ x, x ∈ a :: Δ' ↔ x ∈ Formula.bot :: a :: Δ :=
        perm_cons_swap_cons hiff
      have h2a : GDeriv (Formula.bot :: Γ') (a :: Δ) :=
        h2.mono (fun x hx => hx) (fun x hx => List.mem_cons_of_mem _ hx)
      have r1 : GDeriv Γ' (a :: Δ) := ih1 hiff1 h2a
      have h2b : GDeriv (Formula.bot :: b :: Γ') Δ :=
        h2.mono (fun x hx => by
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) (fun x hx => hx)
      have r2 : GDeriv (b :: Γ') Δ := ih2 hiff h2b
      exact Der.impL hm r1 r2
  | @impR Γ' Δ' a b hm s ih =>
      intro Δ hiff h2
      have hiff1 : ∀ x, x ∈ b :: Δ' ↔ x ∈ Formula.bot :: b :: Δ :=
        perm_cons_swap_cons hiff
      have h2a : GDeriv (Formula.bot :: a :: Γ') (b :: Δ) :=
        h2.mono (fun x hx => by
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
          (fun x hx => List.mem_cons_of_mem _ hx)
      have r : GDeriv (a :: Γ') (b :: Δ) := ih hiff1 h2a
      have hmΔ : Formula.imp a b ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff (Formula.imp a b)).mp hm) (not_imp_eq_bot a b)
      exact Der.impR hmΔ r
  | @four Γ' Δ' a hm s ih =>
      intro Δ hiff h2
      have hmΔ : Formula.box a ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff (Formula.box a)).mp hm) (not_box_eq_bot a)
      exact Der.four hmΔ s
  | @t Γ' Δ' a hm s ih =>
      intro Δ hiff h2
      have h2a : GDeriv (Formula.bot :: a :: Γ') Δ :=
        h2.mono (fun x hx => by
          rcases List.mem_cons.mp hx with hx0 | hx
          · rw [hx0]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) (fun x hx => hx)
      have r : GDeriv (a :: Γ') Δ := ih hiff h2a
      exact Der.t hm r
  | @mon Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ hiff h2
      have hmΔ : Formula.ob θ χ ∈ Δ :=
        mem_of_mem_cons_of_ne ((hiff (Formula.ob θ χ)).mp hm2) (not_ob_eq_bot θ χ)
      exact Der.mon hm1 hmΔ s1 s2 s3
  | @d1 Γ' Δ' φ ψ hm s ih =>
      intro Δ hiff h2
      exact Der.d1 hm s
  | @d2 Γ' Δ' φ ψ θ χ hm1 hm2 s1 s2 s3 ih1 ih2 ih3 =>
      intro Δ hiff h2
      exact Der.d2 hm1 hm2 s1 s2 s3
  | cut hc s1 s2 ih1 ih2 =>
      intro Δ hiff h2
      cases hc

theorem gderiv_bot_cut {Γ Δ : List Formula}
    (h1 : GDeriv Γ (Formula.bot :: Δ)) (h2 : GDeriv (Formula.bot :: Γ) Δ) :
    GDeriv Γ Δ :=
  gderiv_bot_cut_aux h1 (fun _ => Iff.rfl) h2

/-- **Rank-zero cut elimination.**  Cut formulas of rank zero — atoms and `⊥` —
can be eliminated syntactically.  This is the base level of a rank induction;
the step to rank `> 0` is not completed (see the module docstring). -/
theorem gderiv_rank_zero_cut {Γ Δ : List Formula} {a : Formula} (h0 : rank a = 0)
    (h1 : GDeriv Γ (a :: Δ)) (h2 : GDeriv (a :: Γ) Δ) : GDeriv Γ Δ := by
  rcases (rank_eq_zero_iff a).mp h0 with rfl | ⟨p, rfl⟩
  · exact gderiv_bot_cut h1 h2
  · exact gderiv_atom_cut p h1 h2

end Scripture.Vedic.GbMDL
