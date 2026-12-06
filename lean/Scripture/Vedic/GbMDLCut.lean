import Scripture.Vedic.GbMDL

/-!
# Layer 3 — GbMDL: inner consistency and the exponential (EXPTIME) bounds

This module complements `Scripture.Vedic.GbMDL` with the remaining pieces of
Ciabattoni, Freschi, Genco & Lellmann, *Mīmāṃsā Deontic Logic: Proof Theory
and Applications*, TABLEAUX 2015, LNCS 9323, DOI 10.1007/978-3-319-24312-2_22
(arXiv 1705.03211):

* **Combinatorial exponential identities.** The search space of the saturation
  decision procedure is exactly `4^n` canonical sequents (`allSeq_length`), and
  saturation stabilises after at most `4^n + 1` rounds (`bound_eq`).  These
  make the paper's Lemma 2 (termination: exponentially many set-based sequents)
  explicit.

* **Inner consistency** (paper Cor. 1).  Every rule of GbMDL needs a principal
  formula in its conclusion, so `[] ⇒ ⊥` has no cut-free derivation
  (`bot_underivable`), proved here purely syntactically — without the
  countermodel machinery — and hence `⊥` is not a theorem of bMDL
  (`not_deriv_bot`).

* **EXPTIME bound.**  `DerH d Γ Δ` is cut-free derivability with rule depth at
  most `d` (leaves `ax`/`botL` consume no depth).  When the saturation
  procedure accepts a sequent it does so through a derivation of depth at most
  `bound U` (`dec_bounded_depth`); hence every cut-free derivable sequent has a
  cut-free derivation of depth at most `4^{|univ Γ Δ|} + 1` (`exptime_bound`),
  and every valid formula has one of depth at most `4^{|sub φ|} + 1`
  (`valid_bounded_depth`).  This is the proof-theoretic counterpart of the
  paper's EXPTIME-complexity result: the search explores at most exponentially
  many sequents, and any derivation can be compressed to exponential depth.

* **Finite model property with an explicit bound** (`fmp_bounded`): a
  non-valid formula fails in an m-model with at most `4^{|sub φ|}` worlds,
  upgrading `GbMDL.fmp`.

* **The rule `4` is not invertible** (`four_not_invertible`): `⇒ □p, p → p` is
  derivable while its `4`-premise `⇒ p` is not.  Hence the G3c-style route to
  *syntactic* cut elimination (invert all rules, then permute cuts upward) does
  not apply to GbMDL as stated.  The paper's own proof of cut admissibility
  (Thm 1) instead invokes the general criteria of Lellmann–Pattinson (ICLA
  2013) for the variant calculus in which principal formulae are not copied
  into the premisses; the semantic `GbMDL.cut_admissible` remains the
  available cut result.

Layer: **L3**.
-/

namespace Scripture.Vedic.GbMDL

open Scripture.Vedic.BMDL

/-! ## The search space and the saturation rounds -/

theorem length_flatMap_mul {α β : Type} (f : α → List β) {m : Nat} {l : List α}
    (h : ∀ x, (f x).length = m) : (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, h a, ih, List.length_cons, Nat.mul_succ]
    omega

/-- The search space of the saturation procedure: `2^n` candidate contexts. -/
theorem subsetsOf_length : ∀ U : List Formula, (subsetsOf U).length = 2 ^ U.length
  | [] => by simp [subsetsOf]
  | a :: l => by
    have h2 : ∀ s : List Formula, ([s, a :: s] : List (List Formula)).length = 2 :=
      fun _ => rfl
    have h1 := subsetsOf_length l
    simp only [subsetsOf, length_flatMap_mul (fun s => [s, a :: s]) h2, h1, List.length_cons]
    rw [Nat.pow_succ, Nat.mul_comm]

/-- **Search space.** The number of canonical sequents over a universe of
`n` formulas is exactly `4^n` (paper Lemma 2: exponentially many). -/
theorem allSeq_length (U : List Formula) : (allSeq U).length = 4 ^ U.length := by
  have hlen : ∀ G : List Formula,
      ((subsetsOf U).map fun E => (G, E)).length = (subsetsOf U).length := by
    intro G; simp
  simp only [allSeq, length_flatMap_mul _ hlen, subsetsOf_length]
  rw [show (4 : Nat) = 2 * 2 from rfl, Nat.mul_pow]

/-- **Saturation rounds.** The decision procedure's fixpoint round count is
`4^n + 1`. -/
theorem bound_eq (U : List Formula) : bound U = 4 ^ U.length + 1 := by
  simp [bound, allSeq_length]

theorem univ_singleton_length (φ : Formula) : (univ [] [φ]).length = (sub φ).length := by
  simp [univ]

/-! ## Inner consistency (paper Cor. 1), syntactically -/

/-- **Inner consistency:** `[] ⇒ ⊥` has no cut-free GbMDL derivation.  Every
constructor of `Der` needs a principal formula occurring in the end-sequent,
and neither `[]` nor `[⊥]` can supply one. -/
theorem bot_underivable : ¬ GDeriv [] [Formula.bot] := by
  intro h
  cases h with
  | ax hp _ => exact List.not_mem_nil hp
  | botL hb => exact List.not_mem_nil hb
  | impL hm _ _ => exact List.not_mem_nil hm
  | impR hm _ => simp at hm
  | four hm _ => simp at hm
  | t hm _ => exact List.not_mem_nil hm
  | mon h1 _ _ _ _ => exact List.not_mem_nil h1
  | d1 h1 _ => exact List.not_mem_nil h1
  | d2 h1 _ _ _ _ => exact List.not_mem_nil h1
  | cut hc _ _ => cases hc

/-- **bMDL is consistent** (paper Cor. 1): `⊥` is not a theorem, proved here
from the cut-free calculus alone. -/
theorem not_deriv_bot : ¬ Deriv Formula.bot :=
  fun h => bot_underivable (hilbert_embedding h)

/-! ## Bounded-depth derivations: the EXPTIME bound -/

/-- Cut-free derivability with bounded rule depth: `DerH d Γ Δ` holds when
`Γ ⇒ Δ` has a cut-free derivation in which every branch contains at most `d`
rule applications with premisses (the leaf rules `ax` and `botL` consume no
depth). -/
inductive DerH : Nat → List Formula → List Formula → Prop where
  | ax {Γ Δ : List Formula} {p d : Nat} : Formula.atom p ∈ Γ → Formula.atom p ∈ Δ → DerH d Γ Δ
  | botL {Γ Δ : List Formula} {d : Nat} : Formula.bot ∈ Γ → DerH d Γ Δ
  | impL {Γ Δ : List Formula} {a b : Formula} {d : Nat} : Formula.imp a b ∈ Γ →
      DerH d Γ (a :: Δ) → DerH d (b :: Γ) Δ → DerH (d + 1) Γ Δ
  | impR {Γ Δ : List Formula} {a b : Formula} {d : Nat} : Formula.imp a b ∈ Δ →
      DerH d (a :: Γ) (b :: Δ) → DerH (d + 1) Γ Δ
  | four {Γ Δ : List Formula} {a : Formula} {d : Nat} : Formula.box a ∈ Δ →
      DerH d (boxes Γ) [a] → DerH (d + 1) Γ Δ
  | t {Γ Δ : List Formula} {a : Formula} {d : Nat} : Formula.box a ∈ Γ →
      DerH d (a :: Γ) Δ → DerH (d + 1) Γ Δ
  | mon {Γ Δ : List Formula} {φ ψ θ χ : Formula} {d : Nat} :
      Formula.ob φ ψ ∈ Γ → Formula.ob θ χ ∈ Δ →
      DerH d (φ :: boxes Γ) [θ] → DerH d (ψ :: boxes Γ) [χ] → DerH d (χ :: boxes Γ) [ψ] →
      DerH (d + 1) Γ Δ
  | d1 {Γ Δ : List Formula} {φ ψ : Formula} {d : Nat} : Formula.ob φ ψ ∈ Γ →
      DerH d (φ :: boxes Γ) [] → DerH (d + 1) Γ Δ
  | d2 {Γ Δ : List Formula} {φ ψ θ χ : Formula} {d : Nat} :
      Formula.ob φ ψ ∈ Γ → Formula.ob θ χ ∈ Γ →
      DerH d (φ :: θ :: boxes Γ) [] → DerH d (ψ :: boxes Γ) [χ] → DerH d (χ :: boxes Γ) [ψ] →
      DerH (d + 1) Γ Δ

/-- Bounded-depth derivations are derivations. -/
theorem derH_der {d : Nat} {Γ Δ : List Formula} (h : DerH d Γ Δ) : Der false Γ Δ := by
  induction h with
  | ax hp hq => exact .ax hp hq
  | botL hb => exact .botL hb
  | impL hm _ _ ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm _ ih => exact .impR hm ih
  | four hm _ ih => exact .four hm ih
  | t hm _ ih => exact .t hm ih
  | mon h1 h2 _ _ _ ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 _ ih => exact .d1 h1 ih
  | d2 h1 h2 _ _ _ ih1 ih2 ih3 => exact .d2 h1 h2 ih1 ih2 ih3

/-- One more unit of depth is always available. -/
theorem derH_pad {d : Nat} {Γ Δ : List Formula} (h : DerH d Γ Δ) : DerH (d + 1) Γ Δ := by
  induction h with
  | ax hp hq => exact .ax hp hq
  | botL hb => exact .botL hb
  | impL hm _ _ ih1 ih2 => exact .impL hm ih1 ih2
  | impR hm _ ih => exact .impR hm ih
  | four hm _ ih => exact .four hm ih
  | t hm _ ih => exact .t hm ih
  | mon h1 h2 _ _ _ ih1 ih2 ih3 => exact .mon h1 h2 ih1 ih2 ih3
  | d1 h1 _ ih => exact .d1 h1 ih
  | d2 h1 h2 _ _ _ ih1 ih2 ih3 => exact .d2 h1 h2 ih1 ih2 ih3

/-- Bounded-depth derivability is monotone in the contexts (weakening,
contraction and exchange are admissible). -/
theorem derH_mono {d : Nat} {Γ Δ : List Formula} (h : DerH d Γ Δ) :
    ∀ {Γ' Δ' : List Formula}, (∀ x ∈ Γ, x ∈ Γ') → (∀ x ∈ Δ, x ∈ Δ') → DerH d Γ' Δ' := by
  induction h with
  | ax hp hq => exact fun hΓ hΔ => .ax (hΓ _ hp) (hΔ _ hq)
  | botL hb => exact fun hΓ _ => .botL (hΓ _ hb)
  | impL hm _ _ ih1 ih2 =>
    exact fun hΓ hΔ => .impL (hΓ _ hm) (ih1 hΓ (sub_cons hΔ)) (ih2 (sub_cons hΓ) hΔ)
  | impR hm _ ih => exact fun hΓ hΔ => .impR (hΔ _ hm) (ih (sub_cons hΓ) (sub_cons hΔ))
  | four hm _ ih => exact fun hΓ hΔ => .four (hΔ _ hm) (ih (boxes_sub hΓ) fun _ hx => hx)
  | t hm _ ih => exact fun hΓ hΔ => .t (hΓ _ hm) (ih (sub_cons hΓ) hΔ)
  | mon h1 h2 _ _ _ ih1 ih2 ih3 =>
    exact fun hΓ hΔ => .mon (hΓ _ h1) (hΔ _ h2)
      (ih1 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
      (ih2 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
      (ih3 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
  | d1 h1 _ ih => exact fun hΓ _ => .d1 (hΓ _ h1) (ih (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
  | d2 h1 h2 _ _ _ ih1 ih2 ih3 =>
    exact fun hΓ _ => .d2 (hΓ _ h1) (hΓ _ h2)
      (ih1 (sub_cons (sub_cons (boxes_sub hΓ))) fun _ hx => hx)
      (ih2 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)
      (ih3 (sub_cons (boxes_sub hΓ)) fun _ hx => hx)

/-- Whatever `rulesOK` accepts on top of depth-`k` derivable premisses is
derivable at depth `k + 1`. -/
theorem rulesOK_soundH {k : Nat} {D : List Formula → List Formula → Bool}
    (hD : ∀ G E, D G E = true → DerH k G E) {Γ Δ : List Formula}
    (h : rulesOK D Γ Δ = true) : DerH (k + 1) Γ Δ := by
  simp only [rulesOK, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  rcases h with ((((((((⟨x, hx, h⟩ | h) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) |
      ⟨x, hx, y, hy, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, y, hy, h⟩)
  · obtain ⟨p, rfl, hp⟩ := axC_spec h
    exact .ax hx hp
  · exact .botL h
  · obtain ⟨a, b, rfl, h1, h2⟩ := impLC_spec h
    exact .impL hx (hD _ _ h1) (hD _ _ h2)
  · obtain ⟨a, b, rfl, h1⟩ := impRC_spec h
    exact .impR hx (hD _ _ h1)
  · obtain ⟨a, rfl, h1⟩ := fourC_spec h
    exact .four hx (hD _ _ h1)
  · obtain ⟨a, rfl, h1⟩ := tC_spec h
    exact .t hx (hD _ _ h1)
  · obtain ⟨φ, ψ, θ, χ, rfl, rfl, h1, h2, h3⟩ := monC_spec h
    exact .mon hx hy (hD _ _ h1) (hD _ _ h2) (hD _ _ h3)
  · obtain ⟨φ, ψ, rfl, h1⟩ := d1C_spec h
    exact .d1 hx (hD _ _ h1)
  · obtain ⟨φ, ψ, θ, χ, rfl, rfl, h1, h2, h3⟩ := d2C_spec h
    exact .d2 hx hy (hD _ _ h1) (hD _ _ h2) (hD _ _ h3)

/-- **Soundness with depth.** Acceptance after `k` saturation rounds comes from
a cut-free derivation of depth at most `k`. -/
theorem iter_soundH (U : List Formula) : ∀ k Γ Δ, iter U k Γ Δ = true → DerH k Γ Δ
  | 0, _, _, h => by simp [iter] at h
  | k + 1, Γ, Δ, h => by
    simp only [iter, step, Bool.or_eq_true] at h
    rcases h with h | h
    · exact derH_pad (iter_soundH U k Γ Δ h)
    · exact rulesOK_soundH (fun G E hGE =>
        derH_mono (iter_soundH U k (canon U G) (canon U E) hGE) canon_sub canon_sub) h

/-- When the decision procedure accepts, it accepts through a derivation of
depth at most `bound U`. -/
theorem dec_bounded_depth {Γ Δ : List Formula} (h : dec Γ Δ = true) :
    ∃ d ≤ bound (univ Γ Δ), DerH d Γ Δ :=
  ⟨bound (univ Γ Δ), Nat.le_refl _,
    derH_mono
      (iter_soundH (univ Γ Δ) (bound (univ Γ Δ))
        (canon (univ Γ Δ) Γ) (canon (univ Γ Δ) Δ) h) canon_sub canon_sub⟩

/-- Every cut-free derivable sequent has a cut-free derivation of depth at most
`bound (univ Γ Δ)`. -/
theorem gderiv_bounded_depth {Γ Δ : List Formula} (h : GDeriv Γ Δ) :
    ∃ d ≤ bound (univ Γ Δ), DerH d Γ Δ :=
  dec_bounded_depth ((dec_iff Γ Δ).mpr h)

/-- **EXPTIME bound.** Every cut-free derivable sequent has a cut-free
derivation of depth at most `4^{|univ Γ Δ|} + 1`. -/
theorem exptime_bound {Γ Δ : List Formula} (h : GDeriv Γ Δ) :
    ∃ d ≤ 4 ^ (univ Γ Δ).length + 1, DerH d Γ Δ := by
  obtain ⟨d, hd, hD⟩ := gderiv_bounded_depth h
  refine ⟨d, ?_, hD⟩
  have hb : bound (univ Γ Δ) = 4 ^ (univ Γ Δ).length + 1 := bound_eq _
  omega

/-- **EXPTIME bound for validity.** Every valid formula has a cut-free
derivation of depth at most `4^{|sub φ|} + 1`. -/
theorem valid_bounded_depth {φ : Formula} (h : Valid φ) :
    ∃ d ≤ 4 ^ (sub φ).length + 1, DerH d [] [φ] := by
  obtain ⟨d, hd, hD⟩ := gderiv_bounded_depth ((valid_iff_gderiv φ).mp h)
  refine ⟨d, ?_, hD⟩
  have hb : bound (univ [] [φ]) = 4 ^ (sub φ).length + 1 := by
    rw [bound_eq, univ_singleton_length]
  omega

/-! ## The finite model property with an explicit bound -/

/-- **FMP with an explicit bound** (paper Cor. 3, quantitative form): a
non-valid formula fails in an m-model with at most `4^{|sub φ|}` worlds. -/
theorem fmp_bounded {φ : Formula} (h : ¬ Valid φ) :
    ∃ n ≤ 4 ^ (sub φ).length,
      ∃ F : Frame n, MFrame F ∧ ∃ val w, F.eval val φ w = false := by
  obtain ⟨n, hn, F, hF, val, w, hf⟩ := fmp h
  refine ⟨n, ?_, F, hF, val, w, hf⟩
  have hb : (allSeq (univ [] [φ])).length = 4 ^ (sub φ).length := by
    rw [allSeq_length, univ_singleton_length]
  omega

/-! ## Why the naive syntactic route to cut elimination fails -/

/-- A one-world m-frame with empty neighbourhoods. -/
def oneWorld : Frame 1 where
  R := fun _ _ => true
  eta := fun _ _ _ => false

theorem oneWorld_mframe : MFrame oneWorld := by
  refine ⟨fun _ => rfl, fun _ _ _ _ _ => rfl, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro w X Y h
    cases h
  · intro w X Y Z h
    cases h
  · intro w X Y h
    cases h

theorem not_valid_atom0 : ¬ Valid (Formula.atom 0) := by
  intro hv
  have h := hv 1 oneWorld oneWorld_mframe (fun _ _ => false) 0
  cases h

theorem not_deriv_atom0 : ¬ GDeriv [] [.atom 0] :=
  fun h => not_valid_atom0 ((valid_iff_svalid _).mpr (Der.sound h))

/-- **The rule `4` is not invertible.** The conclusion `⇒ □p, p → p` is
derivable, but its unique `4`-premise `⇒ p` is not (it fails in the
one-world m-frame).  Hence the G3c-style route to syntactic cut elimination —
invert every rule, then permute cuts — does not apply to GbMDL as stated; one
must first pass to the variant calculus of the paper's Thm 1 (principal
formulae not copied, structural rules admissible), as the paper does via the
general criteria of Lellmann–Pattinson (ICLA 2013). -/
theorem four_not_invertible :
    ¬ (∀ {Γ Δ : List Formula} {a : Formula},
        Formula.box a ∈ Δ → GDeriv Γ Δ → GDeriv (boxes Γ) [a]) := by
  intro hinv
  have hc : GDeriv [] [Formula.box (.atom 0), Formula.imp (.atom 0) (.atom 0)] := by
    apply Der.impR (a := .atom 0) (b := .atom 0)
    · simp
    · exact Der.ax List.mem_cons_self List.mem_cons_self
  have hp : GDeriv [] [.atom 0] := by
    have h := hinv (Γ := []) (Δ := [Formula.box (.atom 0), Formula.imp (.atom 0) (.atom 0)])
      (a := .atom 0) (by simp) hc
    simpa [boxes] using h
  exact not_deriv_atom0 hp

/-! ### Examples -/

/-- The axiom-`T` sequent, with its exponential depth bound. -/
example : ∃ d ≤ 4 ^ (univ [] [.imp (.box (.atom 0)) (.atom 0)]).length + 1,
    DerH d [] [.imp (.box (.atom 0)) (.atom 0)] :=
  exptime_bound gderiv_T

/-- A non-theorem (`p`) fails in an m-model with at most `4^1 = 4` worlds. -/
example : ∃ n ≤ 4, ∃ F : Frame n, MFrame F ∧ ∃ val w, F.eval val (.atom 0) w = false := by
  obtain ⟨n, hn, F, hF, val, w, hf⟩ := fmp_bounded not_valid_atom0
  exact ⟨n, by simpa [sub] using hn, F, hF, val, w, hf⟩
end Scripture.Vedic.GbMDL