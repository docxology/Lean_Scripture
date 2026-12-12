import Scripture.Vedic.GbMDLLeafSeq

/-!
# Layer 3 — GbMDL: identity completeness over one implication layer, and the
leaf criterion on the widened principal layer

`GbMDLLeafSeq` decided the `HardShape` split on the atom-only fragment: a
member over `[p → y, z → p]` with atomic `Γ` and atomic-or-`⊥` principals is
settled iff an explicit tail contains a principal or one of the two leaf sequents
`p, Γ ⊢ y` / `z, Γ ⊢ p` is initial.  Its stated frontier was the same question
over non-atomic leaf contexts and larger alphabets.

This module extends the two pieces that can be extended, and shows exactly where the
rest breaks.

## What is proved

### §0–§1. Identity completeness over one implication layer

Write `Frag1F` for the fragment "atoms, `⊥`, and one implication layer
`atom a → atom b`", and `Frag1List Γ` for contexts drawn from it.  On the atomic
right fragment nothing but `ax`/`botL` can fire, but with one implication layer on
the left `sImpL` can also fire, and its first premise keeps the right context
atomic while its second stays inside the fragment.  The exact characterization is a
reachability closure:

* `AtomDer Γ p` — `atom p` is reachable from the atoms of `Γ` by repeatedly
  detaching one-layer implications of `Γ` (`hyp`, `detach`);
* `exists_cutfree_frag1_iff` — for `Frag1List Γ` and atomic `Δ`,
  `(∃ s : SDer true Γ Δ, cutCount s = 0) ↔ (⊥ ∈ Γ ∨ ∃ p, atom p ∈ Δ ∧ AtomDer Γ p)`.

The converse `exists_cutfree_of_atomDer` builds the witness derivation (non-cumulative
`sImpL` with the whole context as tail), so the fragment is closed under the step.

### §2. One implication layer on the right

`sImpR` puts the principal in the right context, so a *right* context of the form
`A ++ [atom a → atom b]` (with `A` atomic-or-principal) enters the analysis of the
`sImpL` recursion in §1.  `exists_cutfree_imp_right_aux` characterizes the
cut-free derivations of `Γ ⊢ A ++ [atom a → atom b]` exactly as
`⊥ ∈ Γ`, or `b` reachable, or an atom of `A` reachable — all from the *augmented*
context `atom a :: Γ`.  Its `A = []` case is the leaf decidability that §3 consumes.

### §3. The criterion on the widened principal layer

The criterion of `GbMDLLeafSeq` carries over to `y` in the whole one-implication
fragment, `z` atomic, and `Γ` atomic:

* **necessity** (`settled_cutfree_leaves`): settledness of a member over atomic `Γ`
  yields a principal in a tail or a *disciplined* cut-free leaf derivation
  (`NoCopy` w.r.t. everything the cut node avoids).  This part is fragment-
  independent in the principals: only `AtomicList Γ` is used.
* **sufficiency** (`settled_of_principal_left`, `settled_of_principal_right`,
  `settled_of_leaf_left`, `settled_of_leaf_right`, `settled_of_bot`): the
  reconstructions `reconLeft`/`reconRight` and the two tail-free leaf
  reconstructions are fragment-independent; all weigh at most three.
* `settled_iff_tail_or_leaf_frag1`, `hardShape_settled_iff_leaf_frag1`: the exact
  criterion, with the leaf test now `LeafLeftOK` (atomic `y ∈ Γ`, or `y = atom u → atom v`
  with `v = u`, `v = n`, or `atom v ∈ Γ`) and `LeafRightOK` (`⊥ ∈ Γ` or `z = ⊥`).
* `leafCut_cutResidual_of_no_principal_frag1`: the residual corollary.

### §4. The frontier, exactly

* `no_cutfree_leaf_imp`: the *generalized leaf no-go* — `p, Γ ⊢ atom u → atom v` is
  not cut-free derivable when `Γ` is atomic, `⊥ ∉ Γ`, and `v ∉ Γ`, `v ≠ u`, `v ≠ n`.
  So `GbMDLLeafSeq`'s `p ⊢ y` is a genuine leaf for every one-layer `y` as well.
* `frag1_left_context_breaks_criterion`: the criterion **fails** as soon as the cut
  node's own left context leaves the atomic fragment.  Over `Γ = [p → p]` the member
  is settled (the self-implication `p → p` discharges the cut atom in a single
  `sImpL` step: `sqW`), while no explicit tail contains a principal and neither leaf
  sequent `p, Γ ⊢ q` / `r, Γ ⊢ p` is cut-free derivable (`sq_left_leaf_und`,
  `sq_right_leaf_und`).  Hence identity completeness extends (§1, §2), the
  sufficiency of the criterion extends (§3), but its necessity does not.

All of this is recorded by `stripe_seven_leaf_exact_frag1`.

## What remains, exactly

1. **The right principal's consequent is still atomic.**  §3 asks `z ∈ AtomicF`;
   the leaf `z, Γ ⊢ p` is then closed by `⊥`-left only.  For `z = atom u → atom p`
   the leaf *is* derivable (`sImpL` at `z` with tail `[atom u]`) but its only
   derivation has a non-empty explicit tail, so the cut node's `NoCopy` discipline
   (`AvoidsOf`) rejects it exactly when `atom u ∉ Δu ∪ Δv`; deciding that case needs
   a derivation-level analysis of the tail (`u → p :: Γ ⊢ p`), not the leaf
   characterization of §1/§2.  Not attempted here.
2. **The criterion's necessity dies with the cut node's left context.**  §4's
   `frag1_left_context_breaks_criterion` is kernel-checked, so no criterion of the
   form "settled iff a tail contains a principal or a leaf is derivable" can hold over
   `Frag1List Γ`: the self-implication supplies an `sImpL` reconstruction that bypasses
   both leaves.  A widened criterion must therefore constrain the `sImpL`
   reconstructions — e.g. via the `AtomDer` closure of §1 with the cut atom as an
   extra hypothesis — which is not attempted here.
3. **Decidability is not re-derived.**  `LeafLeftOK`/`LeafRightOK` are the closed-form
   (`§1`/`§2`) leaf tests, but no `Decidable` instance for them or for `AtomDer` is
   constructed here; `GbMDLLeafSeq.settled_decidable`'s decision procedure therefore
   stops at the atomic fragment.

**Frontier sentence.**  Identity completeness and the leaf criterion extend exactly one
implication layer — the left principal `y` may range over `Frag1F` while `Γ` stays
atomic and the right principal `z` stays atomic — and the criterion is *false* beyond:
over `Γ = [p → p]` the cut node settles with no principal in a tail and neither leaf
derivable, so the remaining frontier is a criterion constrained by the `sImpL`
reconstructions rather than by the leaf sequents.

## Build order

1. §0's `ImpF`, `Frag1F`, `Frag1List` and their laws.
2. §1's `AtomDer`, `atomDer_mono`, `atomDer_cons_elim`,
   `exists_cutfree_of_atomDer`, `atomic_cutfree_frag1`, `exists_cutfree_frag1_iff`.
3. §2's `exists_cutfree_imp_right_aux`, `exists_cutfree_singleton_iff`,
   `exists_cutfree_imp_right_iff`, `no_cutfree_leaf_imp`.
4. §3's `weight_sImpR_of_cutfree`, `settled_of_principal_left/right`,
   `settled_of_leaf_left/right`, `settled_of_bot`, `LeafLeftOK`, `LeafRightOK`,
   `settled_of_leaf_left_concrete`, `settled_of_leaf_right_concrete`,
   `settled_cutfree_leaves`, `settled_iff_tail_or_leaf_frag1`,
   `leafCut_cutResidual_of_no_principal_frag1`,
   `hardShape_settled_iff_leaf_frag1`.
5. §4's `sqΓ`, `sqU`, `sqV`, `sqW`, `sq_settled`, `sq_left_leaf_und`,
   `sq_right_leaf_und`, `frag1_left_context_breaks_criterion`.
6. §5's `stripe_seven_leaf_exact_frag1`.

No `sorry`/`admit`/`axiom`/`native_decide` occurs.  Axiom profile (`#print axioms`
over all 82 declarations): every declaration uses only a subset of
`[propext, Classical.choice, Quot.sound]`; the structural facts use only
`propext`/`Quot.sound`, and `Classical.choice` enters only through the classical
case splits inherited from `GbMDLOpenCut` (`settled_cutfree_avoids`).

Layer: **L3**.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Scripture.Vedic.GbMDLLeafSeq2

open Scripture.Vedic.BMDL
open Scripture.Vedic.GbMDL
open Scripture.Vedic.GbMDLSatVariant
open Scripture.Vedic.GbMDLSatStep
open Scripture.Vedic.GbMDLInputSat
open Scripture.Vedic.GbMDLNestedCut
open Scripture.Vedic.GbMDLCutElim
open Scripture.Vedic.GbMDLOpenCut
open Scripture.Vedic.GbMDLStripeSix
open Scripture.Vedic.GbMDLStripeSeven
open Scripture.Vedic.GbMDLLeafSeq

/-! ## 0. The one-implication fragment -/

/-- One implication layer over atoms: `atom a → atom b`. -/
def ImpF (φ : Formula) : Prop :=
  ∃ a b : Nat, φ = Formula.imp (Formula.atom a) (Formula.atom b)

/-- The one-layer fragment: atoms, `⊥`, and one implication layer over atoms. -/
def Frag1F (φ : Formula) : Prop := AtomicF φ ∨ ImpF φ

/-- A context drawn from the one-layer fragment. -/
def Frag1List (Γ : List Formula) : Prop := ∀ c ∈ Γ, Frag1F c

theorem frag1F_atom (n : Nat) : Frag1F (Formula.atom n) := Or.inl trivial

theorem frag1F_bot : Frag1F Formula.bot := Or.inl trivial

/-- The implication layer peels into its two atomic parts. -/
theorem frag1F_imp {x y : Formula} (h : Frag1F (Formula.imp x y)) :
    ∃ a b : Nat, x = Formula.atom a ∧ y = Formula.atom b := by
  rcases h with h1 | ⟨a, b, h1⟩
  · exact absurd h1 (by simp [AtomicF])
  · cases h1
    exact ⟨a, b, rfl, rfl⟩

/-- `Frag1List` is closed under sub-contexts. -/
theorem frag1List_sub {Γ Γ' : List Formula} (h : Frag1List Γ')
    (hsub : ∀ c ∈ Γ, c ∈ Γ') : Frag1List Γ :=
  fun c hc => h c (hsub c hc)

theorem frag1List_cons {a : Formula} {Γ : List Formula} (ha : Frag1F a)
    (h : Frag1List Γ) : Frag1List (a :: Γ) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ha
  · exact h c hc

theorem frag1List_cons_atom {n : Nat} {Γ : List Formula} (h : Frag1List Γ) :
    Frag1List (Formula.atom n :: Γ) := frag1List_cons (frag1F_atom n) h

theorem frag1List_cons_bot {Γ : List Formula} (h : Frag1List Γ) :
    Frag1List (Formula.bot :: Γ) := frag1List_cons frag1F_bot h

theorem frag1List_of_atomicList {Γ : List Formula} (h : AtomicList Γ) : Frag1List Γ :=
  fun c hc => Or.inl (h c hc)

/-! ## 1. Identity completeness over one implication layer -/

/-- `AtomDer Γ p` is the detachment closure: `atom p` is an atom of `Γ`, or the
consequent of a one-layer implication of `Γ` whose antecedent is in the closure.
This is the exact right-hand side of identity completeness on `Frag1List Γ`. -/
inductive AtomDer (Γ : List Formula) : Nat → Prop where
  /-- An atom of the context. -/
  | hyp {p : Nat} : Formula.atom p ∈ Γ → AtomDer Γ p
  /-- Detach a one-layer implication of the context. -/
  | detach {p q : Nat} : Formula.imp (Formula.atom p) (Formula.atom q) ∈ Γ →
      AtomDer Γ p → AtomDer Γ q

theorem atomDer_mono {Γ Γ' : List Formula} {p : Nat} (hsub : ∀ c ∈ Γ, c ∈ Γ') :
    AtomDer Γ p → AtomDer Γ' p
  | .hyp h => .hyp (hsub _ h)
  | .detach himp hd => .detach (hsub _ himp) (atomDer_mono hsub hd)

theorem atomDer_of_mem {Γ : List Formula} {p : Nat} (h : Formula.atom p ∈ Γ) :
    AtomDer Γ p := .hyp h

theorem atomDer_detach {Γ : List Formula} {p q : Nat}
    (himp : Formula.imp (Formula.atom p) (Formula.atom q) ∈ Γ) (hd : AtomDer Γ p) :
    AtomDer Γ q := .detach himp hd

/-- `AtomDer` depends only on membership, so it reorders contexts. -/
theorem atomDer_congr {Γ Γ' : List Formula} {p : Nat} (h : ∀ c, c ∈ Γ ↔ c ∈ Γ') :
    AtomDer Γ p → AtomDer Γ' p :=
  atomDer_mono (fun c hc => (h c).mp hc)

/-- Removing a derivable atom from the context: if `b` is reachable from `Γ`, the
closure of `atom b :: Γ₁` over `Γ₁ ⊆ Γ` is the closure of `Γ`. -/
theorem atomDer_cons_elim {Γ Γ₁ : List Formula} {b p : Nat} (hb : AtomDer Γ b)
    (hd : AtomDer (Formula.atom b :: Γ₁) p) (hsub : ∀ c ∈ Γ₁, c ∈ Γ) : AtomDer Γ p := by
  revert hb hsub
  induction hd with
  | hyp h =>
      intro hb hsub
      rcases List.mem_cons.mp h with he | h'
      · cases he
        exact hb
      · exact .hyp (hsub _ h')
  | detach himp _ ih =>
      intro hb hsub
      rcases List.mem_cons.mp himp with he | he
      · cases he
      · exact .detach (hsub _ he) (ih hb hsub)

/-- From an `AtomDer` closure member, build a cut-free derivation whose right
context contains the atom. -/
theorem exists_cutfree_of_atomDer {Γ : List Formula} {p : Nat} (hd : AtomDer Γ p) :
    ∀ Δ : List Formula, Formula.atom p ∈ Δ → ∃ s : SDer true Γ Δ, cutCount s = 0 := by
  induction hd with
  | hyp h =>
      intro Δ hΔ
      exact ⟨.ax h hΔ, rfl⟩
  | detach himp _ ih =>
      intro Δ hΔ
      obtain ⟨s1, hc1⟩ := ih (Formula.atom _ :: Δ) List.mem_cons_self
      exact ⟨.sImpL himp (fun c hc => hc) s1 (.ax List.mem_cons_self hΔ), by simp [hc1]⟩

/-- **Identity completeness, forward direction, over one implication layer.** -/
theorem atomic_cutfree_frag1 {Γ Δ : List Formula} (s : SDer true Γ Δ) (hcut : cutCount s = 0)
    (hΓ : Frag1List Γ) (hΔ : AtomicList Δ) :
    Formula.bot ∈ Γ ∨ ∃ p, Formula.atom p ∈ Δ ∧ AtomDer Γ p := by
  induction s with
  | ax hp hq => exact Or.inr ⟨_, hq, .hyp hp⟩
  | botL hb => exact Or.inl hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      obtain ⟨a, b, hx, hy⟩ := frag1F_imp (hΓ _ hm)
      subst hx
      subst hy
      have hcut1 : cutCount s1 = 0 := by rw [cutCount_sImpL] at hcut; omega
      have hcut2 : cutCount s2 = 0 := by rw [cutCount_sImpL] at hcut; omega
      have h1 := ih1 hcut1 (fun c hc => hΓ c (hsub c hc))
        (atomicList_atom_cons_iff.mpr hΔ)
      have h2 := ih2 hcut2 (frag1List_cons_atom (fun c hc => hΓ c (hsub c hc))) hΔ
      rcases h1 with hb | ⟨m, hmΔ, hmd⟩
      · exact Or.inl (hsub _ hb)
      · rcases List.mem_cons.mp hmΔ with hma | hmΔ'
        · cases hma
          rcases h2 with hb | ⟨q, hqΔ, hqd⟩
          · rcases List.mem_cons.mp hb with he | hb'
            · cases he
            · exact Or.inl (hsub _ hb')
          · exact Or.inr ⟨q, hqΔ,
              atomDer_cons_elim (atomDer_detach hm (atomDer_mono hsub hmd)) hqd hsub⟩
        · exact Or.inr ⟨m, hmΔ', atomDer_mono hsub hmd⟩
  | sImpR hm _ _ _ => exact absurd (hΔ _ hm) (by simp [AtomicF])
  | sFour hm _ _ _ => exact absurd (hΔ _ hm) (by simp [AtomicF])
  | sT hm _ _ =>
      rcases hΓ _ hm with h' | ⟨a, b, he⟩
      · exact absurd h' (by simp [AtomicF])
      · cases he
  | sMon h1 _ _ _ _ _ _ =>
      rcases hΓ _ h1 with h' | ⟨a, b, he⟩
      · exact absurd h' (by simp [AtomicF])
      · cases he
  | sD1 h1 _ _ =>
      rcases hΓ _ h1 with h' | ⟨a, b, he⟩
      · exact absurd h' (by simp [AtomicF])
      · cases he
  | sD2 h1 _ _ _ _ _ =>
      rcases hΓ _ h1 with h' | ⟨a, b, he⟩
      · exact absurd h' (by simp [AtomicF])
      · cases he
  | sCut hc _ _ _ => rw [cutCount_sCut] at hcut; omega

/-- **Identity completeness over one implication layer.**  For a `Frag1List`
left context and an atomic right context, cut-free derivability is exactly the
reachability closure: `⊥` on the left, or an atom of the right context reachable
from the left context by detachment. -/
theorem exists_cutfree_frag1_iff {Γ Δ : List Formula} (hΓ : Frag1List Γ)
    (hΔ : AtomicList Δ) :
    (∃ s : SDer true Γ Δ, cutCount s = 0) ↔
      (Formula.bot ∈ Γ ∨ ∃ p, Formula.atom p ∈ Δ ∧ AtomDer Γ p) := by
  constructor
  · rintro ⟨s, hc⟩
    exact atomic_cutfree_frag1 s hc hΓ hΔ
  · rintro (hb | ⟨p, hp, hd⟩)
    · exact ⟨.botL hb, rfl⟩
    · exact exists_cutfree_of_atomDer hd Δ hp

/-! ## 2. One implication layer on the right

`sImpR` puts its principal in the right context, so a right context of the form
`A ++ [atom a → atom b]` occurs in the `sImpL` recursion of §1.  The characterization
below is closed: `⊥` on the left, an atom of `A` reachable from the augmented context
`atom a :: Γ`, or the consequent `b` reachable from that augmented context. -/

theorem atomicF_box_false {b : Formula} (h : AtomicF (Formula.box b)) : False :=
  h

theorem atomicF_ob_false {φ ψ : Formula} (h : AtomicF (Formula.ob φ ψ)) : False :=
  h

theorem frag1F_box_false {b : Formula} (h : Frag1F (Formula.box b)) : False := by
  rcases h with h' | ⟨a, c, he⟩
  · exact atomicF_box_false h'
  · cases he

theorem frag1F_ob_false {φ ψ : Formula} (h : Frag1F (Formula.ob φ ψ)) : False := by
  rcases h with h' | ⟨a, c, he⟩
  · exact atomicF_ob_false h'
  · cases he

/-- The two-atom context is order-insensitive. -/
theorem mem_cons_swap {a b c : Formula} {l : List Formula} :
    (c ∈ a :: b :: l ↔ c ∈ b :: a :: l) := by
  simp only [List.mem_cons]
  constructor
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  · rintro (rfl | rfl | h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)

/-- Closure over `atom a :: Γ₁` embeds into closure over `atom a :: Γ` when
`Γ₁ ⊆ Γ`. -/
theorem atomDer_cons_mono {Γ Γ₁ : List Formula} {a : Nat} (hsub : ∀ c ∈ Γ₁, c ∈ Γ) :
    ∀ {m : Nat}, AtomDer (Formula.atom a :: Γ₁) m → AtomDer (Formula.atom a :: Γ) m :=
  fun hd => atomDer_mono (fun c hc => by
    rcases List.mem_cons.mp hc with he | hc'
    · cases he
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub _ hc')) hd

/-- Detach a context implication from a closure over the augmented context. -/
theorem atomDer_detach_cons {Γ Γ₁ : List Formula} {a u v : Nat}
    (hm : Formula.imp (Formula.atom u) (Formula.atom v) ∈ Γ)
    (hmd : AtomDer (Formula.atom a :: Γ₁) u) (hsub : ∀ c ∈ Γ₁, c ∈ Γ) :
    AtomDer (Formula.atom a :: Γ) v :=
  AtomDer.detach (List.mem_cons_of_mem _ hm) (atomDer_cons_mono hsub hmd)

/-- Eliminate the inner of two leading atoms. -/
theorem atomDer_cons_cons_elim {Γ Γ₁ : List Formula} {a v p : Nat}
    (hv : AtomDer (Formula.atom a :: Γ) v)
    (hd : AtomDer (Formula.atom a :: Formula.atom v :: Γ₁) p)
    (hsub : ∀ c ∈ Γ₁, c ∈ Γ) : AtomDer (Formula.atom a :: Γ) p :=
  atomDer_cons_elim hv (atomDer_congr (fun _ => mem_cons_swap) hd)
    (fun c hc => by
      rcases List.mem_cons.mp hc with he | hc'
      · cases he
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub _ hc'))

/-- **Identity completeness, right context one implication layer.**  For a
`Frag1List` left context and a right context whose members are atomic or the
principal `atom a → atom b`, cut-free derivability forces one of: `⊥` on the left,
an atom of the right context reachable from `atom a :: Γ`, or `b` reachable from
`atom a :: Γ` while the principal is present. -/
theorem exists_cutfree_imp_right_aux {a b : Nat} :
    ∀ {Γ : List Formula} (hΓ : Frag1List Γ) {Δ : List Formula}
      (hΔ : ∀ c ∈ Δ, AtomicF c ∨ c = Formula.imp (Formula.atom a) (Formula.atom b)),
      ∀ s : SDer true Γ Δ, cutCount s = 0 →
        (Formula.bot ∈ Γ ∨
          (∃ m, Formula.atom m ∈ Δ ∧ AtomDer (Formula.atom a :: Γ) m) ∨
          (Formula.imp (Formula.atom a) (Formula.atom b) ∈ Δ ∧
            AtomDer (Formula.atom a :: Γ) b)) := by
  intro Γ hΓ Δ hΔ s
  revert hΓ hΔ
  induction s with
  | ax hp hq =>
      intro hΓ hΔ _
      rcases hΔ _ hq with hA | he
      · exact Or.inr (Or.inl ⟨_, hq, .hyp (List.mem_cons_of_mem _ hp)⟩)
      · cases he
  | botL hb =>
      intro hΓ hΔ _
      exact Or.inl hb
  | sImpL hm hsub s1 s2 ih1 ih2 =>
      intro hΓ hΔ hcut
      obtain ⟨u, v, hx, hy⟩ := frag1F_imp (hΓ _ hm)
      subst hx
      subst hy
      have hcut1 : cutCount s1 = 0 := by rw [cutCount_sImpL] at hcut; omega
      have hcut2 : cutCount s2 = 0 := by rw [cutCount_sImpL] at hcut; omega
      have h1 := ih1 (fun c hc => hΓ c (hsub c hc))
        (fun c hc => by
          rcases List.mem_cons.mp hc with he | hc'
          · cases he
            exact Or.inl trivial
          · exact hΔ c hc') hcut1
      have h2 := ih2 (frag1List_cons_atom (fun c hc => hΓ c (hsub c hc))) hΔ hcut2
      rcases h1 with hb | ⟨m, hmΔ, hmd⟩ | ⟨hP, hmd⟩
      · exact Or.inl (hsub _ hb)
      · rcases List.mem_cons.mp hmΔ with hma | hmΔ'
        · -- the antecedent itself is reachable: detach it
          cases hma
          have hyv := atomDer_detach_cons hm hmd hsub
          rcases h2 with hb | ⟨q, hqΔ, hqd⟩ | ⟨hP', hqd⟩
          · rcases List.mem_cons.mp hb with he | hb'
            · cases he
            · exact Or.inl (hsub _ hb')
          · exact Or.inr (Or.inl ⟨q, hqΔ, atomDer_cons_cons_elim hyv hqd hsub⟩)
          · exact Or.inr (Or.inr ⟨hP', atomDer_cons_cons_elim hyv hqd hsub⟩)
        · exact Or.inr (Or.inl ⟨m, hmΔ', atomDer_cons_mono hsub hmd⟩)
      · rcases List.mem_cons.mp hP with he | hP'
        · cases he
        · exact Or.inr (Or.inr ⟨hP', atomDer_cons_mono hsub hmd⟩)
  | sImpR hm hsub s0 ih =>
      intro hΓ hΔ hcut
      rcases hΔ _ hm with hA | he
      · exact absurd hA (by simp [AtomicF])
      · cases he
        have hcut0 : cutCount s0 = 0 := by rw [cutCount_sImpR] at hcut; exact hcut
        have h1 := ih (frag1List_cons_atom hΓ)
          (fun c hc => by
            rcases List.mem_cons.mp hc with he | hc'
            · cases he
              exact Or.inl trivial
            · exact hΔ c (hsub c hc')) hcut0
        rcases h1 with hb | ⟨m, hmΔ, hmd⟩ | ⟨hP', hmd⟩
        · rcases List.mem_cons.mp hb with he | hb'
          · cases he
          · exact Or.inl hb'
        · rcases List.mem_cons.mp hmΔ with hmb | hmΔ'
          · cases hmb
            exact Or.inr (Or.inr ⟨hm,
              atomDer_cons_elim (AtomDer.hyp List.mem_cons_self) hmd (fun c hc => hc)⟩)
          · exact Or.inr (Or.inl ⟨m, hsub _ hmΔ',
              atomDer_cons_elim (AtomDer.hyp List.mem_cons_self) hmd (fun c hc => hc)⟩)
        · rcases List.mem_cons.mp hP' with he | hP''
          · cases he
          · exact Or.inr (Or.inr ⟨hsub _ hP'',
              atomDer_cons_elim (AtomDer.hyp List.mem_cons_self) hmd (fun c hc => hc)⟩)
  | sFour hm _ _ _ =>
      intro hΓ hΔ _
      rcases hΔ _ hm with hA | he
      · exact absurd hA (by simp [AtomicF])
      · cases he
  | sT hm _ _ =>
      intro hΓ hΔ _
      exact (frag1F_box_false (hΓ _ hm)).elim
  | sMon h1 _ _ _ _ _ _ =>
      intro hΓ hΔ _
      exact (frag1F_ob_false (hΓ _ h1)).elim
  | sD1 h1 _ _ =>
      intro hΓ hΔ _
      exact (frag1F_ob_false (hΓ _ h1)).elim
  | sD2 h1 _ _ _ _ _ =>
      intro hΓ hΔ _
      exact (frag1F_ob_false (hΓ _ h1)).elim
  | sCut hc _ _ _ =>
      intro hΓ hΔ hcut
      rw [cutCount_sCut] at hcut
      omega

/-- **Cut-free derivability of a single-implication right context.**  For
`Frag1List Γ` and atoms `a`, `b`:
`(∃ s : SDer true Γ [atom a → atom b], cutCount s = 0) ↔ (⊥ ∈ Γ ∨ AtomDer (atom a :: Γ) b)`. -/
theorem exists_cutfree_imp_right_iff {Γ : List Formula} {a b : Nat} (hΓ : Frag1List Γ) :
    (∃ s : SDer true Γ [Formula.imp (Formula.atom a) (Formula.atom b)], cutCount s = 0) ↔
      (Formula.bot ∈ Γ ∨ AtomDer (Formula.atom a :: Γ) b) := by
  constructor
  · rintro ⟨s, hc⟩
    rcases exists_cutfree_imp_right_aux (a := a) (b := b) hΓ
      (Δ := [Formula.imp (Formula.atom a) (Formula.atom b)])
      (fun c hc' => by rw [List.mem_singleton] at hc'; exact Or.inr hc') s hc with
      h | ⟨m, hm, _⟩ | ⟨_, hd⟩
    · exact Or.inl h
    · rw [List.mem_singleton] at hm
      cases hm
    · exact Or.inr hd
  · rintro (hb | hd)
    · exact ⟨.botL hb, rfl⟩
    · obtain ⟨s0, hc0⟩ := exists_cutfree_of_atomDer hd [Formula.atom b] List.mem_cons_self
      exact ⟨.sImpR (x := Formula.atom a) (y := Formula.atom b)
        (Δ := [Formula.imp (Formula.atom a) (Formula.atom b)]) (Δ₁ := [])
        List.mem_cons_self (by intro c hc; simp at hc) s0, by simpa using hc0⟩

/-- **Identity completeness for a single atom on the right.** -/
theorem exists_cutfree_singleton_iff {Γ : List Formula} {v : Formula} (hΓ : Frag1List Γ)
    (hv : AtomicF v) :
    (∃ s : SDer true Γ [v], cutCount s = 0) ↔
      (Formula.bot ∈ Γ ∨ ∃ m, v = Formula.atom m ∧ AtomDer Γ m) := by
  refine (exists_cutfree_frag1_iff hΓ (atomicList_cons_iff.mpr ⟨hv, atomicList_nil⟩)).trans ?_
  constructor
  · rintro (hb | ⟨p, hp, hd⟩)
    · exact Or.inl hb
    · rw [List.mem_singleton] at hp
      exact Or.inr ⟨p, hp.symm, hd⟩
  · rintro (hb | ⟨m, rfl, hd⟩)
    · exact Or.inl hb
    · exact Or.inr ⟨m, List.mem_singleton_self _, hd⟩

/-- The atoms reachable from two atoms plus an atomic list are among those atoms. -/
theorem atomDer_two_atoms {Γ : List Formula} {u n v : Nat} (hΓ : AtomicList Γ)
    (h : AtomDer (Formula.atom u :: Formula.atom n :: Γ) v) :
    v = u ∨ v = n ∨ Formula.atom v ∈ Γ := by
  induction h with
  | hyp hmem =>
      rcases List.mem_cons.mp hmem with he | hmem'
      · cases he
        exact Or.inl rfl
      · rcases List.mem_cons.mp hmem' with he | hmem''
        · cases he
          exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr hmem'')
  | detach himp _ _ =>
      rcases List.mem_cons.mp himp with he | he
      · cases he
      · rcases List.mem_cons.mp he with he2 | he2
        · cases he2
        · exact absurd (hΓ _ he2) (by simp [AtomicF])

/-- **The generalized leaf no-go.**  When `Γ` is atomic and misses `⊥`, and the
consequent atom `atom v` is not `p`, not the antecedent, and not in `Γ`, the leaf
sequent `p, Γ ⊢ atom u → atom v` has no cut-free derivation.  This extends
`GbMDLLeafSeq.no_cutfree_singleton_atoms` from atomic `y` to the whole
one-implication fragment. -/
theorem no_cutfree_leaf_imp {Γ : List Formula} {n u v : Nat}
    (hΓ : AtomicList Γ) (hbn : Formula.bot ∉ Γ) (hvn : v ≠ n) (hvu : v ≠ u)
    (hvΓ : Formula.atom v ∉ Γ) :
    ¬ ∃ s : SDer true (Formula.atom n :: Γ) [Formula.imp (Formula.atom u) (Formula.atom v)],
      cutCount s = 0 := by
  intro h
  have hfrag : Frag1List (Formula.atom n :: Γ) :=
    frag1List_cons_atom (frag1List_of_atomicList hΓ)
  rcases (exists_cutfree_imp_right_iff (Γ := Formula.atom n :: Γ) (a := u) (b := v) hfrag).mp h
    with hb | hd
  · rcases List.mem_cons.mp hb with he | hb'
    · cases he
    · exact hbn hb'
  · rcases atomDer_two_atoms hΓ hd with he | he | he
    · exact hvu he
    · exact hvn he
    · exact hvΓ he

/-! ## 3. The criterion on the widened principal layer

The cut node stays the two-principal `HardShape` family of `GbMDLLeafSeq`, with
atomic `Γ`.  The left principal `p → y` may now have its consequent `y` anywhere in
the one-implication fragment; the right principal `z → p` keeps `z` atomic.  The
leaf conditions are decided by §1/§2. -/

/-- The weight of a `→R` node whose premise is cut-free. -/
theorem weight_sImpR_of_cutfree {Γ Δ Δ₁ : List Formula} {x y : Formula}
    {hm : Formula.imp x y ∈ Δ} {hsub : ∀ z ∈ Δ₁, z ∈ Δ}
    {s : SDer true (x :: Γ) (y :: Δ₁)} (hcut : cutCount s = 0) :
    weight (SDer.sImpR hm hsub s) = weight s + 1 := by
  simp only [weight, cutCount_sImpR, ssize_sImpR, hcut]
  omega

/-- **The left-leaf reconstruction.**  If the left leaf sequent `p, Γ ⊢ y` has a
cut-free derivation obeying the cut node's own `NoCopy` discipline, and it is light
enough, the cut node is settled. -/
theorem settled_of_leaf_left {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (s : SDer true (Formula.atom n :: Γ) [y]) (hcut : cutCount s = 0)
    (hw : weight s + 1 < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq'))
    (hav : ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  have hw' : weight (SDer.sImpR (x := Formula.atom n) (y := y)
      (Δ := twoΔ n y z) (Δ₁ := ([] : List Formula))
      List.mem_cons_self (by intro c hc; simp at hc) s)
      < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    rw [weight_sImpR_of_cutfree hcut]
    exact hw
  refine settled_of_cutfree_avoids (w := SDer.sImpR (x := Formula.atom n) (y := y)
      (Δ := twoΔ n y z) (Δ₁ := ([] : List Formula))
      List.mem_cons_self (by intro c hc; simp at hc) s) hw' ?_ (by simp [hcut])
  intro a hnc
  rw [noCopy_sImpR_iff]
  refine ⟨by simp, ?_⟩
  rw [leafCut_noCopy_iff] at hnc
  exact hav a hnc.1 hnc.2

/-- **The right-leaf reconstruction.**  Same, for `z, Γ ⊢ p`. -/
theorem settled_of_leaf_right {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (s : SDer true (z :: Γ) [Formula.atom n]) (hcut : cutCount s = 0)
    (hw : weight s + 1 < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq'))
    (hav : ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  have hw' : weight (SDer.sImpR (x := z) (y := Formula.atom n)
      (Δ := twoΔ n y z) (Δ₁ := ([] : List Formula))
      (by simp [twoΔ]) (by intro c hc; simp at hc) s)
      < weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    rw [weight_sImpR_of_cutfree hcut]
    exact hw
  refine settled_of_cutfree_avoids (w := SDer.sImpR (x := z) (y := Formula.atom n)
      (Δ := twoΔ n y z) (Δ₁ := ([] : List Formula))
      (by simp [twoΔ]) (by intro c hc; simp at hc) s) hw' ?_ (by simp [hcut])
  intro a hnc
  rw [noCopy_sImpR_iff]
  refine ⟨by simp, ?_⟩
  rw [leafCut_noCopy_iff] at hnc
  exact hav a hnc.1 hnc.2

/-- **The `⊥`-left reconstruction.** -/
theorem settled_of_bot {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hb : Formula.bot ∈ Γ) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  refine settled_of_cutfree_avoids (w := .botL hb) ?_ ?_ (by simp)
  · rw [leafCut_weight]
    simp only [weight, cutCount_botL, ssize_botL]
    omega
  · intro a _
    rw [noCopy_botL]
    trivial

/-- **The left-principal reconstruction** (`reconLeft`), fragment-independent. -/
theorem settled_of_principal_left {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hyn : y ≠ Formula.atom n)
    (hmem : Formula.imp (Formula.atom n) y ∈ Δu ∨ Formula.imp (Formula.atom n) y ∈ Δv) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  have hpmem : Formula.atom n ∈ Δu := by
    rcases List.mem_cons.mp hq with he | h'
    · exact absurd he.symm hyn
    · exact h'
  have hw : weight (reconLeft Γ n y z) <
      weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    rw [leafCut_weight, reconLeft_weight]
    omega
  refine settled_of_cutfree_avoids (w := reconLeft Γ n y z) hw ?_
    (reconLeft_cutCount Γ n y z)
  intro a hnc
  rw [leafCut_noCopy_iff] at hnc
  refine reconLeft_noCopy Γ n y z ?_ ?_
  · intro h'
    rcases hmem with hm | hm
    · exact hnc.1 (h' ▸ hm)
    · exact hnc.2 (h' ▸ hm)
  · intro h'
    exact hnc.1 (h' ▸ hpmem)

/-- **The right-principal reconstruction** (`reconRight`), fragment-independent. -/
theorem settled_of_principal_right {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hmem : Formula.imp z (Formula.atom n) ∈ Δu ∨ Formula.imp z (Formula.atom n) ∈ Δv) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  have hw : weight (reconRight Γ n y z) <
      weight (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    rw [leafCut_weight, reconRight_weight]
    omega
  refine settled_of_cutfree_avoids (w := reconRight Γ n y z) hw ?_
    (reconRight_cutCount Γ n y z)
  intro a hnc
  rw [leafCut_noCopy_iff] at hnc
  refine reconRight_noCopy Γ n y z ?_
  intro h'
  rcases hmem with hm | hm
  · exact hnc.1 (h' ▸ hm)
  · exact hnc.2 (h' ▸ hm)

/-- The decidable left-leaf condition: the left leaf `p, Γ ⊢ y` closes by identity
completeness (§1/§2), and the needed witness is tail-free and weighs at most two. -/
def LeafLeftOK (Γ : List Formula) (n : Nat) (y : Formula) : Prop :=
  Formula.bot ∈ Γ ∨
    (∃ m, y = Formula.atom m ∧ Formula.atom m ∈ Γ) ∨
    (∃ u v, y = Formula.imp (Formula.atom u) (Formula.atom v) ∧
      (v = u ∨ v = n ∨ Formula.atom v ∈ Γ))

/-- The decidable right-leaf condition (`z` atomic). -/
def LeafRightOK (Γ : List Formula) (z : Formula) : Prop :=
  Formula.bot ∈ Γ ∨ z = Formula.bot

/-- The left leaf closing on an atom of `Γ`. -/
def leafAxAtom {Γ : List Formula} {n m : Nat} (hm : Formula.atom m ∈ Γ) :
    SDer true (Formula.atom n :: Γ) [Formula.atom m] :=
  .ax (List.mem_cons_of_mem _ hm) List.mem_cons_self

theorem leafAxAtom_weight {Γ : List Formula} {n m : Nat} (hm : Formula.atom m ∈ Γ) :
    weight (leafAxAtom hm : SDer true (Formula.atom n :: Γ) [Formula.atom m]) = 1 := by
  simp [leafAxAtom, weight]

theorem leafAxAtom_cutCount {Γ : List Formula} {n m : Nat} (hm : Formula.atom m ∈ Γ) :
    cutCount (leafAxAtom hm : SDer true (Formula.atom n :: Γ) [Formula.atom m]) = 0 := rfl

theorem leafAxAtom_noCopy {Γ : List Formula} {n m : Nat} (hm : Formula.atom m ∈ Γ)
    (a : Formula) : NoCopy a (leafAxAtom hm : SDer true (Formula.atom n :: Γ) [Formula.atom m]) :=
  noCopy_ax.mpr trivial

/-- The left leaf closing on `atom u → atom v` through one of the atoms of
`atom u :: atom n :: Γ`. -/
def leafAxImp {Γ : List Formula} {n u v : Nat}
    (hmem : Formula.atom v ∈ Formula.atom u :: Formula.atom n :: Γ) :
    SDer true (Formula.atom n :: Γ) [Formula.imp (Formula.atom u) (Formula.atom v)] :=
  .sImpR (x := Formula.atom u) (y := Formula.atom v)
    (Δ := [Formula.imp (Formula.atom u) (Formula.atom v)]) (Δ₁ := ([] : List Formula))
    List.mem_cons_self (by intro c hc; simp at hc)
    (.ax (p := v) hmem List.mem_cons_self)

theorem leafAxImp_weight {Γ : List Formula} {n u v : Nat}
    (hmem : Formula.atom v ∈ Formula.atom u :: Formula.atom n :: Γ) :
    weight (leafAxImp hmem :
      SDer true (Formula.atom n :: Γ) [Formula.imp (Formula.atom u) (Formula.atom v)]) = 2 := by
  simp [leafAxImp, weight]

theorem leafAxImp_cutCount {Γ : List Formula} {n u v : Nat}
    (hmem : Formula.atom v ∈ Formula.atom u :: Formula.atom n :: Γ) :
    cutCount (leafAxImp hmem :
      SDer true (Formula.atom n :: Γ) [Formula.imp (Formula.atom u) (Formula.atom v)]) = 0 := by
  simp [leafAxImp]

theorem leafAxImp_noCopy {Γ : List Formula} {n u v : Nat}
    (hmem : Formula.atom v ∈ Formula.atom u :: Formula.atom n :: Γ) (a : Formula) :
    NoCopy a (leafAxImp hmem :
      SDer true (Formula.atom n :: Γ) [Formula.imp (Formula.atom u) (Formula.atom v)]) := by
  rw [leafAxImp, noCopy_sImpR_iff, noCopy_ax]
  exact ⟨by simp, trivial⟩

/-- **The left leaf condition suffices.** -/
theorem settled_of_leaf_left_concrete {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (h : LeafLeftOK Γ n y) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  rcases h with hb | ⟨m, rfl, hmΓ⟩ | ⟨u, v, rfl, hv⟩
  · exact settled_of_bot hsub hp hq hsub' hp' hq' hb
  · refine settled_of_leaf_left hsub hp hq hsub' hp' hq'
      (leafAxAtom hmΓ) (leafAxAtom_cutCount hmΓ) ?_ ?_
    · rw [leafAxAtom_weight, leafCut_weight]
      omega
    · intro a _ _
      exact leafAxAtom_noCopy hmΓ a
  · have hmem : Formula.atom v ∈ Formula.atom u :: Formula.atom n :: Γ := by
      rcases hv with he | he | he
      · rw [he]
        exact List.mem_cons_self
      · rw [he]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
    refine settled_of_leaf_left hsub hp hq hsub' hp' hq'
      (leafAxImp hmem) (leafAxImp_cutCount hmem) ?_ ?_
    · rw [leafAxImp_weight, leafCut_weight]
      omega
    · intro a _ _
      exact leafAxImp_noCopy hmem a

/-- **The right leaf condition suffices.** -/
theorem settled_of_leaf_right_concrete {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (h : LeafRightOK Γ z) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
  rcases h with hb | rfl
  · exact settled_of_bot hsub hp hq hsub' hp' hq' hb
  · have hw : weight (reconLeafRight Γ n y) <
        weight (leafCut Γ n y Formula.bot Δu Δv hsub hp hq hsub' hp' hq') := by
      rw [leafCut_weight, reconLeafRight_weight]
      omega
    refine settled_of_cutfree_avoids (w := reconLeafRight Γ n y) hw ?_
      (reconLeafRight_cutCount Γ n y)
    intro a _
    exact reconLeafRight_noCopy Γ n y a

/-! ### 3.1 The necessity: settledness forces a principal in a tail or a
disciplined leaf derivation -/

/-- **The necessary half on the widened principal layer.**  For atomic `Γ` and
*arbitrary* principals, a settled member has either a principal in an explicit tail
or a cut-free leaf derivation whose explicit tails avoid everything the cut node
avoids.  Only `AtomicList Γ` is used: the statement is fragment-independent in `y`,
`z`. -/
theorem settled_cutfree_leaves {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hs : Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) :
    (∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
      (∃ s : SDer true (Formula.atom n :: Γ) [y], cutCount s = 0 ∧
        ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s) ∨
      (∃ s : SDer true (z :: Γ) [Formula.atom n], cutCount s = 0 ∧
        ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s) := by
  obtain ⟨w, hcut, hav⟩ := settled_cutfree_avoids hs
  by_cases hP : ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
      (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))
  · exact Or.inl hP
  · have hPy : NoCopy (Formula.imp (Formula.atom n) y) w := by
      refine hav _ ?_
      rw [leafCut_noCopy_iff]
      exact ⟨fun h' => hP ⟨_, Or.inl h', Or.inl rfl⟩,
        fun h' => hP ⟨_, Or.inr h', Or.inl rfl⟩⟩
    have hPz : NoCopy (Formula.imp z (Formula.atom n)) w := by
      refine hav _ ?_
      rw [leafCut_noCopy_iff]
      exact ⟨fun h' => hP ⟨_, Or.inl h', Or.inr rfl⟩,
        fun h' => hP ⟨_, Or.inr h', Or.inr rfl⟩⟩
    cases w with
    | ax hpw hqw =>
        rcases mem_twoΔ_cases hqw with h' | h' <;> cases h'
    | botL hb =>
        exact Or.inr (Or.inl ⟨.botL (List.mem_cons_of_mem _ hb), rfl,
          fun a _ _ => noCopy_botL.mpr trivial⟩)
    | sImpL hmw _ _ _ =>
        exact absurd (hΓ _ hmw) (by simp [AtomicF])
    | sFour hmw _ _ =>
        rcases mem_twoΔ_cases hmw with h' | h' <;> cases h'
    | sT hmw _ _ =>
        exact absurd (hΓ _ hmw) (by simp [AtomicF])
    | sMon h1 _ _ _ _ _ =>
        exact absurd (hΓ _ h1) (by simp [AtomicF])
    | sD1 h1 _ _ =>
        exact absurd (hΓ _ h1) (by simp [AtomicF])
    | sD2 h1 _ _ _ _ _ =>
        exact absurd (hΓ _ h1) (by simp [AtomicF])
    | sCut _ _ _ =>
        rw [cutCount_sCut] at hcut
        omega
    | sImpR hmw hsubw s0 =>
        rw [noCopy_sImpR_iff] at hPy hPz
        have hnil := eq_nil_of_subset_twoΔ hsubw hPy.1 hPz.1
        cases hnil
        have hcut0 : cutCount s0 = 0 := by rw [cutCount_sImpR] at hcut; exact hcut
        have hdisc : ∀ a, a ∉ Δu → a ∉ Δv → NoCopy a s0 := by
          intro a ha hb
          have hnc : NoCopy a (SDer.sCut rfl
              (leftPrem Γ n y z Δu hsub hp hq)
              (rightPrem Γ n y z Δv hsub' hp' hq')) := by
            rw [leafCut_noCopy_iff]
            exact ⟨ha, hb⟩
          have hw2 := hav a hnc
          rw [noCopy_sImpR_iff] at hw2
          exact hw2.2
        rcases mem_twoΔ_cases hmw with hxy | hxy
        · cases hxy
          exact Or.inr (Or.inl ⟨s0, hcut0, hdisc⟩)
        · cases hxy
          exact Or.inr (Or.inr ⟨s0, hcut0, hdisc⟩)

/-- The atoms reachable from one leading atom plus an atomic list. -/
theorem atomDer_single_atom {Γ : List Formula} {n m : Nat} (hΓ : AtomicList Γ)
    (h : AtomDer (Formula.atom n :: Γ) m) : m = n ∨ Formula.atom m ∈ Γ := by
  induction h with
  | hyp hmem =>
      rcases List.mem_cons.mp hmem with he | he
      · cases he
        exact Or.inl rfl
      · exact Or.inr he
  | detach himp _ _ =>
      rcases List.mem_cons.mp himp with he | he
      · cases he
      · exact absurd (hΓ _ he) (by simp [AtomicF])

/-- The atoms reachable from an atomic formula plus an atomic list. -/
theorem atomDer_atomic_cons {Γ : List Formula} {z : Formula} {m : Nat} (hz : AtomicF z)
    (hΓ : AtomicList Γ) (h : AtomDer (z :: Γ) m) : z = Formula.atom m ∨ Formula.atom m ∈ Γ := by
  induction h with
  | hyp hmem =>
      rcases List.mem_cons.mp hmem with he | he
      · exact Or.inl he.symm
      · exact Or.inr he
  | detach himp _ _ =>
      rcases List.mem_cons.mp himp with he | he
      · rcases atomicF_cases hz with hb | ⟨k, hk⟩
        · rw [hb] at he
          cases he
        · rw [hk] at he
          cases he
      · exact absurd (hΓ _ he) (by simp [AtomicF])

/-! ### 3.2 The complete criterion -/

/-- **The complete criterion on the widened principal layer.**  For atomic `Γ`
missing the cut atom, `y` in the one-implication fragment and `z` atomic, the cut node
is settled **iff** some explicit tail contains a principal, or the left leaf closes
(`LeafLeftOK`: `⊥ ∈ Γ`, or `y` atomic in `Γ`, or `y = atom u → atom v` with
`v = u`, `v = p`, or `atom v ∈ Γ`), or `z = ⊥` or `⊥ ∈ Γ`. -/
theorem settled_iff_tail_or_leaf_frag1 {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv) :
    Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
      ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
          (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        LeafLeftOK Γ n y ∨ LeafRightOK Γ z) := by
  constructor
  · intro hs
    rcases settled_cutfree_leaves hΓ hsub hp hq hsub' hp' hq' hs with
      hP | ⟨s, hcut, _⟩ | ⟨s, hcut, _⟩
    · exact Or.inl hP
    · have hfrag : Frag1List (Formula.atom n :: Γ) :=
        frag1List_cons_atom (frag1List_of_atomicList hΓ)
      rcases hy with hyA | ⟨u, v, hyv⟩
      · rcases (exists_cutfree_singleton_iff hfrag hyA).mp ⟨s, hcut⟩ with hb | ⟨m, hym, hmd⟩
        · rcases List.mem_cons.mp hb with he | hb'
          · cases he
          · exact Or.inr (Or.inl (Or.inl hb'))
        · rcases atomDer_single_atom hΓ hmd with he | hmΓ
          · exact absurd (hym.trans (by rw [he])) hyn
          · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨m, hym, hmΓ⟩)))
      · subst hyv
        rcases (exists_cutfree_imp_right_iff hfrag).mp ⟨s, hcut⟩ with hb | hd
        · rcases List.mem_cons.mp hb with he | hb'
          · cases he
          · exact Or.inr (Or.inl (Or.inl hb'))
        · rcases atomDer_two_atoms hΓ hd with he | he | he
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u, v, rfl, Or.inl he⟩)))
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u, v, rfl, Or.inr (Or.inl he)⟩)))
          · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨u, v, rfl, Or.inr (Or.inr he)⟩)))
    · have hfrag : Frag1List (z :: Γ) :=
        frag1List_cons (Or.inl hz) (frag1List_of_atomicList hΓ)
      rcases (exists_cutfree_singleton_iff hfrag (by simp : AtomicF (Formula.atom n))).mp
        ⟨s, hcut⟩ with hb | ⟨m, hm, hmd⟩
      · rcases List.mem_cons.mp hb with he | hb'
        · exact Or.inr (Or.inr (Or.inr he.symm))
        · exact Or.inr (Or.inr (Or.inl hb'))
      · have hmn : m = n := by cases hm; rfl
        subst hmn
        rcases atomDer_atomic_cons hz hΓ hmd with he | hmΓ
        · exact absurd he hzn
        · exact absurd hmΓ hpn
  · rintro (hP | hLL | hLR)
    · rcases hP with ⟨c, hmem, hc | hc⟩
      · subst hc
        exact settled_of_principal_left hsub hp hq hsub' hp' hq' hyn hmem
      · subst hc
        exact settled_of_principal_right hsub hp hq hsub' hp' hq' hmem
    · exact settled_of_leaf_left_concrete hsub hp hq hsub' hp' hq' hLL
    · exact settled_of_leaf_right_concrete hsub hp hq hsub' hp' hq' hLR

/-! ### 3.3 The residual corollary -/

/-- **The residual side on the widened principal layer.**  No principal in an
explicit tail and neither leaf condition rules out `Settled`, hence the member is a
residual. -/
theorem leafCut_cutResidual_of_no_principal_frag1 {Γ : List Formula} {n : Nat} {y z : Formula}
    {Δu Δv : List Formula}
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
    (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
    (hp : Formula.atom n ∈ Formula.atom n :: Γ)
    (hq : Formula.atom n ∈ y :: Δu)
    (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
    (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
    (hq' : Formula.atom n ∈ Formula.atom n :: Δv)
    (hnoP : ¬ ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
      (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n)))
    (hnoleaf : ¬ (LeafLeftOK Γ n y ∨ LeafRightOK Γ z)) :
    CutResidual rfl (leftPrem Γ n y z Δu hsub hp hq)
      (rightPrem Γ n y z Δv hsub' hp' hq') := by
  have hns : ¬ Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') := by
    intro hs
    rcases (settled_iff_tail_or_leaf_frag1 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq').mp
      hs with h | h
    · exact hnoP h
    · exact hnoleaf h
  rcases settled_or_residual rfl (leftPrem Γ n y z Δu hsub hp hq)
    (rightPrem Γ n y z Δv hsub' hp' hq') with h | h
  · exact absurd h hns
  · exact h

/-! ### 3.4 The criterion stated on `HardShape` itself -/

/-- **The criterion on `HardShape`, widened principal layer.** -/
theorem hardShape_settled_iff_leaf_frag1 {Γ Δ : List Formula} {n : Nat} {y z : Formula}
    {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ}
    (h : HardShape u v) (hΔ : Δ = twoΔ n y z)
    (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
    (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
    (hz : AtomicF z) (hzn : z ≠ Formula.atom n) :
    Settled (SDer.sCut rfl u v) ↔
      ((¬ NoCopy (Formula.imp (Formula.atom n) y) (SDer.sCut rfl u v) ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n)) (SDer.sCut rfl u v)) ∨
        LeafLeftOK Γ n y ∨ LeafRightOK Γ z) := by
  obtain ⟨Δu, y', z', Δv, hmem, hya, hza, haΓ, haΔ, ⟨hm, hsub, hp, hq, rfl⟩,
    ⟨hm', hsub', hp', hq', rfl⟩⟩ := h
  subst hΔ
  have hy' : y' = y := by
    have hm2 : Formula.imp (Formula.atom n) y' ∈ twoΔ n y z := by
      rcases List.mem_cons.mp hm with h' | h'
      · cases h'
      · exact h'
    rcases mem_twoΔ_cases hm2 with h' | h'
    · cases h'
      rfl
    · exfalso
      cases h'
      exact hya rfl
  have hz' : z' = z := by
    rcases mem_twoΔ_cases hm' with h' | h'
    · exfalso
      cases h'
      exact hza rfl
    · cases h'
      rfl
  cases hy'
  cases hz'
  have hmain := settled_iff_tail_or_leaf_frag1 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq'
  have hcond : ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
        (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
        LeafLeftOK Γ n y ∨ LeafRightOK Γ z) ↔
      ((¬ NoCopy (Formula.imp (Formula.atom n) y)
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ∨
        ¬ NoCopy (Formula.imp z (Formula.atom n))
          (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq')) ∨
        LeafLeftOK Γ n y ∨ LeafRightOK Γ z) := by
    rw [alphabet_iff_noCopy hsub hp hq hsub' hp' hq']
  exact hmain.trans hcond

/-! ## 4. The criterion does not survive widening the cut node's own left context

Over `Γ = [p → p]` the cut node is settled: the self-implication lets a cut-free
`sImpL` step produce `Γ ⊢ [p → q, r → p]` directly, without either leaf sequent.
Neither explicit tail contains a principal, and neither leaf is cut-free derivable
(even the disciplined versions fail, since no derivation exists at all).  So the
*sufficiency* of the criterion extends (§3) but its *necessity* does not. -/

/-- The self-implication context `[p → p]`. -/
abbrev sqΓ : List Formula := [Formula.imp (Formula.atom 0) (Formula.atom 0)]

theorem sqΓ_frag1 : Frag1List sqΓ := by
  intro c hc
  rw [sqΓ, List.mem_singleton] at hc
  subst hc
  exact Or.inr ⟨0, 0, rfl⟩

theorem sqU_hsub : ∀ c ∈ [Formula.atom 0],
    c ∈ Formula.atom 0 :: twoΔ 0 (Formula.atom 1) (Formula.atom 2) := by
  intro c hc
  rw [List.mem_singleton] at hc
  subst hc
  exact List.mem_cons_self

theorem sqU_hp : Formula.atom 0 ∈ Formula.atom 0 :: sqΓ := List.mem_cons_self

theorem sqU_hq : Formula.atom 0 ∈ Formula.atom 1 :: [Formula.atom 0] :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem sqV_hsub : ∀ c ∈ ([] : List Formula),
    c ∈ twoΔ 0 (Formula.atom 1) (Formula.atom 2) := by
  intro c hc
  simp at hc

theorem sqV_hp : Formula.atom 0 ∈ Formula.atom 2 :: Formula.atom 0 :: sqΓ :=
  List.mem_cons_of_mem _ List.mem_cons_self

theorem sqV_hq : Formula.atom 0 ∈ Formula.atom 0 :: ([] : List Formula) := List.mem_cons_self

/-- The cut node's left premise over `[p → p]`. -/
abbrev sqU : SDer true sqΓ (Formula.atom 0 :: twoΔ 0 (Formula.atom 1) (Formula.atom 2)) :=
  leftPrem sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] sqU_hsub sqU_hp sqU_hq

/-- The cut node's right premise over `[p → p]`. -/
abbrev sqV : SDer true (Formula.atom 0 :: sqΓ)
    (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) :=
  rightPrem sqΓ 0 (Formula.atom 1) (Formula.atom 2) [] sqV_hsub sqV_hp sqV_hq

/-- The first premise of the cut-free reconstruction: `[] ⊢ p, p → q, r → p`. -/
def sqW₁ : SDer true ([] : List Formula)
    (Formula.atom 0 :: twoΔ 0 (Formula.atom 1) (Formula.atom 2)) :=
  .sImpR (x := Formula.atom 0) (y := Formula.atom 1)
    (Δ := Formula.atom 0 :: twoΔ 0 (Formula.atom 1) (Formula.atom 2))
    (Δ₁ := [Formula.atom 0])
    (by simp [twoΔ])
    (by intro c hc; rw [List.mem_singleton] at hc; subst hc; simp [twoΔ])
    (.ax (p := 0) (by simp) (by simp))

/-- The second premise: `p ⊢ p → q, r → p`. -/
def sqW₂ : SDer true (Formula.atom 0 :: [])
    (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) :=
  .sImpR (x := Formula.atom 2) (y := Formula.atom 0)
    (Δ := twoΔ 0 (Formula.atom 1) (Formula.atom 2))
    (Δ₁ := ([] : List Formula))
    (by simp [twoΔ]) (by intro c hc; simp at hc)
    (.ax (p := 0) (by simp) (by simp))

/-- **The cut-free reconstruction consuming the self-implication.** -/
def sqW : SDer true sqΓ (twoΔ 0 (Formula.atom 1) (Formula.atom 2)) :=
  .sImpL (x := Formula.atom 0) (y := Formula.atom 0) (Γ₁ := ([] : List Formula))
    (by simp [sqΓ]) (by intro c hc; simp at hc) sqW₁ sqW₂

theorem sqW_weight : weight sqW = 5 := by
  simp [sqW, sqW₁, sqW₂, weight]

theorem sqW_cutCount : cutCount sqW = 0 := by
  simp [sqW, sqW₁, sqW₂]

theorem sq_cut_weight : weight (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2)
    [Formula.atom 0] [] sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) = 10 :=
  leafCut_weight sqΓ 0 (Formula.atom 1) (Formula.atom 2) [Formula.atom 0] []
    sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq

/-- **The self-implication context settles its cut node.** -/
theorem sq_settled : Settled (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2)
    [Formula.atom 0] [] sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) := by
  have hw : weight sqW < weight (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2)
      [Formula.atom 0] [] sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) := by
    rw [sq_cut_weight, sqW_weight]
    omega
  refine settled_of_cutfree_avoids (w := sqW) hw ?_ sqW_cutCount
  intro a hnc
  rw [leafCut_noCopy_iff] at hnc
  rw [sqW, noCopy_sImpL_iff]
  refine ⟨by simp, ?_, ?_⟩
  · rw [sqW₁, noCopy_sImpR_iff]
    exact ⟨by simpa using hnc.1, noCopy_ax.mpr trivial⟩
  · rw [sqW₂, noCopy_sImpR_iff]
    exact ⟨by simp, noCopy_ax.mpr trivial⟩

/-- Reachable atoms over `p :: [p → p]` are `p`. -/
theorem atomDer_sq_left {m : Nat}
    (h : AtomDer (Formula.atom 0 :: sqΓ) m) : m = 0 := by
  induction h with
  | hyp hmem =>
      rcases List.mem_cons.mp hmem with he | he
      · cases he
        rfl
      · rw [sqΓ, List.mem_singleton] at he
        cases he
  | detach himp _ _ =>
      rcases List.mem_cons.mp himp with he | he
      · cases he
      · rw [sqΓ, List.mem_singleton] at he
        cases he
        rfl

/-- Reachable atoms over `r :: [p → p]` are `r`. -/
theorem atomDer_sq_right {m : Nat}
    (h : AtomDer (Formula.atom 2 :: sqΓ) m) : m = 2 := by
  induction h with
  | hyp hmem =>
      rcases List.mem_cons.mp hmem with he | he
      · cases he
        rfl
      · rw [sqΓ, List.mem_singleton] at he
        cases he
  | detach himp hp ih =>
      rcases List.mem_cons.mp himp with he | he
      · cases he
      · rw [sqΓ, List.mem_singleton] at he
        cases he
        exact ih

/-- The left leaf `p, [p → p] ⊢ q` is not cut-free derivable. -/
theorem sq_left_leaf_und :
    ¬ ∃ s : SDer true (Formula.atom 0 :: sqΓ) [Formula.atom 1], cutCount s = 0 := by
  intro ⟨s, hc⟩
  have hfrag : Frag1List (Formula.atom 0 :: sqΓ) := frag1List_cons_atom sqΓ_frag1
  rcases (exists_cutfree_singleton_iff hfrag (by simp : AtomicF (Formula.atom 1))).mp
    ⟨s, hc⟩ with hb | ⟨m, hm, hmd⟩
  · rcases List.mem_cons.mp hb with he | hb'
    · cases he
    · rw [sqΓ] at hb'
      simp at hb'
  · have hm1 : m = 1 := by cases hm; rfl
    subst hm1
    exact absurd (atomDer_sq_left hmd) (by decide)

/-- The right leaf `r, [p → p] ⊢ p` is not cut-free derivable. -/
theorem sq_right_leaf_und :
    ¬ ∃ s : SDer true (Formula.atom 2 :: sqΓ) [Formula.atom 0], cutCount s = 0 := by
  intro ⟨s, hc⟩
  have hfrag : Frag1List (Formula.atom 2 :: sqΓ) := frag1List_cons_atom sqΓ_frag1
  rcases (exists_cutfree_singleton_iff hfrag (by simp : AtomicF (Formula.atom 0))).mp
    ⟨s, hc⟩ with hb | ⟨m, hm, hmd⟩
  · rcases List.mem_cons.mp hb with he | hb'
    · cases he
    · rw [sqΓ] at hb'
      simp at hb'
  · have hm0 : m = 0 := by cases hm; rfl
    subst hm0
    exact absurd (atomDer_sq_right hmd) (by decide)

/-- No explicit tail contains a principal. -/
theorem sq_no_principal :
    ¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
      (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
        c = Formula.imp (Formula.atom 2) (Formula.atom 0)) := by
  rintro ⟨c, hmem, he | he⟩
  · rcases hmem with h | h
    · rw [List.mem_singleton] at h
      subst h
      cases he
    · simp at h
  · rcases hmem with h | h
    · rw [List.mem_singleton] at h
      subst h
      cases he
    · simp at h

/-- **The criterion fails when the cut node's own left context leaves the atomic
fragment.**  `Γ = [p → p]` is in the one-implication fragment and the cut node is
settled — by the `sImpL` reconstruction `sqW` — yet no explicit tail contains a
principal and neither leaf sequent `p, Γ ⊢ q` / `r, Γ ⊢ p` is cut-free derivable.
So identity completeness (§1, §2) and the criterion's sufficiency (§3) extend to the
widened fragment, while its necessity does not. -/
theorem frag1_left_context_breaks_criterion :
    Frag1List sqΓ ∧
      Settled (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2)
        [Formula.atom 0] [] sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) ∧
      (¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
        (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
          c = Formula.imp (Formula.atom 2) (Formula.atom 0))) ∧
      (¬ ∃ s : SDer true (Formula.atom 0 :: sqΓ) [Formula.atom 1], cutCount s = 0) ∧
      (¬ ∃ s : SDer true (Formula.atom 2 :: sqΓ) [Formula.atom 0], cutCount s = 0) :=
  ⟨sqΓ_frag1, sq_settled, sq_no_principal, sq_left_leaf_und, sq_right_leaf_und⟩

/-! ## 5. The seventh rung on the widened principal layer -/

/-- **The seventh rung, widened and bounded.**  Records:

* identity completeness over the one-implication fragment (§1);
* identity completeness for a single-implication right context (§2);
* the generalized leaf no-go (§2);
* the exact criterion on the widened principal layer (§3), stated both on the
  explicit family and on `HardShape`;
* the residual corollary (§3);
* the failure of the criterion once the cut node's own left context is widened (§4).

The residual frontier is §4's counterexample: the criterion's necessity needs a
condition on the `sImpL` reconstructions (which the self-implication `p → p`
supplies), not merely on the two leaf sequents. -/
theorem stripe_seven_leaf_exact_frag1 :
    (∀ {Γ Δ : List Formula}, Frag1List Γ → AtomicList Δ →
      ((∃ s : SDer true Γ Δ, cutCount s = 0) ↔
        (Formula.bot ∈ Γ ∨ ∃ p, Formula.atom p ∈ Δ ∧ AtomDer Γ p))) ∧
      (∀ {Γ : List Formula} {a b : Nat}, Frag1List Γ →
        ((∃ s : SDer true Γ [Formula.imp (Formula.atom a) (Formula.atom b)], cutCount s = 0) ↔
          (Formula.bot ∈ Γ ∨ AtomDer (Formula.atom a :: Γ) b))) ∧
      (∀ {Γ : List Formula} {n u v : Nat}, AtomicList Γ → Formula.bot ∉ Γ → v ≠ n → v ≠ u →
        Formula.atom v ∉ Γ →
        ¬ ∃ s : SDer true (Formula.atom n :: Γ) [Formula.imp (Formula.atom u) (Formula.atom v)],
          cutCount s = 0) ∧
      (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
        (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
        (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
        (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
        (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
        (hp : Formula.atom n ∈ Formula.atom n :: Γ)
        (hq : Formula.atom n ∈ y :: Δu)
        (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
        (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
        (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
        Settled (leafCut Γ n y z Δu Δv hsub hp hq hsub' hp' hq') ↔
          ((∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
            (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) ∨
            LeafLeftOK Γ n y ∨ LeafRightOK Γ z)) ∧
      (∀ {Γ Δ : List Formula} {n : Nat} {y z : Formula}
        {u : SDer true Γ (Formula.atom n :: Δ)} {v : SDer true (Formula.atom n :: Γ) Δ},
        HardShape u v → Δ = twoΔ n y z →
        AtomicList Γ → Formula.atom n ∉ Γ → Frag1F y → y ≠ Formula.atom n →
        AtomicF z → z ≠ Formula.atom n →
        (Settled (SDer.sCut rfl u v) ↔
          ((¬ NoCopy (Formula.imp (Formula.atom n) y) (SDer.sCut rfl u v) ∨
            ¬ NoCopy (Formula.imp z (Formula.atom n)) (SDer.sCut rfl u v)) ∨
            LeafLeftOK Γ n y ∨ LeafRightOK Γ z))) ∧
      (∀ {Γ : List Formula} {n : Nat} {y z : Formula} {Δu Δv : List Formula}
        (hΓ : AtomicList Γ) (hpn : Formula.atom n ∉ Γ)
        (hy : Frag1F y) (hyn : y ≠ Formula.atom n)
        (hz : AtomicF z) (hzn : z ≠ Formula.atom n)
        (hsub : ∀ c ∈ Δu, c ∈ Formula.atom n :: twoΔ n y z)
        (hp : Formula.atom n ∈ Formula.atom n :: Γ)
        (hq : Formula.atom n ∈ y :: Δu)
        (hsub' : ∀ c ∈ Δv, c ∈ twoΔ n y z)
        (hp' : Formula.atom n ∈ z :: Formula.atom n :: Γ)
        (hq' : Formula.atom n ∈ Formula.atom n :: Δv),
        (¬ ∃ c, (c ∈ Δu ∨ c ∈ Δv) ∧
          (c = Formula.imp (Formula.atom n) y ∨ c = Formula.imp z (Formula.atom n))) →
        ¬ (LeafLeftOK Γ n y ∨ LeafRightOK Γ z) →
        CutResidual rfl (leftPrem Γ n y z Δu hsub hp hq)
          (rightPrem Γ n y z Δv hsub' hp' hq')) ∧
      (Frag1List sqΓ ∧
        Settled (leafCut sqΓ 0 (Formula.atom 1) (Formula.atom 2)
          [Formula.atom 0] [] sqU_hsub sqU_hp sqU_hq sqV_hsub sqV_hp sqV_hq) ∧
        (¬ ∃ c, (c ∈ [Formula.atom 0] ∨ c ∈ ([] : List Formula)) ∧
          (c = Formula.imp (Formula.atom 0) (Formula.atom 1) ∨
            c = Formula.imp (Formula.atom 2) (Formula.atom 0))) ∧
        (¬ ∃ s : SDer true (Formula.atom 0 :: sqΓ) [Formula.atom 1], cutCount s = 0) ∧
        (¬ ∃ s : SDer true (Formula.atom 2 :: sqΓ) [Formula.atom 0], cutCount s = 0)) :=
  ⟨fun hΓ hΔ => exists_cutfree_frag1_iff hΓ hΔ,
    fun hΓ => exists_cutfree_imp_right_iff hΓ,
    fun hΓ hbn hvn hvu hvΓ => no_cutfree_leaf_imp hΓ hbn hvn hvu hvΓ,
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      settled_iff_tail_or_leaf_frag1 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq',
    fun h hΔ hΓ hpn hy hyn hz hzn =>
      hardShape_settled_iff_leaf_frag1 h hΔ hΓ hpn hy hyn hz hzn,
    fun hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq' =>
      leafCut_cutResidual_of_no_principal_frag1 hΓ hpn hy hyn hz hzn hsub hp hq hsub' hp' hq',
    frag1_left_context_breaks_criterion⟩

end Scripture.Vedic.GbMDLLeafSeq2
