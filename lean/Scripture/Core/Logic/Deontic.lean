/-!
# Layer 3 — Deontic semantics: SDL versus preference-based dyadic obligation

Two semantics side by side, both over explicit, finite models:

* **Standard Deontic Logic (SDL).** `O p` holds at `w` when `p` holds at every
  deontically ideal alternative; seriality of the ideality relation validates
  axiom D (`¬(O p ∧ O ¬p)`).
* **Preference-based dyadic obligation** (Hansson/Lewis style).  Worlds are
  ranked (lower is better); `O(A / B)` holds when every *best* `B`-world is an
  `A`-world.  Dyadic obligations need not detach from their conditions, which is
  what lets conflicting but differently-conditioned norms coexist.

`betterNot A B` captures a permission that is nevertheless dispreferred:
`A` is open in context `B`, but no best `B`-world realizes it (cf. Ciabattoni,
Dik & Freschi 2025 on *better-not* permissions in Mīmāṃsā).

Layer: **L3**.
-/

namespace Scripture.Core.Logic.Deontic

/-! ## SDL -/

/-- A Kripke model for SDL: ideality relation `R`. -/
structure SDLFrame (W : Type) where
  R : W → W → Prop
  serial : ∀ w, ∃ v, R w v

def O {W : Type} (F : SDLFrame W) (p : W → Prop) (w : W) : Prop := ∀ v, F.R w v → p v

/-- Axiom D is valid on serial frames. -/
theorem sdl_D {W : Type} (F : SDLFrame W) (p : W → Prop) (w : W) :
    ¬ (O F p w ∧ O F (fun v => ¬ p v) w) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨v, hv⟩ := F.serial w
  exact h₂ v hv (h₁ v hv)

/-- Closure of SDL obligation under necessary consequence. -/
theorem sdl_mono {W : Type} (F : SDLFrame W) {p q : W → Prop} (hpq : ∀ v, p v → q v)
    {w : W} (h : O F p w) : O F q w := fun v hv => hpq v (h v hv)

/-! ## Preference-based dyadic obligation on finite models -/

/-- A finite ranked model: worlds `Fin k`, lower rank = better. -/
structure PrefModel (k : Nat) where
  rank : Fin k → Nat

variable {k : Nat}

abbrev Prop' (k : Nat) := Fin k → Bool

/-- `w` is a best `B`-world. -/
def best (M : PrefModel k) (B : Prop' k) (w : Fin k) : Bool :=
  B w && (List.finRange k).all fun v => !B v || decide (M.rank w ≤ M.rank v)

/-- Dyadic obligation `O(A / B)`: all best `B`-worlds are `A`-worlds, and `B` is possible. -/
def Obl (M : PrefModel k) (A B : Prop' k) : Bool :=
  (List.finRange k).any B && (List.finRange k).all fun w => !best M B w || A w

/-- Weak (dual) permission `P(A / B)`: some best `B`-world is an `A`-world. -/
def Perm (M : PrefModel k) (A B : Prop' k) : Bool :=
  (List.finRange k).any fun w => best M B w && A w

/-- "Better not": `A` is open in context `B`, yet no best `B`-world realizes it. -/
def betterNot (M : PrefModel k) (A B : Prop' k) : Bool :=
  (List.finRange k).any (fun w => B w && A w) && !Perm M A B

def top : Prop' k := fun _ => true
def bot : Prop' k := fun _ => false
def neg (A : Prop' k) : Prop' k := fun w => !A w
def conj (A B : Prop' k) : Prop' k := fun w => A w && B w

/-- Every possible condition has a best world (finite models are well-founded). -/
theorem best_exists (M : PrefModel k) (B : Prop' k) (w₀ : Fin k) (h₀ : B w₀ = true) :
    ∃ w, best M B w = true := by
  -- take a `B`-world of minimal rank
  have key : ∀ (l : List (Fin k)), (∀ v, B v = true → v ∈ l ∨ M.rank w₀ ≤ M.rank v) →
      ∃ w, B w = true ∧ ∀ v, B v = true → M.rank w ≤ M.rank v := by
    intro l
    induction l generalizing w₀ with
    | nil => intro h; exact ⟨w₀, h₀, fun v hv => (h v hv).resolve_left (by simp)⟩
    | cons x xs ih =>
      intro h
      by_cases hx : B x = true ∧ M.rank x < M.rank w₀
      · exact ih x hx.1 (fun v hv => by
          rcases h v hv with hm | hle
          · rcases List.mem_cons.mp hm with rfl | hm
            · exact Or.inr (Nat.le_refl _)
            · exact Or.inl hm
          · exact Or.inr (by omega))
      · exact ih w₀ h₀ (fun v hv => by
          rcases h v hv with hm | hle
          · rcases List.mem_cons.mp hm with rfl | hm
            · right; simp only [not_and, Nat.not_lt] at hx; exact hx hv
            · exact Or.inl hm
          · exact Or.inr hle)
  obtain ⟨w, hw, hmin⟩ := key (List.finRange k) (fun v _ => Or.inl (List.mem_finRange v))
  refine ⟨w, ?_⟩
  simp only [best, hw, Bool.true_and, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  intro v
  cases hv : B v
  · exact Or.inl rfl
  · exact Or.inr (hmin v hv)

/-- **No dyadic dilemmas on a fixed condition (D for `O(·/B)`).** -/
theorem obl_D (M : PrefModel k) (A B : Prop' k) :
    ¬ (Obl M A B = true ∧ Obl M (neg A) B = true) := by
  rintro ⟨h₁, h₂⟩
  simp only [Obl, Bool.and_eq_true, List.any_eq_true, List.mem_finRange, true_and,
    List.all_eq_true, true_implies, Bool.or_eq_true, Bool.not_eq_true', neg] at h₁ h₂
  obtain ⟨⟨w₀, hw₀⟩, hA⟩ := h₁
  obtain ⟨_, hnA⟩ := h₂
  obtain ⟨w, hw⟩ := best_exists M B w₀ hw₀
  rcases hA w with h | h
  · rw [hw] at h; cases h
  · rcases hnA w with h' | h'
    · rw [hw] at h'; cases h'
    · rw [h] at h'; cases h'

end Scripture.Core.Logic.Deontic
