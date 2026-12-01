import Scripture.Core.Logic.Argumentation

/-!
# Layer 3 — Talmudic disputes: loops, temporal stamping, and doubt rules

* **Loops** (cf. Abraham, Gabbay & Schild, "The Handling of Loops in Talmudic
  Logic, with Application to Odd and Even Loops in Argumentation", 2014).
  A mutual invalidation between two positions (even loop) admits two stable
  resolutions; a three-way cycle (odd loop) admits none.  Both facts are decided
  by exhaustive enumeration.
* **Temporal stamping.** Under *hilkheta ke-vatrai* an attack is effective only
  from a later authority against an earlier one.  Stamping turns any dispute
  into a rank-certified framework, which by `acyclic_unique_stable` has exactly
  one stable resolution.
* **Doubt rules** (cf. Gabbay & Koppel 2011, "Uncertainty Rules in Talmudic
  Reasoning"): uncertainty is resolved by *rules*, not probabilities.  A doubt
  in a Torah-level matter is resolved stringently (*safeq de-oraita
  le-ḥumra*); in a rabbinic matter leniently (*safeq de-rabbanan le-qula*).
  Majority (*rov*) decides ritual questions but not monetary ones (*ein holkhin
  be-mamon aḥar ha-rov*), where the status quo stands and the burden of proof
  lies on the claimant (*ha-motzi me-ḥavero alav ha-ra'aya*).

Layer: **L3**.
-/

namespace Scripture.Talmudic.Sugya

open Scripture.Core.Logic.Argumentation

/-! ## Even and odd loops -/

/-- Two positions invalidating each other. -/
def evenLoop : AF 2 := fun a b => a ≠ b

/-- Three positions in a cycle: 0 attacks 1, 1 attacks 2, 2 attacks 0. -/
def oddLoop : AF 3 := fun a b => b.val = (a.val + 1) % 3

def ext2 (x y : Bool) : Ext 2 := fun i => if i.val = 0 then x else y
def ext3 (x y z : Bool) : Ext 3 := fun i => if i.val = 0 then x else if i.val = 1 then y else z

theorem ext2_eta (S : Ext 2) : S = ext2 (S 0) (S 1) := by
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

theorem ext3_eta (S : Ext 3) : S = ext3 (S 0) (S 1) (S 2) := by
  funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

/-- **Odd loop: no stable resolution.** -/
theorem oddLoop_no_stable : ¬ ∃ S, Stable oddLoop S := by
  rintro ⟨S, hS⟩
  have hB := stableB_complete hS
  rw [ext3_eta S] at hB
  revert hB
  generalize S 0 = x; generalize S 1 = y; generalize S 2 = z
  revert x y z
  decide

/-- **Even loop: exactly the two one-sided resolutions are stable.** -/
theorem evenLoop_two_stable (S : Ext 2) :
    Stable evenLoop S ↔ (S 0 = true ∧ S 1 = false) ∨ (S 0 = false ∧ S 1 = true) := by
  constructor
  · intro hS
    have hB := stableB_complete hS
    rw [ext2_eta S] at hB
    revert hB
    generalize S 0 = x; generalize S 1 = y
    revert x y
    decide
  · intro h
    apply stableB_sound
    rw [ext2_eta S]
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> decide

/-! ## Temporal stamping -/

/-- Keep only attacks from a strictly later authority. -/
def stamp {n : Nat} (att : AF n) (time : Fin n → Nat) : AF n :=
  fun a b => att a b && decide (time b < time a)

/-- Stamped frameworks are rank-certified by *reverse* time: later authorities
are resolved first, so the rank is `T - time` for any bound `T`. -/
theorem stamp_rankCert {n : Nat} (att : AF n) (time : Fin n → Nat) (T : Nat)
    (hT : ∀ a, time a ≤ T) : RankCert (stamp att time) (fun a => T - time a) := by
  intro a b h
  simp only [stamp, Bool.and_eq_true, decide_eq_true_eq] at h
  have := hT a; have := hT b
  show T - time a < T - time b
  omega

/-- **Every stamped dispute has exactly one resolution.** -/
theorem stamped_unique {n : Nat} (att : AF n) (time : Fin n → Nat) :
    ∃ S, Stable (stamp att time) S ∧ ∀ T, Stable (stamp att time) T → T = S := by
  let T := (List.finRange n).foldl (fun m a => max m (time a)) 0
  have hT : ∀ a, time a ≤ T := by
    intro a
    have key : ∀ (l : List (Fin n)) (m : Nat), a ∈ l → time a ≤ l.foldl (fun m a => max m (time a)) m := by
      intro l
      induction l with
      | nil => intro m h; cases h
      | cons x xs ih =>
        intro m h
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp h with rfl | h
        · have : ∀ (l : List (Fin n)) (m : Nat), m ≤ l.foldl (fun m a => max m (time a)) m := by
            intro l; induction l with
            | nil => intro m; exact Nat.le_refl _
            | cons y ys ih' => intro m; exact Nat.le_trans (Nat.le_max_left _ _) (ih' _)
          exact Nat.le_trans (Nat.le_max_right _ _) (this xs _)
        · exact ih _ h
    exact key _ 0 (List.mem_finRange a)
  exact acyclic_unique_stable _ _ (stamp_rankCert att time T hT)

/-- The odd loop with positions voiced at times 0, 1, 2: only the later-against-earlier
attack 2 → 0 survives stamping, and the unique resolution upholds positions 1 and 2. -/
example : stableB (stamp oddLoop (fun i => i.val)) (ext3 false true true) = true := by decide

/-! ## Doubt rules (Gabbay–Koppel) -/

inductive Level | deoraita | derabbanan
  deriving DecidableEq, Repr

/-- Is an action permitted when the facts are uncertain among `possible` states? -/
def permittedUnderDoubt {σ : Type} (lvl : Level) (permittedIn : σ → Bool)
    (possible : List σ) : Bool :=
  match lvl with
  | .deoraita => possible.all permittedIn     -- le-ḥumra: every possibility must allow it
  | .derabbanan => possible.any permittedIn   -- le-qula: some possibility allowing it suffices

/-- Torah-level doubt is conservative: whatever it permits is permitted in every possible state. -/
theorem deoraita_conservative {σ : Type} (p : σ → Bool) (possible : List σ)
    (h : permittedUnderDoubt .deoraita p possible = true) : ∀ s ∈ possible, p s = true := by
  simpa [permittedUnderDoubt] using h

/-- Torah-level permission implies rabbinic-level permission whenever some state is possible. -/
theorem deoraita_implies_derabbanan {σ : Type} (p : σ → Bool) (possible : List σ)
    (hne : possible ≠ []) (h : permittedUnderDoubt .deoraita p possible = true) :
    permittedUnderDoubt .derabbanan p possible = true := by
  simp only [permittedUnderDoubt, List.all_eq_true, List.any_eq_true] at h ⊢
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil possible hne
  exact ⟨s, hs, h s hs⟩

/-- A 50/50 doubt between a permitted and a forbidden state. -/
example : permittedUnderDoubt .deoraita id [true, false] = false ∧
    permittedUnderDoubt .derabbanan id [true, false] = true := by decide

inductive Domain | ritual | monetary
  deriving DecidableEq, Repr

/-- Decide a disputed status from majority evidence and the presumptive status quo. -/
def decide' (d : Domain) (majority : Option Bool) (chazaka : Bool) : Bool :=
  match d, majority with
  | .ritual, some m => m          -- follow the majority
  | _, _ => chazaka               -- otherwise the status quo stands

/-- In monetary law the majority never dislodges possession. -/
theorem monetary_ignores_rov (m : Option Bool) (c : Bool) : decide' .monetary m c = c := by
  cases m <;> rfl

end Scripture.Talmudic.Sugya
