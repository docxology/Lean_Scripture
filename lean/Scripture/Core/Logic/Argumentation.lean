/-!
# Layer 3 — Abstract argumentation (Dung 1995) with rank-certified resolution

An argumentation framework is a finite set of arguments `Fin n` with an attack
relation.  Extensions (`Fin n → Bool`) are judged by Dung's semantics:
conflict-free, admissible, stable.

Main result (`acyclic_unique_stable`): if attacks strictly increase a rank —
e.g. a time stamp under the Talmudic maxim *hilkheta ke-vatrai*, "the law
follows the later authorities" — the framework has **exactly one** stable
extension, computed by `lab`.  Odd attack loops, by contrast, can have none, and
even loops several (see `Scripture.Talmudic.Sugya`): rank-certified temporal
stamping is precisely what turns a bifurcating dispute into a unique ruling.

Layer: **L3**.
-/

namespace Scripture.Core.Logic.Argumentation

variable {n : Nat}

/-- An argumentation framework on `Fin n`: `att a b` means `a` attacks `b`. -/
abbrev AF (n : Nat) := Fin n → Fin n → Bool

abbrev Ext (n : Nat) := Fin n → Bool

def ConflictFree (att : AF n) (S : Ext n) : Prop :=
  ∀ a b, S a = true → S b = true → att a b = false

def Defends (att : AF n) (S : Ext n) (a : Fin n) : Prop :=
  ∀ b, att b a = true → ∃ c, S c = true ∧ att c b = true

def Admissible (att : AF n) (S : Ext n) : Prop :=
  ConflictFree att S ∧ ∀ a, S a = true → Defends att S a

def Stable (att : AF n) (S : Ext n) : Prop :=
  ConflictFree att S ∧ ∀ a, S a = false → ∃ b, S b = true ∧ att b a = true

/-! ### Boolean checkers (for concrete frameworks) -/

def conflictFreeB (att : AF n) (S : Ext n) : Bool :=
  (List.finRange n).all fun a => (List.finRange n).all fun b => !(S a && S b && att a b)

def stableB (att : AF n) (S : Ext n) : Bool :=
  conflictFreeB att S &&
    (List.finRange n).all fun a => S a || (List.finRange n).any fun b => S b && att b a

theorem stableB_sound {att : AF n} {S : Ext n} (h : stableB att S = true) : Stable att S := by
  simp only [stableB, conflictFreeB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.not_eq_true', Bool.and_eq_false_imp, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true] at h
  obtain ⟨hcf, hst⟩ := h
  refine ⟨fun a b ha hb => ?_, fun a ha => ?_⟩
  · have := hcf a b
    simp_all
  · rcases hst a with h | ⟨b, _, hb, hab⟩
    · simp_all
    · exact ⟨b, hb, hab⟩

theorem stableB_complete {att : AF n} {S : Ext n} (h : Stable att S) : stableB att S = true := by
  obtain ⟨hcf, hst⟩ := h
  simp only [stableB, conflictFreeB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, List.any_eq_true]
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · cases ha : S a
    · simp
    · cases hb : S b
      · simp
      · simp [hcf a b ha hb]
  · cases ha : S a
    · obtain ⟨b, hb, hab⟩ := hst a ha
      refine Or.inr ⟨b, ?_⟩
      simp [hb, hab]
    · exact Or.inl rfl

/-! ### Rank-certified (acyclic) frameworks -/

/-- Attacks strictly increase `rank` (attackers are earlier / lower). -/
def RankCert (att : AF n) (rank : Fin n → Nat) : Prop :=
  ∀ a b, att a b = true → rank a < rank b

/-- Fuelled grounded labelling: IN iff no attacker is IN. -/
def labFuel (att : AF n) : Nat → Fin n → Bool
  | 0, _ => true
  | k + 1, b => (List.finRange n).all fun a => !(att a b) || !(labFuel att k a)

/-- With enough fuel the label no longer depends on the fuel. -/
theorem labFuel_eq (att : AF n) (rank : Fin n → Nat) (hr : RankCert att rank) :
    ∀ k j (b : Fin n), rank b < k → rank b < j → labFuel att k b = labFuel att j b
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, j + 1, b, hk, hj => by
    simp only [labFuel]
    congr 1
    funext a
    cases hab : att a b
    · rfl
    · have := hr a b hab
      rw [labFuel_eq att rank hr k j a (by omega) (by omega)]

/-- The canonical labelling. -/
def lab (att : AF n) (rank : Fin n → Nat) (b : Fin n) : Bool := labFuel att (rank b + 1) b

theorem lab_spec (att : AF n) (rank : Fin n → Nat) (hr : RankCert att rank) (b : Fin n) :
    lab att rank b = true ↔ ∀ a, att a b = true → lab att rank a = false := by
  have hb : lab att rank b = labFuel att (rank b + 1) b := rfl
  rw [hb]
  simp only [labFuel, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h a hab
    have hlt := hr a b hab
    rcases h a with h | h
    · simp [hab] at h
    · show labFuel att (rank a + 1) a = false
      rw [labFuel_eq att rank hr (rank a + 1) (rank b) a (by omega) (by omega)]; exact h
  · intro h a
    cases hab : att a b
    · exact Or.inl rfl
    · have hlt := hr a b hab
      have h' : labFuel att (rank a + 1) a = false := h a hab
      rw [labFuel_eq att rank hr (rank a + 1) (rank b) a (by omega) (by omega)] at h'
      exact Or.inr h'

/-- **Existence.** The canonical labelling is a stable extension. -/
theorem lab_stable (att : AF n) (rank : Fin n → Nat) (hr : RankCert att rank) :
    Stable att (lab att rank) := by
  refine ⟨fun a b ha hb => ?_, fun b hb => ?_⟩
  · cases hab : att a b
    · rfl
    · have := (lab_spec att rank hr b).mp hb a hab
      rw [ha] at this; cases this
  · have : ¬ ∀ a, att a b = true → lab att rank a = false := by
      intro h; rw [(lab_spec att rank hr b).mpr h] at hb; cases hb
    simp only [Classical.not_forall] at this
    obtain ⟨a, hab, ha⟩ := this
    exact ⟨a, by simpa using ha, hab⟩

/-- **Uniqueness.** Every stable extension coincides with the canonical labelling. -/
theorem stable_unique (att : AF n) (rank : Fin n → Nat) (hr : RankCert att rank)
    (S : Ext n) (hS : Stable att S) : S = lab att rank := by
  funext b
  -- strong induction on the rank of `b`
  suffices h : ∀ k, ∀ b : Fin n, rank b < k → S b = lab att rank b from h _ b (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro b hb; exact absurd hb (Nat.not_lt_zero _)
  | succ k ih =>
    intro b hb
    have attackers : ∀ a, att a b = true → S a = lab att rank a :=
      fun a hab => ih a (by have := hr a b hab; omega)
    cases hSb : S b
    · obtain ⟨a, ha, hab⟩ := hS.2 b hSb
      have hla : lab att rank a = true := by rw [← attackers a hab]; exact ha
      cases hl : lab att rank b
      · rfl
      · have := (lab_spec att rank hr b).mp hl a hab
        rw [hla] at this; cases this
    · symm
      apply (lab_spec att rank hr b).mpr
      intro a hab
      rw [← attackers a hab]
      cases hSa : S a
      · rfl
      · have := hS.1 a b hSa hSb
        rw [hab] at this; cases this

/-- **Dung's well-founded theorem (finite, rank-certified form).** -/
theorem acyclic_unique_stable (att : AF n) (rank : Fin n → Nat) (hr : RankCert att rank) :
    ∃ S, Stable att S ∧ ∀ T, Stable att T → T = S :=
  ⟨lab att rank, lab_stable att rank hr, fun T hT => stable_unique att rank hr T hT⟩

end Scripture.Core.Logic.Argumentation
