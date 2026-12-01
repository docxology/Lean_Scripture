import Scripture.Core.Logic.FDE

/-!
# Layer 4 — The catuṣkoṭi and modal emptiness

The four corners (*koṭi*) of the tetralemma — *is*, *is not*, *both*,
*neither* — are exactly the four Belnap–Dunn values.  Madhyamaka's rejection
of all four corners for a thesis (as in Nāgārjuna's *Mūlamadhyamakakārikā*) is
read modally, following the line of Priest and Chapman ("The Modal Catuṣkoṭi",
2026): a thesis is *empty* at a world when **no** corner holds of it
*necessarily*:

  `T(φ)  ≜  ¬□(v φ = t) ∧ ¬□(v φ = f) ∧ ¬□(v φ = b) ∧ ¬□(v φ = n)`.

Emptiness is internalized as an object-language operator `śūnya`, so it can be
iterated.  Results:

* `sunya_sunya_consistent`: the emptiness of emptiness, `T(T(φ))`, is
  satisfiable — self-referential emptiness does not trivialize;
* `empty_not_explosive`: an empty thesis coexists with an undesignated one,
  so emptiness does not explode;
* `meta_modus_tollens`: reasoning *about* emptiness, carried out in Lean's
  classical metalanguage, keeps modus tollens — even though object-level
  FDE loses it for `⊃` (`FDE.modus_tollens_fails`).

Layer: **L4** (logic engine; no premises, no custom axioms).
-/

namespace Scripture.Buddhist.Catuskoti

open Scripture.Core.Logic.FDE

/-- The four corners. -/
inductive Koti | is | isNot | both | neither
  deriving DecidableEq, Repr

def koti (x : V4) : Koti :=
  match x.tt, x.ff with
  | true, false => .is
  | false, true => .isNot
  | true, true => .both
  | false, false => .neither

def ofKoti : Koti → V4 | .is => t | .isNot => f | .both => b | .neither => n

/-- The corners are exactly the Belnap–Dunn values. -/
theorem koti_bijective : (∀ x, ofKoti (koti x) = x) ∧ (∀ c, koti (ofKoti c) = c) := by
  refine ⟨fun ⟨p, q⟩ => ?_, fun c => by cases c <;> rfl⟩
  cases p <;> cases q <;> rfl

/-! ## Modal FDE with an emptiness operator -/

inductive MFm
  | atom (i : Nat)
  | neg (φ : MFm)
  | conj (φ ψ : MFm)
  | disj (φ ψ : MFm)
  | sunya (φ : MFm)
  deriving DecidableEq, Repr

/-- A finite Kripke model with FDE-valued atoms. -/
structure Model (k : Nat) where
  R : Fin k → Fin k → Bool
  val : Fin k → Nat → V4

/-- `□(value = c)` at `w`. -/
def necIs {k : Nat} (M : Model k) (val : Fin k → V4) (c : V4) (w : Fin k) : Bool :=
  (List.finRange k).all fun u => !M.R w u || val u == c

/-- Emptiness: no corner holds necessarily. -/
def empty {k : Nat} (M : Model k) (val : Fin k → V4) (w : Fin k) : Bool :=
  [t, f, b, n].all fun c => !necIs M val c w

def mev {k : Nat} (M : Model k) : MFm → Fin k → V4
  | .atom i, w => M.val w i
  | .neg φ, w => (mev M φ w).neg
  | .conj φ ψ, w => (mev M φ w).conj (mev M ψ w)
  | .disj φ ψ, w => (mev M φ w).disj (mev M ψ w)
  | .sunya φ, w => if empty M (mev M φ) w then t else f

/-- The emptiness clause, unfolded: rejection of all four corners as necessary. -/
theorem sunya_iff {k : Nat} (M : Model k) (φ : MFm) (w : Fin k) :
    mev M (.sunya φ) w = t ↔ ∀ c : Koti, necIs M (mev M φ) (ofKoti c) w = false := by
  simp only [mev]
  constructor
  · intro h c
    split at h
    · next he =>
      simp only [empty, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at he
      cases c <;> simp_all [ofKoti]
    · cases h
  · intro h
    have : empty M (mev M φ) w = true := by
      have h1 := h .is; have h2 := h .isNot; have h3 := h .both; have h4 := h .neither
      simp only [ofKoti] at h1 h2 h3 h4
      simp [empty, h1, h2, h3, h4]
    simp [this]

/-- Five worlds: 0 sees 1 and 2; 1 sees 3; 2 sees 3 and 4; `p` is `t` at 3, `f` at 4. -/
def M5 : Model 5 where
  R := fun w u => (w.val, u.val) ∈ [(0, 1), (0, 2), (1, 3), (2, 3), (2, 4)]
  val := fun w _ => if w.val = 3 then t else if w.val = 4 then f else n

def pa : MFm := .atom 0

/-- `p` is empty at world 2 but not at world 1. -/
theorem sunya_varies : mev M5 (.sunya pa) 2 = t ∧ mev M5 (.sunya pa) 1 = f := by decide

/-- **The emptiness of emptiness is consistent:** `T(T(p))` holds at world 0. -/
theorem sunya_sunya_consistent : mev M5 (.sunya (.sunya pa)) 0 = t := by decide

/-- Emptiness does not explode: at world 2, `p` is empty while `q` is undesignated. -/
theorem empty_not_explosive :
    (mev M5 (.sunya pa) 2).designated = true ∧ (mev M5 (.atom 1) 2).designated = false := by
  decide

/-- Meta-level modus tollens about emptiness (classical metalanguage). -/
theorem meta_modus_tollens {k : Nat} (M : Model k) (φ : MFm) (w : Fin k) (X : Prop)
    (h : mev M (.sunya φ) w = t → X) (hX : ¬ X) : mev M (.sunya φ) w ≠ t :=
  fun he => hX (h he)

end Scripture.Buddhist.Catuskoti
