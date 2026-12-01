/-!
# Layer 1 — The combinatorics of *Sefer Yetzirah*

*Sefer Yetzirah* divides the twenty-two Hebrew letters into three "mothers"
(א מ ש), seven "doubles" (ב ג ד כ פ ר ת) and twelve "simple" letters, and
speaks of the letters' combinations two at a time as "231 gates".  This module
checks the structure, not the cosmology:

* `partition_counts`: the three classes partition the alphabet as 3 + 7 + 12 = 22
  (each letter in exactly one class, `class_unique`);
* `pairs_length_mul`: for **any** list without repetitions, the unordered pairs
  number `n (n - 1) / 2` (stated without division: twice the count is
  `n (n - 1)`), so the gates of the alphabet number 231 (`gates_231`), and
  every pair is a pair of distinct letters (`gates_distinct`);
* the doubles are "double" because each has a hard and a soft articulation
  (with and without *dagesh*); `articulation` toggling them is an involution with
  no fixed point (`toggle_involutive`, `toggle_ne`);
* the seven pairs of contraries the book assigns to the doubles (wisdom and folly,
  wealth and poverty, seed and desolation, life and death, dominion and
  subjugation, peace and war, grace and ugliness) form a fixed-point-free
  involution on fourteen qualities (`contrary_involutive`, `contrary_ne`);
* the mothers correspond one-to-one to air, water and fire (`mother_element_bijective`).

Not modelled: which double carries which contrary pair (the recensions differ),
the twelve simples' correspondences (months, signs, organs), the ten *sefirot*,
and the gates' ordering in the book's own permutation tables.

Layer: **L1**.
-/

namespace Scripture.Judaic.SeferYetzirah

/-- The twenty-two letters, in alphabetical order. -/
inductive Letter
  | alef | bet | gimel | dalet | he | vav | zayin | chet | tet | yod | kaf
  | lamed | mem | nun | samekh | ayin | pe | tsadi | qof | resh | shin | tav
  deriving DecidableEq, Repr

open Letter

def alphabet : List Letter :=
  [alef, bet, gimel, dalet, he, vav, zayin, chet, tet, yod, kaf,
   lamed, mem, nun, samekh, ayin, pe, tsadi, qof, resh, shin, tav]

theorem alphabet_complete (l : Letter) : l ∈ alphabet := by cases l <;> decide

theorem alphabet_nodup : alphabet.Nodup := by decide

theorem alphabet_length : alphabet.length = 22 := rfl

/-- The three classes. -/
inductive Kind | mother | double | simple
  deriving DecidableEq, Repr

def kind : Letter → Kind
  | alef | mem | shin => .mother
  | bet | gimel | dalet | kaf | pe | resh | tav => .double
  | _ => .simple

def ofKind (k : Kind) : List Letter := alphabet.filter (fun l => kind l == k)

theorem mothers : ofKind .mother = [alef, mem, shin] := rfl
theorem doubles : ofKind .double = [bet, gimel, dalet, kaf, pe, resh, tav] := rfl

/-- 3 + 7 + 12 = 22. -/
theorem partition_counts :
    (ofKind .mother).length = 3 ∧ (ofKind .double).length = 7 ∧ (ofKind .simple).length = 12 ∧
      (ofKind .mother).length + (ofKind .double).length + (ofKind .simple).length = alphabet.length := by
  decide

/-- Each letter lies in exactly one class. -/
theorem class_unique (l : Letter) (k : Kind) : l ∈ ofKind k ↔ kind l = k := by
  unfold ofKind
  rw [List.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact beq_iff_eq.mp h
  · intro h; exact ⟨alphabet_complete l, beq_iff_eq.mpr h⟩

/-! ## The 231 gates -/

/-- Unordered pairs of a list, each pair in list order. -/
def pairs {α : Type} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (fun b => (a, b)) ++ pairs l

/-- **General count**, without subtraction: `2·|pairs l| + n = n²`. -/
theorem pairs_length_sq {α : Type} (l : List α) : 2 * (pairs l).length + l.length = l.length * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [pairs, List.length_append, List.length_map, List.length_cons]
    have hsq : (l.length + 1) * (l.length + 1) = l.length * l.length + 2 * l.length + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [hsq]
    omega

/-- **General count**: twice the number of unordered pairs is `n (n - 1)`. -/
theorem pairs_length_mul {α : Type} (l : List α) : 2 * (pairs l).length = l.length * (l.length - 1) := by
  have h := pairs_length_sq l
  rw [Nat.mul_sub_one]
  omega

/-- The pairs of a list without repetitions are pairs of distinct elements. -/
theorem pairs_distinct {α : Type} : ∀ {l : List α}, l.Nodup → ∀ p ∈ pairs l, p.1 ≠ p.2
  | [], _, _, h => by simp [pairs] at h
  | a :: l, hnd, p, hp => by
    rw [List.nodup_cons] at hnd
    simp only [pairs, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩ | hp
    · intro hab
      simp only at hab
      exact hnd.1 (by rw [hab]; exact hb)
    · exact pairs_distinct hnd.2 p hp

/-- The gates: unordered pairs of distinct letters. -/
def gates : List (Letter × Letter) := pairs alphabet

/-- **231 gates.** -/
theorem gates_231 : gates.length = 231 := by
  have h := pairs_length_sq alphabet
  rw [alphabet_length] at h
  unfold gates
  omega

theorem gates_distinct : ∀ p ∈ gates, p.1 ≠ p.2 := pairs_distinct alphabet_nodup

/-! ## The doubles: two articulations each -/

/-- A double letter with its articulation (hard, with *dagesh*; soft, without). -/
structure Articulated where
  letter : Letter
  hard : Bool
  deriving DecidableEq, Repr

def toggle (a : Articulated) : Articulated := { a with hard := !a.hard }

theorem toggle_involutive (a : Articulated) : toggle (toggle a) = a := by
  cases a; simp [toggle]

theorem toggle_ne (a : Articulated) : toggle a ≠ a := by
  cases a with
  | mk l h => intro e; cases h <;> simp [toggle] at e

/-- The fourteen articulations of the seven doubles. -/
def articulations : List Articulated :=
  (ofKind .double).flatMap fun l => [⟨l, true⟩, ⟨l, false⟩]

theorem articulations_14 : articulations.length = 14 := rfl

/-! ## The seven contraries -/

inductive Quality
  | wisdom | folly | wealth | poverty | seed | desolation | life | death
  | dominion | subjugation | peace | war | grace | ugliness
  deriving DecidableEq, Repr

def contrary : Quality → Quality
  | .wisdom => .folly | .folly => .wisdom
  | .wealth => .poverty | .poverty => .wealth
  | .seed => .desolation | .desolation => .seed
  | .life => .death | .death => .life
  | .dominion => .subjugation | .subjugation => .dominion
  | .peace => .war | .war => .peace
  | .grace => .ugliness | .ugliness => .grace

theorem contrary_involutive (q : Quality) : contrary (contrary q) = q := by cases q <;> rfl

theorem contrary_ne (q : Quality) : contrary q ≠ q := by cases q <;> decide

def qualities : List Quality :=
  [.wisdom, .folly, .wealth, .poverty, .seed, .desolation, .life, .death,
   .dominion, .subjugation, .peace, .war, .grace, .ugliness]

/-- Fourteen qualities, closed under `contrary`, hence seven contrary pairs. -/
theorem qualities_closed : qualities.length = 14 ∧ ∀ q ∈ qualities, contrary q ∈ qualities := by
  refine ⟨rfl, ?_⟩
  intro q _
  cases q <;> decide

/-- The number of contrary pairs equals the number of doubles. -/
theorem pairs_match_doubles : qualities.length / 2 = (ofKind .double).length := by decide

/-! ## The mothers and the elements -/

inductive Element | air | water | fire
  deriving DecidableEq, Repr

/-- א air, מ water, ש fire. -/
def element : Letter → Option Element
  | alef => some .air
  | mem => some .water
  | shin => some .fire
  | _ => none

/-- The mothers are exactly the letters with an element, and the assignment is
one-to-one onto the three elements. -/
theorem mother_element_bijective :
    (∀ l, (element l).isSome ↔ kind l = .mother) ∧
    (∀ l₁ l₂, element l₁ = element l₂ → (element l₁).isSome → l₁ = l₂) ∧
    (∀ e : Element, ∃ l, element l = some e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l; cases l <;> decide
  · intro l₁ l₂; cases l₁ <;> cases l₂ <;> decide
  · intro e; cases e
    · exact ⟨alef, rfl⟩
    · exact ⟨mem, rfl⟩
    · exact ⟨shin, rfl⟩

end Scripture.Judaic.SeferYetzirah
