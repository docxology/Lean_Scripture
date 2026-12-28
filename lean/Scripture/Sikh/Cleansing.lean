import Scripture.Core.Logic.Comparison

/-!
# Japjī, pauṛī 20 — three pairs in an analogy

Group the images by their objects. "Any pair" is a diagnostic relaxation,
not a proposed teaching. The target means only that an image is instantiated.
-/
namespace Scripture.Sikh.Cleansing
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support Scripture.Core.Logic.Comparison

def matched : Reading 7 where
  labels := #v["Dust on body", "Water wash", "Soiled cloth", "Soap wash",
               "Stained understanding", "Devotion to the Name", "A cleansing pair"]
  seeds := [0, 1, 2, 3, 4, 5]
  rules := [⟨[0,1],6⟩, ⟨[2,3],6⟩, ⟨[4,5],6⟩]
  goal := 6

def pooled : Reading 7 :=
  {matched with rules := matched.rules ++
    [⟨[0,3],6⟩, ⟨[0,5],6⟩, ⟨[2,1],6⟩, ⟨[2,5],6⟩, ⟨[4,1],6⟩, ⟨[4,3],6⟩]}

theorem matched_preserved : Preserves matched pooled :=
  validates_preserves rfl (by decide)

theorem no_cross_remedy :
    wins pooled [1,4] = true ∧ wins matched [1,4] = false := by decide

theorem exact_pairs (x y : Fin 3) :
    let xs : List (Fin 7) := [⟨2*x.val, by omega⟩, ⟨2*y.val+1, by omega⟩]
    wins pooled xs = true ∧ (wins matched xs = true ↔ x = y) := by
  revert x y
  decide

theorem excess_pairs :
    ((List.finRange 3).flatMap fun i => (List.finRange 3).filter (· != i)).length = 6 := by decide

/-- A dependent family retains the thing being cleansed in the result. -/
inductive Object where
  | body | cloth | understanding
  deriving DecidableEq

def Pair (dirt treatment : Object → Prop) (x : Object) := dirt x ∧ treatment x

theorem invalid_transfer :
    ¬ (∀ d t : Object → Prop, Pair d t .body → Pair d t .cloth → Pair d t .understanding) := by
  intro h
  exact (h (· ≠ .understanding) (fun _ => True) ⟨by decide, trivial⟩
    ⟨by decide, trivial⟩).1 rfl

end Scripture.Sikh.Cleansing
