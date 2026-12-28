import Scripture.Core.Logic.Comparison

/-!
# Johns (1903), §§196–199 — what information does the remedy retain?

These labels follow this English edition. The table reconstructs a historical
distinction without endorsing it. In particular §199 does not specify a mina.
No outcome for a tooth or another unlisted injury can be read off the table.
-/
namespace Scripture.Mesopotamian.Remedies
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
open Scripture.Core.Logic.Consequence Scripture.Core.Logic.Support Scripture.Core.Logic.Comparison

inductive Injury where
  | eye | limb
  deriving DecidableEq
inductive Status where
  | gentleman | poor | servant
  deriving DecidableEq
inductive Remedy where
  | matching (x : Injury) | mina | halfPrice
  deriving DecidableEq

def remedy (x : Injury) : Status → Remedy
  | .gentleman => .matching x
  | .poor => .mina
  | .servant => .halfPrice

theorem mina_iff (x : Injury) (s : Status) : remedy x s = .mina ↔ s = .poor := by
  cases s <;> simp [remedy]

theorem recovers_status {x y : Injury} {s t : Status}
    (h : remedy x s = remedy y t) : s = t := by
  cases s <;> cases t <;> simp_all [remedy]

theorem recovers_injury_iff (s : Status) :
    (∀ x y, remedy x s = remedy y s → x = y) ↔ s = .gentleman := by
  constructor
  · intro h
    cases s with
    | gentleman => rfl
    | poor => exact absurd (h .eye .limb rfl) (by decide)
    | servant => exact absurd (h .eye .limb rfl) (by decide)
  · rintro rfl x y
    simp [remedy]

theorem no_injury_only : ¬ ∃ f : Injury → Remedy, ∀ x s, f x = remedy x s := by
  rintro ⟨f,h⟩
  exact absurd ((h .eye .poor).symm.trans (h .eye .servant)) (by decide)

theorem no_status_only : ¬ ∃ f : Status → Remedy, ∀ x s, f s = remedy x s := by
  rintro ⟨f,h⟩
  exact absurd ((h .eye .gentleman).symm.trans (h .limb .gentleman)) (by decide)

def indexedRemedy : Reading 4 where
  labels := #v["Eye lost", "Limb shattered", "Poor man in Johns", "One mina of silver"]
  seeds := [0,1,2]
  rules := [⟨[0,2],3⟩, ⟨[1,2],3⟩]
  goal := 3

def unguarded : Reading 4 := {indexedRemedy with rules := [⟨[0],3⟩, ⟨[1],3⟩]}

theorem guarded_only : Preserves indexedRemedy unguarded :=
  validates_preserves rfl (by decide)

theorem status_missing :
    wins unguarded [0] = true ∧ wins indexedRemedy [0] = false := by decide

theorem exact_excess : separators unguarded indexedRemedy = [[1],[0]] := by decide

theorem table_agrees (x : Injury) (s : Status) :
    wins indexedRemedy ((if x = .eye then [0] else [1]) ++
      (if s = .poor then [2] else [])) = true ↔ remedy x s = .mina := by
  cases x <;> cases s <;> decide

end Scripture.Mesopotamian.Remedies
