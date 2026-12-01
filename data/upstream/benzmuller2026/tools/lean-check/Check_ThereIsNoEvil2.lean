import Notes.ThereIsNoEvil2
set_option linter.unusedVariables false

example : (⌊□(¬ᵐ(∃ᴱ x, Evil x))⌋) = (⌊(□(¬ᵐ(∃ᴱ b1, (Evil b1))))⌋) := by with_reducible rfl  -- NecNoEvil
