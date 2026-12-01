/-!
# Layer 4 — The First Way and the kalām argument: what the regress premise does

Aquinas's First Way (*Summa Theologiae* I q.2 a.3) argues from motion: whatever
is moved is moved by another; the series of movers cannot go on to infinity;
therefore there is a first mover, moved by none.  The kalām argument in
al-Ghazālī's form argues the same way about causes of coming-to-be.  Both are
stated here over an arbitrary domain with a relation `moves x y` ("`x` moves
`y`"), with the premises as hypotheses:

* **motion exists**: something is moved;
* **no infinite regress**: `moves` is well founded — every chain of movers,
  followed backwards, ends.

`first_mover`: these two premises yield an *unmoved mover* — something moved by
nothing that moves something — at the head of the chain of every moved thing.
Three further results locate the work each premise does:

* `regress_gives_other`: well-foundedness already implies that nothing moves
  itself, so "whatever is moved is moved by another" is a consequence, not an
  independent premise, once the regress is excluded;
* `regress_indispensable`: without the regress premise the conclusion fails.  On
  the natural numbers with `n + 1` moving `n`, everything is moved by another,
  motion exists, and there is no unmoved mover;
* `not_unique`: the premises do not give *one* first mover.  A finite, well-founded
  model has two.  Uniqueness — "and this everyone understands to be God" — needs
  a further premise.

`kalam_first_cause` is the same theorem read with "causes to begin to exist".

Layer: **L4**.
-/

namespace Scripture.Biblical.Theology.FirstWay

variable {D : Type} (moves : D → D → Prop)

/-- `y` is moved by something. -/
def Moved (y : D) : Prop := ∃ x, moves x y

/-- `m` is an unmoved mover: moved by nothing, and moving something. -/
def UnmovedMover (m : D) : Prop := (¬ Moved moves m) ∧ ∃ y, moves m y

/-- **First Way.**  If motion exists and the movers' relation is well founded,
there is an unmoved mover; indeed one heads the chain of every moved thing. -/
theorem first_mover_of (hwf : WellFounded moves) :
    ∀ y, Moved moves y → ∃ m, UnmovedMover moves m := by
  intro y
  induction y using hwf.induction with
  | _ y ih =>
    rintro ⟨x, hxy⟩
    by_cases hx : Moved moves x
    · exact ih x hxy hx
    · exact ⟨x, hx, y, hxy⟩

theorem first_mover (hwf : WellFounded moves) (hmotion : ∃ y, Moved moves y) :
    ∃ m, UnmovedMover moves m := by
  obtain ⟨y, hy⟩ := hmotion
  exact first_mover_of moves hwf y hy

/-- Well-foundedness implies that nothing moves itself: "moved by another"
follows from the regress premise. -/
theorem regress_gives_other (hwf : WellFounded moves) : ∀ x y, moves x y → x ≠ y := by
  intro x y hxy hxeq
  subst hxeq
  have : ∀ z, ¬ moves z z := by
    intro z
    induction z using hwf.induction with
    | _ z ih => exact fun h => ih z h h
  exact this x hxy

/-- **The regress premise is indispensable.**  On ℕ, let `n + 1` move `n`:
everything is moved by another, motion exists, and nothing is an unmoved mover. -/
theorem regress_indispensable :
    ∃ (D : Type) (moves : D → D → Prop),
      (∀ x y, moves x y → x ≠ y) ∧ (∃ y, Moved moves y) ∧ ¬ ∃ m, UnmovedMover moves m := by
  refine ⟨Nat, fun x y => x = y + 1, ?_, ⟨0, 1, rfl⟩, ?_⟩
  · intro x y h hxy
    subst h
    omega
  · rintro ⟨m, hm, _⟩
    exact hm ⟨m + 1, rfl⟩

/-- In that model the movers' relation is not well founded, as it must not be. -/
theorem regress_model_not_wf : ¬ WellFounded (fun x y : Nat => x = y + 1) := by
  intro hwf
  have : ∀ n : Nat, False := by
    intro n
    induction n using hwf.induction with
    | _ n ih => exact ih (n + 1) rfl
  exact this 0

/-- Two first movers in a finite, well-founded model: `0` moves `2` and `1` moves `3`. -/
def twoChains : Fin 4 → Fin 4 → Prop := fun x y => (x.val = 0 ∧ y.val = 2) ∨ (x.val = 1 ∧ y.val = 3)

theorem twoChains_wf : WellFounded twoChains := by
  apply Subrelation.wf (r := InvImage (· < ·) (fun x : Fin 4 => x.val))
  · intro x y h
    show x.val < y.val
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> omega
  · exact InvImage.wf _ Nat.lt_wfRel.wf

/-- **No uniqueness.**  The premises admit two distinct unmoved movers. -/
theorem not_unique :
    ∃ (D : Type) (moves : D → D → Prop), WellFounded moves ∧ (∃ y, Moved moves y) ∧
      ∃ m₁ m₂, m₁ ≠ m₂ ∧ UnmovedMover moves m₁ ∧ UnmovedMover moves m₂ := by
  refine ⟨Fin 4, twoChains, twoChains_wf, ⟨2, 0, Or.inl ⟨rfl, rfl⟩⟩, 0, 1, by decide, ?_, ?_⟩
  · refine ⟨?_, 2, Or.inl ⟨rfl, rfl⟩⟩
    rintro ⟨x, h | h⟩
    · exact absurd h.2 (by decide)
    · exact absurd h.2 (by decide)
  · refine ⟨?_, 3, Or.inr ⟨rfl, rfl⟩⟩
    rintro ⟨x, h | h⟩
    · exact absurd h.2 (by decide)
    · exact absurd h.2 (by decide)

/-- **Kalām.**  Read `moves x y` as "`x` causes `y` to begin to exist": if
something began to exist and there is no infinite regress of causes, there is an
uncaused cause. -/
theorem kalam_first_cause (causes : D → D → Prop) (hwf : WellFounded causes)
    (hbegan : ∃ y, ∃ x, causes x y) : ∃ c, (¬ ∃ x, causes x c) ∧ ∃ y, causes c y :=
  first_mover causes hwf hbegan

end Scripture.Biblical.Theology.FirstWay
