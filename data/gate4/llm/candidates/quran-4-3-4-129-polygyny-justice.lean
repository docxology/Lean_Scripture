/- gate4
id: quran-4-3-4-129-polygyny-justice
tradition: islamic
debate: Q 4:3 permits up to four wives on condition of justice ("if you fear you will not be just, then one"); Q 4:129 says you will never be able to be just between women — are the two consistent, or does 4:129 void the permission?
claimed_layer: 3
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- shard: quran
  ref: Q 4:129
  quote: وَلَن تَسْتَطِيعُوا أَن تَعْدِلُوا بَيْنَ النِّسَاءِ وَلَوْ حَرَصْتُمْ
-/

/-!
# Q 4:3 and Q 4:129 — the justice condition on polygyny

* Q 4:3: "marry such women as seem good to you, two, three or four; but if you
  fear that you will not be just, then one" (*fa-in khiftum allā taʿdilū fa-wāḥidatan*).
* Q 4:129: "you will never be able to be just between women, even if you strive
  to; so do not incline wholly [to one], leaving her as one suspended"
  (*ka-l-muʿallaqa*).

**The modernist argument** (associated with Muḥammad ʿAbduh and later reformers):
4:3 makes justice a condition of polygyny and 4:129 says that condition cannot be
met, so polygyny is in effect forbidden.  **The classical answer:** the two verses
speak of different justice — 4:3 of equal material treatment (maintenance,
lodging, the division of nights, *qasm*), which can be achieved, and 4:129 of
equality of the heart's inclination, which cannot; the second half of 4:129
("do not incline wholly") itself presupposes a man with several wives.

**Model.** A household records the number of wives and whether material and
affective equity obtain.  4:129's first clause is a feasibility constraint
(`Attainable`), 4:3 a permission parameterized by the sense of justice
(`Permitted`), and 4:129's second clause an instruction (`Complies`).  The kernel
checks:

* on the univocal (affective) reading, no attainable household with two or more
  wives is permitted (`affective_reading_voids_permission`), so 4:129's own
  instruction would never apply to a permitted household
  (`affective_reading_vacuous`): not a contradiction, but an empty permission and
  a failed presupposition;
* on the material reading all three clauses are jointly satisfiable by a household
  with two wives (`material_reading_consistent`), and the fallback "then one" binds
  exactly when material equity fails (`material_fallback_one`);
* non-vacuous polygyny is consistent with both verses iff the senses are
  distinguished (`nonvacuous_iff`).
-/

namespace Gate4.LLM.Quran434129PolygynyJustice

/-- Two senses of *ʿadl* among wives. -/
inductive Sense
  /-- equal material treatment: maintenance, lodging, division of nights -/
  | material
  /-- equality of the heart's inclination -/
  | affective
  deriving DecidableEq, Repr

structure Household where
  wives : Nat
  materialEquity : Bool
  affectiveEquity : Bool
  /-- some wife is left "as one suspended" -/
  suspended : Bool

/-- Justice in a given sense. -/
def justIn : Sense → Household → Bool
  | .material, x => x.materialEquity
  | .affective, x => x.affectiveEquity

/-- Q 4:129a: with several wives, affective equity is not attainable. -/
def Attainable (x : Household) : Prop := 2 ≤ x.wives → x.affectiveEquity = false

/-- Q 4:3 with its justice condition read in sense `s`: at most four, and more than one
only if just. -/
def Permitted (s : Sense) (x : Household) : Prop :=
  x.wives ≤ 4 ∧ (2 ≤ x.wives → justIn s x = true)

/-- Q 4:129b: with several wives, none is left suspended. -/
def Complies (x : Household) : Prop := 2 ≤ x.wives → x.suspended = false

/-- On both readings the ceiling is four (*mathnā wa-thulātha wa-rubāʿ*). -/
theorem at_most_four (s : Sense) (x : Household) (hp : Permitted s x) : x.wives ≤ 4 := hp.1

/-- On both readings a single wife is always permitted. -/
theorem one_wife_always_permitted (s : Sense) (x : Household) (h1 : x.wives = 1) :
    Permitted s x :=
  ⟨by omega, fun hw => absurd hw (by omega)⟩

/-! ## The univocal reading -/

/-- **Equivocation voids the permission.** If 4:3's justice is the justice 4:129 calls
unattainable, every attainable permitted household has at most one wife. -/
theorem affective_reading_voids_permission (x : Household) (ha : Attainable x)
    (hp : Permitted .affective x) : x.wives ≤ 1 := by
  by_cases hw : 2 ≤ x.wives
  · have he : x.affectiveEquity = true := hp.2 hw
    have hn : x.affectiveEquity = false := ha hw
    rw [he] at hn
    cases hn
  · omega

/-- …so the instruction of 4:129b would never apply to a permitted household. -/
theorem affective_reading_vacuous :
    ¬ ∃ x : Household, Attainable x ∧ Permitted .affective x ∧ 2 ≤ x.wives := by
  rintro ⟨x, ha, hp, hw⟩
  have := affective_reading_voids_permission x ha hp
  omega

/-! ## The distinguished reading -/

/-- **Consistency.** A household with two wives, materially equitable, affectively
unequal (as 4:129a says it must be), with no wife left suspended, satisfies 4:3 and
both halves of 4:129. -/
theorem material_reading_consistent :
    ∃ x : Household, Attainable x ∧ Permitted .material x ∧ Complies x ∧ 2 ≤ x.wives := by
  refine ⟨⟨2, true, false, false⟩, ?_, ?_, ?_, ?_⟩
  · intro _; rfl
  · exact ⟨by decide, fun _ => rfl⟩
  · intro _; rfl
  · exact Nat.le_refl 2

/-- On the material reading, "then one" binds exactly where material equity fails. -/
theorem material_fallback_one (x : Household) (hp : Permitted .material x)
    (hm : x.materialEquity = false) : x.wives ≤ 1 := by
  by_cases hw : 2 ≤ x.wives
  · have he : x.materialEquity = true := hp.2 hw
    rw [he] at hm
    cases hm
  · omega

/-- **Non-vacuous polygyny is consistent with both verses iff the two senses of justice
are distinguished.** -/
theorem nonvacuous_iff (s : Sense) :
    (∃ x : Household, Attainable x ∧ Permitted s x ∧ 2 ≤ x.wives) ↔ s = .material := by
  cases s with
  | material =>
    constructor
    · intro _; rfl
    · intro _
      obtain ⟨x, ha, hp, _, hw⟩ := material_reading_consistent
      exact ⟨x, ha, hp, hw⟩
  | affective =>
    constructor
    · intro hex
      exact absurd hex affective_reading_vacuous
    · intro h; cases h

end Gate4.LLM.Quran434129PolygynyJustice
