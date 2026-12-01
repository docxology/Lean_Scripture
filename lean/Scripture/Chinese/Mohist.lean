/-!
# Layer 4 — Later Mohist *móu* 侔 (parallelism) as monotonicity reasoning

The Lesser Selection (*Xiǎoqǔ* 小取, *Mozi* ch. 45) observes that the parallel
inference "X is Y, so V-ing X is V-ing Y" sometimes holds and sometimes fails:

* 白馬，馬也；乘白馬，乘馬也 — "a white horse is a horse; riding a white horse
  is riding a horse" (*shì ér rán* 是而然, valid);
* 盜人，人也 … 殺盜人非殺人也 — "a robber is a person … killing a robber is not
  killing a person" (*shì ér bù rán* 是而不然, invalid).

Following Liu, Seligman & van Benthem (2011) and Sun & Liu (2020), validity
tracks the **monotonicity** of the verb context in its object term, not the
syntax of the sentence.  Terms are sets of individuals; a context maps terms to
truth values.

* *riding* is existential, hence upward monotone: `mou_valid_upward`;
* *killing-people* read as the lexicalized, norm-laden category 殺人 (homicide)
  is not monotone: executing robbers is lawful, so it is not homicide —
  `robber_case`;
* *zhōu* 周 (comprehensiveness): loving people requires loving **all** people,
  whereas riding horses requires riding **some** horse; the two contexts have
  opposite polarities (`love_antitone`, `ride_monotone`), as the *Xiǎoqǔ* says
  (愛人待周愛人…乘馬不待周乘馬).

Layer: **L4**.
-/

namespace Scripture.Chinese.Mohist

inductive Ind | whiteHorse | blackHorse | robber | farmer
  deriving DecidableEq, Repr

def inds : List Ind := [.whiteHorse, .blackHorse, .robber, .farmer]

abbrev Term := Ind → Bool

def Sub (A B : Term) : Prop := ∀ x, A x = true → B x = true

def whiteHorseT : Term := (· == .whiteHorse)
def horseT : Term := fun x => x == .whiteHorse || x == .blackHorse
def robberT : Term := (· == .robber)
def personT : Term := fun x => x == .robber || x == .farmer

theorem white_horse_is_horse : Sub whiteHorseT horseT := by
  intro x h; cases x <;> simp_all [whiteHorseT, horseT]

theorem robber_is_person : Sub robberT personT := by
  intro x h; cases x <;> simp_all [robberT, personT]

/-- A verb context evaluates a term. -/
abbrev Context := Term → Bool

def Monotone (C : Context) : Prop := ∀ A B, Sub A B → C A = true → C B = true
def Antitone (C : Context) : Prop := ∀ A B, Sub A B → C B = true → C A = true

/-- **Parallel inference is valid in monotone contexts.** -/
theorem mou_valid_upward (C : Context) (hC : Monotone C) (A B : Term) (h : Sub A B)
    (hA : C A = true) : C B = true := hC A B h hA

/-- Who is ridden in the scenario. -/
def ridden : Ind → Bool := (· == .whiteHorse)

/-- Riding X: riding *some* X (existential reading). -/
def ride : Context := fun A => inds.any fun x => A x && ridden x

theorem inds_complete (x : Ind) : x ∈ inds := by cases x <;> decide

theorem ride_monotone : Monotone ride := by
  intro A B hAB h
  simp only [ride, List.any_eq_true, Bool.and_eq_true] at h ⊢
  obtain ⟨x, hx, hA, hr⟩ := h
  exact ⟨x, hx, hAB x hA, hr⟩

/-- 乘白馬，乘馬也 — riding a white horse is riding a horse. -/
theorem riding_white_horse : ride whiteHorseT = true ∧ ride horseT = true := by decide

/-- Killings in the scenario: the robber is executed; nobody else is killed. -/
def killed : Ind → Bool := (· == .robber)
/-- Whether a killing would be justified (lawful execution of a robber). -/
def justified : Ind → Bool := (· == .robber)

/-- 殺 + term, read as the lexicalized category: an *unjustified* killing of a member. -/
def killLex : Context := fun A => inds.any fun x => A x && killed x && !justified x

/-- 殺盜人非殺人也: killing robbers (as a plain act) occurred, but it is not
"killing people" in the lexicalized sense; the parallel inference fails. -/
theorem robber_case :
    Sub robberT personT ∧
    (inds.any fun x => robberT x && killed x) = true ∧
    killLex personT = false := by
  refine ⟨robber_is_person, by decide, by decide⟩

/-- Hence the lexicalized context is not given by "some member is killed"; the
parallel *Xiǎoqǔ* contrast is a contrast of semantic type, not of syntax. -/
theorem killLex_not_plain : killLex personT ≠ (inds.any fun x => personT x && killed x) := by
  decide

/-- Loving people requires loving *all* of them (周). -/
def lovedBy : Ind → Bool := fun x => x != .robber
def love : Context := fun A => inds.all fun x => !A x || lovedBy x

theorem love_antitone : Antitone love := by
  intro A B hAB h
  simp only [love, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h ⊢
  intro x hx
  rcases h x hx with hB | hl
  · cases hA : A x
    · exact Or.inl rfl
    · rw [hAB x hA] at hB; cases hB
  · exact Or.inr hl

/-- Not loving the robber means not loving people (universal reading), even though
the farmer is loved. -/
theorem not_love_people : love personT = false ∧ love (· == .farmer) = true := by decide

end Scripture.Chinese.Mohist
