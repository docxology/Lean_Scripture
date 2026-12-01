/-!
# Layer 3 — Levitical purity as a state monad with type-level guards

Ritual status is state; the laws are transitions; access to holy space is
guarded by *proof arguments*, so an unauthorized entry is not a runtime error
but an ill-typed program.

Encoded texts:

* Lev 11:24–25 — touching a carcass: unclean until evening;
* Lev 12:2–5 — childbirth: unclean 7 days and barred from the sanctuary 40 days
  for a son; 14 and 80 for a daughter;
* Num 19:11–12 — corpse contact: unclean seven days; purification with water on
  the third and the seventh day, and without the third-day sprinkling no
  cleanness on the seventh;
* Num 12:14–15 — Miriam shut out of the camp seven days;
* Lev 16:2, 29–34 — entry into the holy of holies only by the high priest, on the
  tenth day of the seventh month;
* Lev 10:1–2; 16:12 — Nadab and Abihu's "strange fire": fire for incense must be
  taken from the altar.

Layer: **L3**.
-/

namespace Scripture.Biblical.Levitical

inductive Purity | tahor | tamei
  deriving DecidableEq, Repr

/-- Month (Nisan = 1, per Ex 12:2) and day. -/
structure HebrewDate where
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

def yomKippur : HebrewDate := ⟨7, 10⟩

structure SanctuaryState where
  day : Nat                         -- running day count
  date : HebrewDate
  uncleanUntil : Nat                -- clean from this day's evening on
  barredUntil : Nat                 -- may not enter the sanctuary before this day
  outsideCampUntil : Nat            -- shut out of the camp before this day
  corpseFrom : Option Nat           -- start of a corpse-impurity week
  sprinkled3 : Bool
  sprinkled7 : Bool
  deriving DecidableEq, Repr

def SanctuaryState.purity (s : SanctuaryState) : Purity :=
  if s.day < s.uncleanUntil then .tamei
  else match s.corpseFrom with
    | none => .tahor
    | some _ => if s.sprinkled3 && s.sprinkled7 then .tahor else .tamei

def initial : SanctuaryState := ⟨0, ⟨1, 1⟩, 0, 0, 0, none, false, false⟩

abbrev LeviticalM := StateM SanctuaryState

/-- Lev 11:24 — touching a carcass makes one unclean until the evening of the same day. -/
def touchCarcass : LeviticalM Unit := modify fun s =>
  { s with uncleanUntil := max s.uncleanUntil (s.day + 1) }

/-- Lev 12:2–5 — childbirth. -/
def giveBirth (son : Bool) : LeviticalM Unit := modify fun s =>
  { s with uncleanUntil := max s.uncleanUntil (s.day + if son then 7 else 14),
           barredUntil := max s.barredUntil (s.day + if son then 40 else 80) }

/-- Num 19:11 — corpse contact opens a seven-day impurity requiring two sprinklings. -/
def touchCorpse : LeviticalM Unit := modify fun s =>
  { s with corpseFrom := some s.day, sprinkled3 := false, sprinkled7 := false,
           uncleanUntil := max s.uncleanUntil (s.day + 7) }

/-- Num 19:12, 19 — sprinkling with the water of purification (only days 3 and 7 count). -/
def sprinkle : LeviticalM Unit := modify fun s =>
  match s.corpseFrom with
  | some d =>
    if s.day = d + 3 then { s with sprinkled3 := true }
    else if s.day = d + 7 then { s with sprinkled7 := true }
    else s
  | none => s

/-- Num 12:14 — shut out of the camp for seven days. -/
def shutOut : LeviticalM Unit := modify fun s => { s with outsideCampUntil := s.day + 7 }

def nextDay : LeviticalM Unit := modify fun s => { s with day := s.day + 1 }

def nextDays : Nat → LeviticalM Unit
  | 0 => pure ()
  | k + 1 => do nextDay; nextDays k

def exec (m : LeviticalM Unit) (s : SanctuaryState := initial) : SanctuaryState := (m.run s).2

/-! ## Guarded access -/

inductive Role | highPriest | priest | levite | israelite
  deriving DecidableEq, Repr

/-- Lev 16: entry into the holy of holies.  The arguments *are* the law: without
proofs of purity, high-priesthood and the date, the term cannot be written. -/
def enterHolyOfHolies (s : SanctuaryState) (r : Role)
    (_hp : s.purity = .tahor) (_hr : r = .highPriest) (_hd : s.date = yomKippur) :
    LeviticalM Unit := pure ()

/-- Fire sources for incense. -/
inductive FireSource | altar | strange
  deriving DecidableEq, Repr

/-- Lev 16:12 — an incense offering is well-formed only with fire from the altar. -/
structure IncenseOffering where
  fire : FireSource
  commanded : fire = .altar

/-- Lev 10:1 — Nadab and Abihu's offering is not representable. -/
theorem strange_fire_untypable : ¬ ∃ o : IncenseOffering, o.fire = .strange := by
  rintro ⟨⟨f, hf⟩, hs⟩
  simp at hs
  rw [hs] at hf
  cases hf

/-- An impure state admits no proof of the purity guard. -/
theorem impure_entry_untypable (s : SanctuaryState) (h : s.purity = .tamei) :
    ¬ (s.purity = .tahor) := by rw [h]; decide

/-! ## Regression tests -/

/-- Miriam (Num 12:14–15): outside the camp on day 6, readmissible on day 7. -/
theorem miriam_seven_days :
    (exec (do shutOut; nextDays 6)).day < (exec (do shutOut; nextDays 6)).outsideCampUntil ∧
    ¬ (exec (do shutOut; nextDays 7)).day < (exec (do shutOut; nextDays 7)).outsideCampUntil := by
  decide

/-- Carcass contact: unclean the same day, clean the next. -/
theorem carcass_until_evening :
    (exec touchCarcass).purity = .tamei ∧ (exec (do touchCarcass; nextDay)).purity = .tahor := by
  decide

/-- Corpse contact with both sprinklings: clean on day 7. -/
theorem corpse_purified :
    (exec (do touchCorpse; nextDays 3; sprinkle; nextDays 4; sprinkle)).purity = .tahor := by
  decide

/-- Num 19:12 — without the third-day sprinkling there is no cleanness on the seventh. -/
theorem corpse_missing_third_day :
    (exec (do touchCorpse; nextDays 7; sprinkle)).purity = .tamei := by decide

/-- Lev 12:5 — the sanctuary bar for a daughter is twice that for a son. -/
theorem daughter_period_double :
    (exec (giveBirth false)).barredUntil = 2 * (exec (giveBirth true)).barredUntil := by decide

end Scripture.Biblical.Levitical
