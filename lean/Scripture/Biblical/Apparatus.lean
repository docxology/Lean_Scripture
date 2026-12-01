import Scripture.Core.Provenance.Graph

/-!
# Layer 2 — Critical-apparatus schema and two contested passages

The NA28/UBS5 apparatus text is copyrighted and is **not** reproduced here.
What is encoded is a typed *schema* (witness classes, dates, reading statuses)
and a small set of publicly documented, uncontested attestation facts for two
famous variation units, enough to state and check claims about them:

* **Pericope Adulterae** (John 7:53–8:11);
* **Comma Johanneum** (1 John 5:7b–8a).

Each passage is a *total* function `Witness → ReadingStatus` over the listed
witnesses, so "what does witness X read here?" always has a typed answer,
including *lacuna* (the manuscript is physically defective at this place) and
*relocated* (the passage stands elsewhere).  Dates are conventional
approximations (year CE) of the kind printed in handbooks; uncertainty is not
modelled beyond the `circa` field.

Layer: **L2**.
-/

namespace Scripture.Biblical.Apparatus

/-- Witness classes of New Testament textual criticism. -/
inductive WitnessClass
  | papyrus | majuscule | minuscule | family | majority | version | father | printed
  deriving DecidableEq, Repr

/-- A dated witness. -/
structure Witness where
  siglum : String
  cls : WitnessClass
  circa : Nat
  greek : Bool
  deriving DecidableEq, Repr

/-- What a witness reads at a variation unit. -/
inductive ReadingStatus
  | includes
  | includesMarked          -- with asterisks/obeli or other doubt signs
  | omits
  | omitsWithSpace          -- omits but leaves a blank space
  | relocated (place : String)
  | margin                  -- added in the margin by a later hand
  | lacuna                  -- the manuscript is defective here
  deriving DecidableEq, Repr

def ReadingStatus.attests : ReadingStatus → Bool
  | .includes | .includesMarked | .relocated _ => true
  | _ => false

def ReadingStatus.lacks : ReadingStatus → Bool
  | .omits | .omitsWithSpace => true
  | _ => false

/-! ## Witnesses -/

def p66 : Witness := ⟨"𝔓66", .papyrus, 200, true⟩
def p75 : Witness := ⟨"𝔓75", .papyrus, 225, true⟩
def sinaiticus : Witness := ⟨"ℵ 01", .majuscule, 350, true⟩
def vaticanus : Witness := ⟨"B 03", .majuscule, 325, true⟩
def alexandrinus : Witness := ⟨"A 02", .majuscule, 425, true⟩
def ephraemi : Witness := ⟨"C 04", .majuscule, 450, true⟩
def bezae : Witness := ⟨"D 05", .majuscule, 400, true⟩
def regius : Witness := ⟨"L 019", .majuscule, 750, true⟩
def washingtonianus : Witness := ⟨"W 032", .majuscule, 425, true⟩
def family1 : Witness := ⟨"f¹", .family, 1200, true⟩
def family13 : Witness := ⟨"f¹³", .family, 1100, true⟩
def majority : Witness := ⟨"𝔐", .majority, 900, true⟩
def vulgate : Witness := ⟨"vg (Jerome)", .version, 400, false⟩
def peshitta : Witness := ⟨"syᵖ", .version, 425, false⟩
def sahidic : Witness := ⟨"saᵐˢˢ", .version, 350, false⟩
def min629 : Witness := ⟨"629", .minuscule, 1350, true⟩
def min61 : Witness := ⟨"61", .minuscule, 1520, true⟩
def min88 : Witness := ⟨"88", .minuscule, 1150, true⟩
def priscillian : Witness := ⟨"Priscillian", .father, 380, false⟩
def fuldensis : Witness := ⟨"vgᶠ (Fuldensis)", .version, 546, false⟩
def erasmus3 : Witness := ⟨"Erasmus³", .printed, 1522, true⟩

/-! ## Pericope Adulterae (John 7:53–8:11) -/

def paWitnesses : List Witness :=
  [p66, p75, sinaiticus, vaticanus, alexandrinus, ephraemi, bezae, regius, washingtonianus,
   family1, family13, majority, vulgate, peshitta, sahidic]

/-- Total reading function for the pericope over the listed witnesses. -/
def pericopeAdulterae (w : Witness) : ReadingStatus :=
  if w = bezae ∨ w = vulgate then .includes
  else if w = majority then .includesMarked
  else if w = family1 then .relocated "after John 21:25"
  else if w = family13 then .relocated "after Luke 21:38"
  else if w = alexandrinus ∨ w = ephraemi then .lacuna
  else if w = regius then .omitsWithSpace
  else .omits

/-- Earliest date among Greek witnesses satisfying `p` (0 if none). -/
def earliest (ws : List Witness) (p : Witness → Bool) : Nat :=
  ((ws.filter fun w => w.greek && p w).map (·.circa)).foldl
    (fun acc d => if acc = 0 then d else min acc d) 0

/-- The earliest Greek witness that *lacks* the pericope dates to c. 200 (𝔓66)… -/
theorem pa_earliest_lacking : earliest paWitnesses (fun w => (pericopeAdulterae w).lacks) = 200 := by
  decide

/-- …while the earliest Greek witness that *contains* it dates to c. 400 (Codex Bezae). -/
theorem pa_earliest_attesting :
    earliest paWitnesses (fun w => (pericopeAdulterae w).attests) = 400 := by decide

/-- Every pre-400 Greek witness in the list lacks the pericope. -/
theorem pa_pre400_greek_lack :
    (paWitnesses.filter fun w => w.greek && w.circa < 400).all
      (fun w => (pericopeAdulterae w).lacks) = true := by decide

/-! ## Comma Johanneum (1 John 5:7b–8a) -/

def commaWitnesses : List Witness :=
  [sinaiticus, vaticanus, alexandrinus, majority, min88, min629, min61, priscillian, fuldensis,
   erasmus3]

def commaJohanneum (w : Witness) : ReadingStatus :=
  if w = min629 ∨ w = min61 ∨ w = priscillian ∨ w = erasmus3 then .includes
  else if w = min88 then .margin
  else .omits

/-- No Greek manuscript in the list dated before 1300 carries the Comma in its text. -/
theorem comma_absent_from_early_greek :
    (commaWitnesses.filter fun w => w.greek && w.circa < 1300 && w.cls != .printed).all
      (fun w => !(commaJohanneum w).attests) = true := by decide

/-- The earliest witness of any kind carrying the Comma is Latin (Priscillian, c. 380). -/
theorem comma_earliest_is_latin :
    ((commaWitnesses.filter fun w => (commaJohanneum w).attests).map (·.circa)).foldl min 9999
      = 380 ∧ priscillian.greek = false := by decide

end Scripture.Biblical.Apparatus
