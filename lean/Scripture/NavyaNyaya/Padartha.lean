import Scripture.Core.Logic.Intensional

/-!
# Layer 4 — Navya-Nyāya: categories, intensional properties, delimited absence

* **The seven *padārtha*s** of the Nyāya–Vaiśeṣika ontology.
* **Coextension without identity.** Cowness (*gotva*) and possessing a dewlap
  and the rest (*sāsnādimattva*, the textbook defining mark of the cow) apply to
  exactly the same things, yet are different properties: properties are
  intensional objects, not extensions.
* **Delimited absence (*abhāva*).** An absence is individuated by its
  counterpositive (*pratiyogin*), the property delimiting the counterpositive
  (*pratiyogitāvacchedaka*), and the relation.  "No pot here *qua* pot" and "no
  pot here *qua* blue pot" are different absences with different truth values.
* **Double absence.** For constant absence (*atyantābhāva*), the absence of an
  absence holds exactly where its counterpositive holds (`double_absence`), the
  formal content of the doctrine that the absence of an absence is the
  counterpositive itself.

Layer: **L4**.
-/

namespace Scripture.NavyaNyaya.Padartha

/-- The seven categories. -/
inductive Padartha
  | dravya | guna | karma | samanya | visesa | samavaya | abhava
  deriving DecidableEq, Repr

def padarthas : List Padartha := [.dravya, .guna, .karma, .samanya, .visesa, .samavaya, .abhava]
theorem seven_padarthas : padarthas.length = 7 := rfl

/-- A small domain of things. -/
inductive Thing | cow1 | cow2 | horse | bluePot | redPot | ground
  deriving DecidableEq, Repr

def things : List Thing := [.cow1, .cow2, .horse, .bluePot, .redPot, .ground]

/-- A property is an intensional object: a name together with an extension. -/
structure Property where
  name : String
  ext : Thing → Bool

def gotva : Property := ⟨"gotva (cowness)", fun x => x == .cow1 || x == .cow2⟩
def sasnadimattva : Property :=
  ⟨"sāsnādimattva (having a dewlap etc.)", fun x => x == .cow1 || x == .cow2⟩
def ghatatva : Property := ⟨"ghaṭatva (pot-ness)", fun x => x == .bluePot || x == .redPot⟩
def nilaGhatatva : Property := ⟨"nīla-ghaṭatva (blue-pot-ness)", fun x => x == .bluePot⟩

/-- **Coextension without identity.** -/
theorem coextension_without_identity :
    (things.all fun x => gotva.ext x == sasnadimattva.ext x) = true ∧
    gotva.name ≠ sasnadimattva.name := by decide

/-- Relations of occurrence. -/
inductive Relation | samyoga | samavaya
  deriving DecidableEq, Repr

/-- What occurs where, by which relation. -/
def occurs : Relation → Thing → Thing → Bool
  | .samyoga, .redPot, .ground => true      -- a red pot stands on the ground
  | _, _, _ => false

/-- Kinds of absence. -/
inductive AbhavaKind | pragabhava | dhvamsa | atyantabhava | anyonyabhava
  deriving DecidableEq, Repr

/-- A delimited absence. -/
structure Absence where
  kind : AbhavaKind
  delimitor : Property        -- *pratiyogitāvacchedaka*
  relation : Relation         -- *pratiyogitāvacchedaka-sambandha*

/-- A constant absence holds at a locus when nothing delimited by its delimitor
occurs there by its relation. -/
def Absence.holdsAt (a : Absence) (locus : Thing) : Bool :=
  !(things.any fun x => a.delimitor.ext x && occurs a.relation x locus)

/-- **The delimitor matters.** On the ground (with a red pot): "no pot *qua* pot"
is false, "no pot *qua* blue pot" is true. -/
theorem delimitor_matters :
    (Absence.holdsAt ⟨.atyantabhava, ghatatva, .samyoga⟩ .ground) = false ∧
    (Absence.holdsAt ⟨.atyantabhava, nilaGhatatva, .samyoga⟩ .ground) = true := by decide

/-- **The relation matters.** The red pot is on the ground by contact, not by inherence. -/
theorem relation_matters :
    (Absence.holdsAt ⟨.atyantabhava, ghatatva, .samavaya⟩ .ground) = true := by decide

/-- Positive and absential terms. -/
inductive Term
  | pos (p : Property) (r : Relation)
  | abs (t : Term)

def Term.holdsAt : Term → Thing → Bool
  | .pos p r, l => things.any fun x => p.ext x && occurs r x l
  | .abs t, l => !(t.holdsAt l)

/-- **Double absence.** The absence of the absence of `t` holds exactly where `t` does. -/
theorem double_absence (t : Term) (l : Thing) : (Term.abs (.abs t)).holdsAt l = t.holdsAt l := by
  simp [Term.holdsAt]

/-- Normal form: cancel paired absences. -/
def Term.norm : Term → Term
  | .pos p r => .pos p r
  | .abs t =>
    match t.norm with
    | .abs u => u
    | u => .abs u

/-- Normalization preserves truth at every locus. -/
theorem norm_sound : ∀ (t : Term) (l : Thing), t.norm.holdsAt l = t.holdsAt l
  | .pos _ _, _ => rfl
  | .abs t, l => by
    have ih := norm_sound t l
    simp only [Term.norm]
    split
    · next u hu =>
      rw [hu] at ih
      simp only [Term.holdsAt] at ih ⊢
      rw [← ih]; simp
    · simp only [Term.holdsAt, ih]

end Scripture.NavyaNyaya.Padartha
