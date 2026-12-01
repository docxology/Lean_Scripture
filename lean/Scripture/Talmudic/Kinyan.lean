/-!
# Layer 3 — *Kinyan*: modes of acquisition (Mishnah Kiddushin 1:3–1:5)

Source: Mishnah Kiddushin 1:3–1:5, Hebrew text and the William Davidson English
translation as distributed in the Sefaria public export
(`Mishnah/Seder Nashim/Mishnah Kiddushin/{Hebrew,English}/merged.json`).

* **1:3** *ʿeved kenaʿani niqneh be-khesef u-vi-shtar u-va-ḥazaqah*: a Canaanite
  slave is acquired by money, by deed, or by taking possession.  He goes free by
  money given by others and by a deed he receives himself — the words of
  R. Meir; the Sages say by money given by himself and by a deed received by
  others, provided the money belongs to others.
* **1:4** *behemah gassah niqneit bi-mesirah ve-ha-daqqah be-hagbahah*: a large
  animal is acquired by handing over (*mesirah*), a small one by lifting
  (*hagbahah*) — the words of R. Meir and R. Eliezer; the Sages say a small
  animal is acquired by pulling (*meshikhah*).
* **1:5** Property that has a guarantee (*she-yesh lahem aḥarayut*: land) is
  acquired by money, deed or possession; property without a guarantee
  (movables) only by pulling.  Movables are acquired *together with*
  (*ʿim*, later *agav*) guaranteed property by money, deed or possession, and
  in a joined claim the movables bind (*zoqeqin*) the land for an oath.

**Modelling choices** (each visible in a definition, none hidden):

* The model encodes only what the mishnah *lists*.  Where it is silent a mode is
  not effective.  For the Sages in 1:4 the Hebrew names only *meshikhah*; the
  Sefaria English renders "by pulling *also*, and there is no need to lift it".
  Both readings are kept (`Reading.literal`, `Reading.inclusive`) and the exact
  extent of the dispute is proved under each.
* Animals are movables (no guarantee), so 1:5's general "only by pulling" and
  1:4's specific rules overlap.  The specific rule replaces the general one
  (*lex specialis*): without that, R. Meir would also accept pulling for a small
  animal and the dispute in 1:4 would be empty.
* 1:5 does not classify the Canaanite slave; the model gives him 1:3's rule and
  no guarantee class, so he is not eligible for *agav*.

Layer: **L3** (no axioms, no `sorry`; every theorem is decided or proved
directly).
-/

namespace Scripture.Talmudic.Kinyan

/-- The two voices of 1:3–1:4. -/
inductive Opinion
  /-- R. Meir (joined by R. Eliezer in 1:4). -/
  | meir
  /-- The Sages (*ḥakhamim*). -/
  | sages
  deriving DecidableEq, Repr

inductive Asset
  /-- *nekhasim she-yesh lahem aḥarayut*: land. -/
  | land
  /-- *nekhasim she-ein lahem aḥarayut* with no more specific rule. -/
  | movable
  /-- *behemah gassah*. -/
  | largeAnimal
  /-- *behemah daqqah*. -/
  | smallAnimal
  /-- *ʿeved kenaʿani* (1:3). -/
  | canaaniteSlave
  deriving DecidableEq, Repr

inductive Mode
  | kesef | shtar | hazakah | meshikhah | mesirah | hagbahah
  deriving DecidableEq, Repr

/-- How the Sages' clause in 1:4 is read. -/
inductive Reading
  /-- Only what the Hebrew names: *meshikhah*. -/
  | literal
  /-- "by pulling also" (Sefaria English): lifting remains effective. -/
  | inclusive
  deriving DecidableEq, Repr

/-- 1:5's guarantee class (`some true` = has *aḥarayut*); 1:5 does not classify the slave. -/
def guaranteeClass : Asset → Option Bool
  | .land => some true
  | .movable | .largeAnimal | .smallAnimal => some false
  | .canaaniteSlave => none

/-- The general rule of 1:5. -/
def general (hasGuarantee : Bool) (m : Mode) : Bool :=
  if hasGuarantee then m == .kesef || m == .shtar || m == .hazakah else m == .meshikhah

/-- The specific rules of 1:3 and 1:4 (`none`: no specific rule). -/
def specific (r : Reading) (o : Opinion) : Asset → Option (Mode → Bool)
  | .canaaniteSlave => some fun m => m == .kesef || m == .shtar || m == .hazakah
  | .largeAnimal => some (· == .mesirah)
  | .smallAnimal =>
    match o, r with
    | .meir, _ => some (· == .hagbahah)
    | .sages, .literal => some (· == .meshikhah)
    | .sages, .inclusive => some fun m => m == .meshikhah || m == .hagbahah
  | _ => none

/-- Direct acquisition: the specific rule if there is one, else 1:5's general rule. -/
def acquiresR (r : Reading) (o : Opinion) (a : Asset) (m : Mode) : Bool :=
  match specific r o a with
  | some rule => rule m
  | none =>
    match guaranteeClass a with
    | some g => general g m
    | none => false

/-- Direct acquisition under the literal reading. -/
def acquires (o : Opinion) (a : Asset) (m : Mode) : Bool := acquiresR .literal o a m

/-! ## The clauses, one theorem each -/

/-- 1:3a — the Canaanite slave: money, deed, possession (both opinions, both readings). -/
theorem slave_modes (r : Reading) (o : Opinion) (m : Mode) :
    acquiresR r o .canaaniteSlave m = true ↔ m = .kesef ∨ m = .shtar ∨ m = .hazakah := by
  cases r <;> cases o <;> cases m <;> decide

/-- 1:4a — a large animal by handing over, and by nothing else listed. -/
theorem large_animal_mesirah (r : Reading) (o : Opinion) (m : Mode) :
    acquiresR r o .largeAnimal m = true ↔ m = .mesirah := by
  cases r <;> cases o <;> cases m <;> decide

/-- 1:4b — R. Meir and R. Eliezer: a small animal by lifting. -/
theorem meir_small_animal (r : Reading) (m : Mode) :
    acquiresR r .meir .smallAnimal m = true ↔ m = .hagbahah := by
  cases r <;> cases m <;> decide

/-- 1:4c — the Sages: a small animal by pulling. -/
theorem sages_small_animal_pulling (r : Reading) :
    acquiresR r .sages .smallAnimal .meshikhah = true := by
  cases r <;> decide

/-- 1:5a — guaranteed property: money, deed, possession. -/
theorem land_modes (r : Reading) (o : Opinion) (m : Mode) :
    acquiresR r o .land m = true ↔ m = .kesef ∨ m = .shtar ∨ m = .hazakah := by
  cases r <;> cases o <;> cases m <;> decide

/-- 1:5b — unguaranteed property *only* by pulling. -/
theorem movable_only_pulling (r : Reading) (o : Opinion) (m : Mode) :
    acquiresR r o .movable m = true ↔ m = .meshikhah := by
  cases r <;> cases o <;> cases m <;> decide

/-! ## The dispute of 1:4, exactly -/

/-- **Literal reading.** R. Meir and the Sages disagree on exactly two cells:
a small animal by pulling and a small animal by lifting. -/
theorem dispute_literal (a : Asset) (m : Mode) :
    acquires .meir a m ≠ acquires .sages a m ↔
      a = .smallAnimal ∧ (m = .meshikhah ∨ m = .hagbahah) := by
  cases a <;> cases m <;> decide

/-- **Inclusive reading.** The disagreement shrinks to one cell: a small animal by
pulling. -/
theorem dispute_inclusive (a : Asset) (m : Mode) :
    acquiresR .inclusive .meir a m ≠ acquiresR .inclusive .sages a m ↔
      a = .smallAnimal ∧ m = .meshikhah := by
  cases a <;> cases m <;> decide

/-- Either way, the opinions agree on every asset other than the small animal. -/
theorem agree_off_small_animal (r : Reading) (a : Asset) (m : Mode) (h : a ≠ .smallAnimal) :
    acquiresR r .meir a m = acquiresR r .sages a m := by
  cases r <;> cases a <;> cases m <;> first | rfl | exact absurd rfl h

/-! ## Specificity: the general rule is defeasible -/

/-- **Non-monotonicity.** By 1:5 alone an unguaranteed asset is acquired by pulling
and not by handing over.  Learning that the asset is an animal (1:4) retracts
both conclusions: a large animal *is* acquired by handing over, and for R. Meir a
small animal is *not* acquired by pulling. -/
theorem specificity_defeats_general :
    general false .meshikhah = true ∧ general false .mesirah = false ∧
    guaranteeClass .largeAnimal = some false ∧ guaranteeClass .smallAnimal = some false ∧
    acquires .meir .largeAnimal .mesirah = true ∧
    acquires .meir .smallAnimal .meshikhah = false := by decide

/-! ## *Agav*: acquiring movables together with land (1:5c) -/

/-- A transaction: the items transferred and the one act performed. -/
structure Deal where
  items : List Asset
  mode : Mode
  deriving Repr

/-- An item is acquired in a deal directly, or — if it has no guarantee — together
with land in the same deal that the act itself acquires. -/
def acquiredIn (r : Reading) (o : Opinion) (d : Deal) (a : Asset) : Bool :=
  d.items.contains a &&
    (acquiresR r o a d.mode ||
      (guaranteeClass a == some false && d.items.contains .land && acquiresR r o .land d.mode))

/-- **Agav needs land.** Whatever is acquired in a deal other than by its own mode
is acquired only because land in the same deal is acquired by that act. -/
theorem agav_requires_land {r : Reading} {o : Opinion} {d : Deal} {a : Asset}
    (h : acquiredIn r o d a = true) (hdir : acquiresR r o a d.mode = false) :
    acquiredIn r o d .land = true ∧ guaranteeClass a = some false := by
  unfold acquiredIn at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, hdir, Bool.false_eq_true, false_or,
    beq_iff_eq] at h ⊢
  exact ⟨⟨h.2.1.2, Or.inl h.2.2⟩, h.2.1.1⟩

/-- **Monotonicity in the bundle.** Adding items to a deal never undoes an
acquisition: *agav* only ever adds. -/
theorem acquiredIn_mono {r : Reading} {o : Opinion} {d d' : Deal} {a : Asset}
    (hsub : ∀ x, d.items.contains x = true → d'.items.contains x = true)
    (hm : d.mode = d'.mode) (h : acquiredIn r o d a = true) : acquiredIn r o d' a = true := by
  unfold acquiredIn at h ⊢
  rw [← hm]
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨ha, h⟩ := h
  refine ⟨hsub a ha, ?_⟩
  rcases h with h | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨h1, hsub _ h2⟩, h3⟩

/-- Movables sold with a field for money pass with it; sold alone for money they
do not pass. -/
theorem agav_movable :
    acquiredIn .literal .sages ⟨[.land, .movable], .kesef⟩ .movable = true ∧
    acquiredIn .literal .sages ⟨[.movable], .kesef⟩ .movable = false := by decide

/-- A small animal passes with a field by deed — under either opinion, though
neither accepts a deed for the animal alone. -/
theorem agav_small_animal (r : Reading) (o : Opinion) :
    acquiredIn r o ⟨[.land, .smallAnimal], .shtar⟩ .smallAnimal = true ∧
    acquiredIn r o ⟨[.smallAnimal], .shtar⟩ .smallAnimal = false := by
  cases r <;> cases o <;> decide

/-- The act must be one that acquires the land: pulling acquires the movables but
cannot carry the land along. -/
theorem agav_not_converse (r : Reading) (o : Opinion) :
    acquiredIn r o ⟨[.land, .movable], .meshikhah⟩ .land = false ∧
    acquiredIn r o ⟨[.land, .movable], .meshikhah⟩ .movable = true := by
  cases r <;> cases o <;> decide

/-- The slave, unclassified by 1:5, is not carried by land: a deal for a field and a
slave performed by pulling acquires neither. -/
theorem slave_not_agav (r : Reading) (o : Opinion) :
    acquiredIn r o ⟨[.land, .canaaniteSlave], .meshikhah⟩ .canaaniteSlave = false := by
  cases r <;> cases o <;> decide

/-! ## *Zoqeqin*: movables bind land for an oath (1:5d) -/

/-- In a claim, an oath owed on unguaranteed items extends to the land claimed with
them.  `owedDirect` is the background rule (that land alone draws no oath is
Mishnah Shevuot 6:5, outside this chapter; here it is a parameter). -/
def oathOwed (claim : List Asset) (owedDirect : Asset → Bool) (a : Asset) : Bool :=
  claim.contains a &&
    (owedDirect a ||
      (a == .land && claim.any fun b => guaranteeClass b == some false && owedDirect b))

/-- Background: an oath is owed on movables, never on land directly. -/
def owedBackground : Asset → Bool
  | .land => false
  | _ => true

theorem zoqeqin :
    oathOwed [.land, .movable] owedBackground .land = true ∧
    oathOwed [.land] owedBackground .land = false := by decide

/-! ## The emancipation dispute of 1:3 -/

inductive Agent | self | others
  deriving DecidableEq, Repr

/-- Routes to freedom as each opinion lists them: by money or deed, given or
received by the slave himself or by others.  `moneyOfOthers` is the Sages'
proviso that the money not be the slave's (a slave owns nothing apart from his
master). -/
def freedBy : Opinion → Mode → Agent → (moneyOfOthers : Bool) → Bool
  | .meir, .kesef, .others, _ => true
  | .meir, .shtar, .self, _ => true
  | .sages, .kesef, .self, own => own
  | .sages, .shtar, .others, _ => true
  | _, _, _, _ => false

/-- As listed, the two opinions' routes are disjoint: each inverts the other's
assignment of money and deed to self and others. -/
theorem emancipation_disjoint (m : Mode) (g : Agent) (p : Bool) :
    ¬ (freedBy .meir m g p = true ∧ freedBy .sages m g p = true) := by
  cases m <;> cases g <;> cases p <;> decide

/-- Both opinions free the slave by some money route and by some deed route. -/
theorem emancipation_both_media (o : Opinion) :
    (∃ g, freedBy o .kesef g true = true) ∧ (∃ g, freedBy o .shtar g true = true) := by
  cases o
  · exact ⟨⟨.others, rfl⟩, ⟨.self, rfl⟩⟩
  · exact ⟨⟨.self, rfl⟩, ⟨.others, rfl⟩⟩

end Scripture.Talmudic.Kinyan
