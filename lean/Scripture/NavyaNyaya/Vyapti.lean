/-!
# Layer 4 — Inference (*anumāna*): pervasion, its fallacies, and *kevalānvayī*

The stock inference: *the mountain has fire, because it has smoke; wherever
there is smoke there is fire, as in a kitchen* (*parvato vahnimān dhūmāt*).

* **Pervasion (*vyāpti*)**: the reason (*hetu*) occurs only where the property to
  be proved (*sādhya*) occurs.
* **Validity**: pervasion plus the reason's presence in the subject
  (*pakṣadharmatā*) yields the conclusion (`anumana_valid`).
* **Asymmetry**: smoke is pervaded by fire, not conversely — the red-hot iron
  ball (*ayogolaka*) has fire without smoke (`vyapti_asymmetric`).
* **Pseudo-reasons (*hetvābhāsa*)**: the *deviating* reason (*savyabhicāra*) is
  exactly the failure of pervasion; the *contradictory* reason (*viruddha*),
  with subject-presence, refutes the thesis; the *unestablished* reason
  (*asiddha*) is absent from the subject.
* **Universally positive (*kevalānvayī*) properties** such as knowability
  (*prameyatva*) have no counter-instance (*vipakṣa*): negative concomitance
  (*vyatireka*) holds vacuously for **every** reason and so cannot establish
  them (`kevalanvayi_vyatireka_vacuous`).

Layer: **L4**.
-/

namespace Scripture.NavyaNyaya.Vyapti

inductive Locus | mountain | kitchen | lake | ironBall
  deriving DecidableEq, Repr

def loci : List Locus := [.mountain, .kitchen, .lake, .ironBall]

theorem loci_complete (l : Locus) : l ∈ loci := by cases l <;> decide

/-- Occurrence of a property at a locus. -/
abbrev Occ := Locus → Bool

def smoke : Occ := fun l => l == .mountain || l == .kitchen
def fire : Occ := fun l => l == .mountain || l == .kitchen || l == .ironBall
def water : Occ := fun l => l == .lake
def knowable : Occ := fun _ => true

/-- Pervasion of `h` by `s`. -/
def vyapti (h s : Occ) : Prop := ∀ l, h l = true → s l = true

instance (h s : Occ) : Decidable (vyapti h s) :=
  decidable_of_iff (loci.all fun l => !h l || s l) (by
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
    exact ⟨fun H l hl => (H l (loci_complete l)).resolve_left (by simp [hl]),
      fun H l _ => by
        cases hh : h l
        · exact Or.inl rfl
        · exact Or.inr (H l hh)⟩)

/-- **Validity of inference.** -/
theorem anumana_valid (h s : Occ) (paksa : Locus) (hv : vyapti h s) (hp : h paksa = true) :
    s paksa = true := hv paksa hp

theorem smoke_pervaded_by_fire : vyapti smoke fire := by decide

/-- **Asymmetry**: the iron ball has fire without smoke. -/
theorem vyapti_asymmetric : vyapti smoke fire ∧ ¬ vyapti fire smoke := by decide

/-- The mountain has fire. -/
theorem mountain_has_fire : fire .mountain = true :=
  anumana_valid smoke fire .mountain smoke_pervaded_by_fire rfl

/-- Deviating reason: occurs somewhere the *sādhya* does not. -/
def savyabhicara (h s : Occ) : Prop := ∃ l, h l = true ∧ s l = false

theorem savyabhicara_iff_not_vyapti (h s : Occ) : savyabhicara h s ↔ ¬ vyapti h s := by
  constructor
  · rintro ⟨l, hl, sl⟩ hv; rw [hv l hl] at sl; cases sl
  · intro hn
    apply Classical.byContradiction
    intro hno
    exact hn fun l hl => by
      cases hs : s l
      · exact absurd ⟨l, hl, hs⟩ hno
      · rfl

/-- "The mountain has fire because it has fire-or-water-presence" deviates (the lake). -/
theorem deviating_example : savyabhicara (fun l => fire l || water l) fire := ⟨.lake, rfl, rfl⟩

/-- Contradictory reason: pervaded by the *absence* of the *sādhya*. -/
def viruddha (h s : Occ) : Prop := ∀ l, h l = true → s l = false

theorem viruddha_refutes (h s : Occ) (paksa : Locus) (hv : viruddha h s) (hp : h paksa = true) :
    s paksa = false := hv paksa hp

/-- Unestablished reason: absent from the subject. -/
def asiddha (h : Occ) (paksa : Locus) : Prop := h paksa = false

/-- "The lake has fire because it has smoke": the reason is unestablished. -/
theorem lake_asiddha : asiddha smoke .lake := rfl

/-- Negative concomitance: where the *sādhya* is absent, the reason is absent. -/
def vyatireka (h s : Occ) : Prop := ∀ l, s l = false → h l = false

/-- *Kevalānvayī*: present everywhere, hence without counter-instance. -/
def kevalanvayi (s : Occ) : Prop := ∀ l, s l = true

/-- **Vacuity.** For a universally positive *sādhya*, every reason — even an
irrelevant one — satisfies negative concomitance; *vyatireka* cannot establish it. -/
theorem kevalanvayi_vyatireka_vacuous (s : Occ) (hk : kevalanvayi s) (h : Occ) : vyatireka h s := by
  intro l hl; rw [hk l] at hl; cases hl

theorem knowable_kevalanvayi : kevalanvayi knowable := fun _ => rfl

/-- The five members (*pañcāvayava*) of a demonstration. -/
structure Avayava where
  pratijna : Locus × Occ      -- thesis: subject has *sādhya*
  hetu : Occ                  -- reason
  udaharana : Locus           -- example (*sapakṣa*)
  upanaya : Prop              -- application: the subject has the reason
  nigamana : Prop             -- conclusion

/-- A demonstration is sound when its example exhibits both reason and *sādhya*,
pervasion holds, and the reason is present in the subject. -/
def Avayava.sound (a : Avayava) : Prop :=
  a.hetu a.udaharana = true ∧ a.pratijna.2 a.udaharana = true ∧
  vyapti a.hetu a.pratijna.2 ∧ a.hetu a.pratijna.1 = true

def mountainArgument : Avayava :=
  ⟨(.mountain, fire), smoke, .kitchen, smoke .mountain = true, fire .mountain = true⟩

theorem mountainArgument_sound : mountainArgument.sound := ⟨rfl, rfl, smoke_pervaded_by_fire, rfl⟩

end Scripture.NavyaNyaya.Vyapti
