/- gate4
id: romans-3-28-james-2-24-justification
tradition: biblical
debate: Rom 3:28 (justified by faith apart from works of the law) vs James 2:24 (justified by works and not by faith alone) — contradiction under univocal senses, consistency under distinct senses of "faith", "works" and "justify"
claimed_layer: 4
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- shard: sblgnt
  ref: Rom 3:28
  quote: δικαιοῦσθαι πίστει ἄνθρωπον χωρὶς ἔργων νόμου
-/

/-!
# Romans 3:28 and James 2:24

* Rom 3:28: "we hold that a person is justified by faith apart from works of the
  law" (δικαιοῦσθαι πίστει ἄνθρωπον χωρὶς ἔργων νόμου).
* James 2:24: "you see that a person is justified by works and not by faith alone"
  (ἐξ ἔργων δικαιοῦται ἄνθρωπος καὶ οὐκ ἐκ πίστεως μόνον).

**Univocal reading.** If "faith", "works" and "justified" mean the same in both
letters, Paul asserts that faith suffices and works are not necessary, James that
faith does not suffice and works are necessary: `univocal_faith_clash` and
`univocal_works_clash` derive `False` from either pair.

**Distinct senses** (the standard harmonization):

* faith — Paul: trusting faith (Rom 4:3, citing Gen 15:6); James: the "faith
  alone" of bare assent, which "even the demons" have (2:19);
* works — Paul: works of the law (ἔργα νόμου), circumcision and Torah observance
  as a ground (Abraham was reckoned righteous before circumcision, Rom 4:10);
  James: deeds of faith (Abraham offering Isaac, 2:21; Rahab, 2:25);
* justified — Paul: declared righteous before God; James: shown to be righteous
  ("I will show you my faith by my works", 2:18).

In a model with Abraham, Rahab and the demons, both claims hold together with the
bridging premise that living faith works (`romans_james_consistent`).  Under that
premise the two senses of "justified" pick out the same people
(`coextensive_of_living_faith`): they differ in sense — ground versus evidence —
not in extension.  James's insufficiency claim needs the assent sense of "faith":
read with Paul's sense it fails in the model (`james_needs_assent_sense`).
-/

namespace Gate4.LLM.Romans328James224Justification

/-! ## Univocal senses clash -/

/-- Sufficiency of faith (Rom 3:28) against its insufficiency (James 2:24), same senses. -/
theorem univocal_faith_clash {α : Type} (faith justified : α → Prop)
    (rom_3_28 : ∀ x, faith x → justified x)
    (jas_2_24 : ∃ x, faith x ∧ ¬ justified x) : False := by
  obtain ⟨x, hf, hn⟩ := jas_2_24
  exact hn (rom_3_28 x hf)

/-- Works not necessary (Rom 3:28) against works necessary (James 2:24), same senses. -/
theorem univocal_works_clash {α : Type} (works justified : α → Prop)
    (rom_3_28 : ∃ x, justified x ∧ ¬ works x)
    (jas_2_24 : ∀ x, justified x → works x) : False := by
  obtain ⟨x, hj, hn⟩ := rom_3_28
  exact hn (jas_2_24 x hj)

/-! ## Distinct senses: a model -/

inductive Person | abraham | rahab | demons
  deriving DecidableEq, Repr

/-- Assent to true propositions ("even the demons believe", James 2:19). -/
def assent : Person → Bool
  | _ => true

/-- Trusting faith (Paul's πίστις). -/
def trust : Person → Bool
  | .demons => false
  | _ => true

/-- Works of the law as a ground of standing: Abraham at Gen 15:6 was uncircumcised,
Rahab a Gentile. -/
def worksOfLaw : Person → Bool
  | _ => false

/-- Deeds of faith: Abraham offering Isaac (2:21), Rahab receiving the messengers (2:25). -/
def deeds : Person → Bool
  | .demons => false
  | _ => true

/-- Paul's "justified": declared righteous, on the ground of trusting faith. -/
def justifiedP (x : Person) : Bool := trust x

/-- James's "justified": shown righteous — faith evidenced by deeds. -/
def justifiedJ (x : Person) : Bool := trust x && deeds x

/-- Rom 3:28 in Paul's senses: trusting faith suffices, and works of the law are not required. -/
def RomansClaim : Prop :=
  (∀ x, trust x = true → justifiedP x = true) ∧ ∃ x, justifiedP x = true ∧ worksOfLaw x = false

/-- James 2:24 in James's senses: being shown righteous requires deeds, and bare assent
("faith alone") does not suffice. -/
def JamesClaim : Prop :=
  (∀ x, justifiedJ x = true → deeds x = true) ∧ ∃ x, assent x = true ∧ justifiedJ x = false

/-- Bridging premise (Gal 5:6; James 2:17–18): living faith works. -/
def LivingFaith : Prop := ∀ x, trust x = true → deeds x = true

/-- **Consistency under distinct senses.** -/
theorem romans_james_consistent : RomansClaim ∧ JamesClaim ∧ LivingFaith := by
  refine ⟨⟨?_, .abraham, rfl, rfl⟩, ⟨?_, .demons, rfl, rfl⟩, ?_⟩
  · intro x; cases x <;> decide
  · intro x; cases x <;> decide
  · intro x; cases x <;> decide

/-- The two senses of "faith" differ: the demons assent but do not trust. -/
theorem faith_senses_differ : assent .demons = true ∧ trust .demons = false := ⟨rfl, rfl⟩

/-- **Same extension, different sense.** For any population, if living faith works,
Paul's "justified" (trust) and James's (trust evidenced by deeds) coincide. -/
theorem coextensive_of_living_faith {α : Type} (trust' deeds' : α → Bool)
    (bridge : ∀ x, trust' x = true → deeds' x = true) (x : α) :
    trust' x = (trust' x && deeds' x) := by
  cases ht : trust' x
  · rfl
  · exact (congrArg (fun b => true && b) (bridge x ht)).symm

theorem justified_senses_coextensive (x : Person) : justifiedP x = justifiedJ x :=
  coextensive_of_living_faith trust deeds romans_james_consistent.2.2 x

/-- James's insufficiency claim needs the assent sense of "faith": with Paul's sense
(trust) there is no one who has faith yet is not justified in James's sense. -/
theorem james_needs_assent_sense : ¬ ∃ x, trust x = true ∧ justifiedJ x = false := by
  rintro ⟨x, ht, hj⟩
  have hjt : justifiedJ x = true := (justified_senses_coextensive x).symm.trans ht
  rw [hjt] at hj
  cases hj

end Gate4.LLM.Romans328James224Justification
