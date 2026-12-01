import Scripture.NavyaNyaya.Vyapti

/-!
# Layer 4 — Dignāga's wheel of reasons (*hetucakra*)

Dignāga (*Hetucakraḍamaru*; *Pramāṇasamuccaya* ch. 3) classifies a reason
(*hetu*) by how it is distributed over the **similar** instances (*sapakṣa*,
loci other than the subject where the property to be proved, *sādhya*, is
present) and the **dissimilar** instances (*vipakṣa*, loci where it is absent):
present in all, in none, or in some.  The 3 × 3 combinations form the wheel.
Exactly two cells are valid reasons — present in all or some similar instances
and absent from every dissimilar one, i.e. the second and third marks of the
triple mark (*trairūpya*: *anvaya*, *vyatireka*).  Two are contradictory
(*viruddha*: absent from the similar, present among the dissimilar), and the
other five are inconclusive (*anaikāntika*).

This module gives the wheel and a semantics for it.  An `Inference` is a finite
list of loci with a subject (*pakṣa*), a *sādhya* and a *hetu*; `cellOf`
computes its cell.  Proved for every finite inference:

* `valid_iff` — the cell is valid iff the reason co-occurs with the *sādhya* in
  some similar instance and every non-subject locus with the reason has the
  *sādhya* (pervasion over the known loci);
* `contradictory_iff` — the cell is contradictory iff the reason never
  co-occurs with the *sādhya* and occurs where it is absent: the reason is
  pervaded by the *absence* of the *sādhya*;
* `wheel_counts` — exactly 2 valid, 2 contradictory and 5 inconclusive cells;
* `all_cells_realized` — every cell is realized by a five-locus model;
* the classical examples: "sound is impermanent because it is produced" (valid,
  all/none), "… because it arises from effort" (valid, some/none), "… because
  it is knowable" (inconclusive, all/all), "… because it is audible"
  (inconclusive, none/none: the uncommon reason), and "sound is permanent
  because it is produced" (contradictory, none/all);
* `agrees_with_vyapti` — on the loci of `Scripture.NavyaNyaya.Vyapti`, smoke
  for fire is valid and fire for smoke is inconclusive, matching
  `vyapti_asymmetric`.

Not modelled: the first mark (*pakṣadharmatā*, presence in the subject) is a
separate condition, not part of the wheel; Dharmakīrti's later reform
(*svabhāva*, *kārya*, *anupalabdhi* reasons) and the inductive gap between
observed loci and pervasion in general.

Layer: **L4**.
-/

namespace Scripture.Buddhist.Hetucakra

/-- How a reason is distributed over a class of instances. -/
inductive Dist | all | none | some
  deriving DecidableEq, Repr

structure Cell where
  sapaksa : Dist
  vipaksa : Dist
  deriving DecidableEq, Repr

def dists : List Dist := [.all, .none, .some]

/-- The nine cells of the wheel. -/
def cells : List Cell := dists.flatMap fun a => dists.map fun b => ⟨a, b⟩

inductive Verdict | valid | contradictory | inconclusive
  deriving DecidableEq, Repr

def verdict (c : Cell) : Verdict :=
  match c.sapaksa, c.vipaksa with
  | .all, .none | .some, .none => .valid
  | .none, .all | .none, .some => .contradictory
  | _, _ => .inconclusive

theorem cells_length : cells.length = 9 := rfl

/-- **The wheel.** Two valid, two contradictory, five inconclusive cells. -/
theorem wheel_counts :
    (cells.filter (verdict · == .valid)).length = 2 ∧
    (cells.filter (verdict · == .contradictory)).length = 2 ∧
    (cells.filter (verdict · == .inconclusive)).length = 5 := by decide

/-- The valid cells are exactly the two with no dissimilar instance. -/
theorem valid_cells :
    cells.filter (verdict · == .valid) = [⟨.all, .none⟩, ⟨.some, .none⟩] := by decide

/-! ## Semantics over finite inferences -/

structure Inference (α : Type) where
  loci : List α
  paksa : α
  sadhya : α → Bool
  hetu : α → Bool

variable {α : Type}

/-- Distribution of `h` over a list (an empty class counts as "none"). -/
def distOf (h : α → Bool) (l : List α) : Dist :=
  if l.any h then (if l.all h then .all else .some) else .none

variable [DecidableEq α] in
def Inference.sapaksa (i : Inference α) : List α :=
  i.loci.filter fun l => l != i.paksa && i.sadhya l

variable [DecidableEq α] in
def Inference.vipaksa (i : Inference α) : List α :=
  i.loci.filter fun l => l != i.paksa && !i.sadhya l

variable [DecidableEq α] in
def Inference.cell (i : Inference α) : Cell :=
  ⟨distOf i.hetu i.sapaksa, distOf i.hetu i.vipaksa⟩

theorem distOf_none_iff (h : α → Bool) (l : List α) : distOf h l = .none ↔ l.any h = false := by
  unfold distOf
  cases hl : l.any h <;> simp
  split <;> simp

theorem verdict_valid_iff (c : Cell) :
    verdict c = .valid ↔ c.sapaksa ≠ .none ∧ c.vipaksa = .none := by
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem verdict_contradictory_iff (c : Cell) :
    verdict c = .contradictory ↔ c.sapaksa = .none ∧ c.vipaksa ≠ .none := by
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;> decide

theorem any_filter_iff (l : List α) (p h : α → Bool) :
    (l.filter p).any h = true ↔ ∃ x ∈ l, p x = true ∧ h x = true := by
  simp [List.any_eq_true]

theorem any_false_iff (l : List α) (h : α → Bool) : l.any h = false ↔ ¬ l.any h = true := by
  cases l.any h <;> simp

variable [DecidableEq α]

/-- **Validity = anvaya + vyatireka.** A cell is valid iff the reason occurs in
some similar instance and every non-subject locus bearing the reason bears the
*sādhya*. -/
theorem valid_iff (i : Inference α) :
    verdict i.cell = .valid ↔
      (∃ l ∈ i.loci, l ≠ i.paksa ∧ i.sadhya l = true ∧ i.hetu l = true) ∧
      (∀ l ∈ i.loci, l ≠ i.paksa → i.hetu l = true → i.sadhya l = true) := by
  rw [verdict_valid_iff]
  simp only [Inference.cell, ne_eq, distOf_none_iff, Bool.not_eq_false]
  rw [any_false_iff]
  unfold Inference.sapaksa Inference.vipaksa
  rw [any_filter_iff, any_filter_iff]
  constructor
  · rintro ⟨⟨x, hx, hp, hh⟩, hv⟩
    refine ⟨⟨x, hx, ?_, ?_, hh⟩, fun l hl hne hhl => ?_⟩
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp; exact hp.1
    · simp only [Bool.and_eq_true] at hp; exact hp.2
    · cases hs : i.sadhya l
      · exact absurd ⟨l, hl, by simp [hne, hs], hhl⟩ hv
      · rfl
  · rintro ⟨⟨x, hx, hne, hs, hh⟩, hv⟩
    refine ⟨⟨x, hx, by simp [hne, hs], hh⟩, ?_⟩
    rintro ⟨l, hl, hp, hhl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hp
    have := hv l hl hp.1 hhl
    rw [hp.2] at this; cases this

/-- **Contradictory = pervaded by the absence of the sādhya.** -/
theorem contradictory_iff (i : Inference α) :
    verdict i.cell = .contradictory ↔
      (∀ l ∈ i.loci, l ≠ i.paksa → i.hetu l = true → i.sadhya l = false) ∧
      (∃ l ∈ i.loci, l ≠ i.paksa ∧ i.sadhya l = false ∧ i.hetu l = true) := by
  rw [verdict_contradictory_iff]
  simp only [Inference.cell, ne_eq, distOf_none_iff, Bool.not_eq_false]
  rw [any_false_iff]
  unfold Inference.sapaksa Inference.vipaksa
  rw [any_filter_iff, any_filter_iff]
  constructor
  · rintro ⟨hs, ⟨x, hx, hp, hh⟩⟩
    refine ⟨fun l hl hne hhl => ?_, ⟨x, hx, ?_, ?_, hh⟩⟩
    · cases hsl : i.sadhya l
      · rfl
      · exact absurd ⟨l, hl, by simp [hne, hsl], hhl⟩ hs
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp; exact hp.1
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp; exact hp.2
  · rintro ⟨hv, ⟨x, hx, hne, hs, hh⟩⟩
    refine ⟨?_, ⟨x, hx, by simp [hne, hs], hh⟩⟩
    rintro ⟨l, hl, hp, hhl⟩
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hp
    have := hv l hl hp.1 hhl
    rw [hp.2] at this; cases this

/-- A valid reason licenses the inference on the known loci: any non-subject
locus with the reason has the *sādhya*. -/
theorem valid_pervades (i : Inference α) (h : verdict i.cell = .valid) (l : α)
    (hl : l ∈ i.loci) (hne : l ≠ i.paksa) (hh : i.hetu l = true) : i.sadhya l = true :=
  ((valid_iff i).mp h).2 l hl hne hh

/-! ## The classical examples: is sound impermanent? -/

inductive Thing | sound | pot | lightning | space | atom
  deriving DecidableEq, Repr

def things : List Thing := [.sound, .pot, .lightning, .space, .atom]

def impermanent : Thing → Bool | .pot | .lightning | .sound => true | _ => false
def permanent (t : Thing) : Bool := !impermanent t
def produced : Thing → Bool | .pot | .lightning | .sound => true | _ => false
def effortBorn : Thing → Bool | .pot | .sound => true | _ => false
def knowable : Thing → Bool := fun _ => true
def audible : Thing → Bool | .sound => true | _ => false

def soundInference (s h : Thing → Bool) : Inference Thing := ⟨things, .sound, s, h⟩

theorem produced_valid : (soundInference impermanent produced).cell = ⟨.all, .none⟩ ∧
    verdict (soundInference impermanent produced).cell = .valid := by decide

theorem effortBorn_valid : (soundInference impermanent effortBorn).cell = ⟨.some, .none⟩ ∧
    verdict (soundInference impermanent effortBorn).cell = .valid := by decide

theorem knowable_inconclusive : (soundInference impermanent knowable).cell = ⟨.all, .all⟩ ∧
    verdict (soundInference impermanent knowable).cell = .inconclusive := by decide

/-- The uncommon reason (*asādhāraṇa*): found only in the subject. -/
theorem audible_uncommon : (soundInference impermanent audible).cell = ⟨.none, .none⟩ ∧
    verdict (soundInference impermanent audible).cell = .inconclusive := by decide

/-- "Sound is permanent because it is produced" proves the opposite. -/
theorem produced_contradicts_permanence :
    (soundInference permanent produced).cell = ⟨.none, .all⟩ ∧
    verdict (soundInference permanent produced).cell = .contradictory := by decide

/-- Every cell of the wheel is realized over the five things, with sound as subject. -/
theorem all_cells_realized : ∀ c ∈ cells, ∃ h ∈
    [produced, effortBorn, knowable, audible, (fun t => t == .space || t == .sound),
     (fun t => t == .pot || t == .space), (fun t => t == .space || t == .atom),
     (fun t => t == .pot || t == .space || t == .atom),
     (fun t => t == .pot || t == .lightning || t == .space)],
    (soundInference impermanent h).cell = c := by decide

/-! ## Agreement with the Navya-Nyāya pervasion module -/

open Scripture.NavyaNyaya.Vyapti in
/-- On the loci of `Vyapti`, with the mountain as subject: smoke is a valid
reason for fire, fire an inconclusive reason for smoke — the asymmetry of
`vyapti_asymmetric` seen through the wheel. -/
theorem agrees_with_vyapti :
    verdict (Inference.cell ⟨loci, .mountain, fire, smoke⟩) = .valid ∧
    verdict (Inference.cell ⟨loci, .mountain, smoke, fire⟩) = .inconclusive := by
  decide

end Scripture.Buddhist.Hetucakra
