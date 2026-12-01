/-!
# Layer 1 — Ifá: the 256 *odù* as ℤ₂⁸

In Yorùbá Ifá divination each cast yields two columns of four marks, each mark
single (I) or double (II).  An *odù* is therefore an element of ℤ₂⁸, and there
are 2⁸ = 256 of them.  The 16 principal *odù* (*ojú odù*, the *méjì*) are those
whose two columns coincide; the remaining 240 are the *ọmọ odù* combinations.

This module provides the exact algebraic index for an oral-combinatorial verse
corpus (each *odù* heads a body of *ẹsẹ* verses).  The naming and the canonical
seniority order of the 16 *méjì* vary by lineage and are deliberately not fixed
here.

Layer: **L1**.
-/

namespace Scripture.Oral.Ifa

/-- One column of four marks (bit = single mark). -/
abbrev Leg := Fin 16

/-- An odù: right leg, left leg. -/
abbrev Odu := Leg × Leg

def allOdu : List Odu := (List.finRange 16).flatMap fun r => (List.finRange 16).map fun l => (r, l)

set_option maxRecDepth 20000

/-- 2⁸ = 256 odù. -/
theorem odu_count : allOdu.length = 256 := by rfl

/-- A principal (*méjì*) odù has identical legs. -/
def isMeji (o : Odu) : Bool := o.1 == o.2

/-- Exactly 16 principal odù; the other 240 are combinations. -/
theorem meji_count : (allOdu.filter isMeji).length = 16 := by rfl
theorem combination_count : (allOdu.filter (fun o => !isMeji o)).length = 240 := by rfl

/-- Index into a flat 256-entry verse table (`Fin 256`). -/
def index (o : Odu) : Fin 256 := ⟨o.1.val * 16 + o.2.val, by omega⟩

theorem index_injective (a b : Odu) (h : index a = index b) : a = b := by
  obtain ⟨⟨r₁, hr₁⟩, ⟨l₁, hl₁⟩⟩ := a
  obtain ⟨⟨r₂, hr₂⟩, ⟨l₂, hl₂⟩⟩ := b
  simp only [index, Fin.mk.injEq] at h
  have hr : r₁ = r₂ := by omega
  have hl : l₁ = l₂ := by omega
  subst hr; subst hl; rfl

/-- Every verse-table slot is the index of some odù: `index` is a bijection onto `Fin 256`. -/
theorem index_surjective (k : Fin 256) : ∃ o : Odu, index o = k :=
  ⟨(⟨k.val / 16, by omega⟩, ⟨k.val % 16, by omega⟩), by apply Fin.ext; simp only [index]; omega⟩

end Scripture.Oral.Ifa
