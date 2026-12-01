/-!
# Layer 2 — Overlap-discounted corroboration (weak Menger duality)

Counting chains over-counts corroboration when chains share a narrator: forty
chains that all pass through one transmitter are, epistemically, one report at
that generation.  The right measure is the number of *internally
vertex-disjoint* chains, which by Menger's theorem equals the size of a minimum
vertex cut.

This module proves the half of Menger's duality that matters for
certification, constructively and for any finite family:

* `disjoint_le_cut` — if every chain of a pairwise internally-disjoint family
  meets a set `C` of narrators, the family has at most `|C|` chains;
* `bottleneck` — chains through a single shared narrator corroborate at most once;
* `Certificate` — a disjoint family of size `k` plus a hitting set of size `k`
  pins the corroboration number to exactly `k` (min = max).

Classical grading by corroboration — *gharīb* (1), *ʿazīz* (2), *mashhūr* (≥ 3),
*mutawātir* (≥ a threshold the scholars set variously at 4, 5, 10, 12, 40, 70
and more) — is a function of that certified number, with the threshold an
explicit parameter rather than a hidden choice.

Layer: **L2**.
-/

namespace Scripture.Core.Provenance.Corroboration

/-- A chain is a list of narrator ids from source to collector. -/
abbrev Chain := List Nat

/-- Interior narrators (all but the first and the last). -/
def interior (c : Chain) : List Nat := (c.drop 1).dropLast

/-- Two chains share no interior narrator. -/
def InteriorDisjoint (a b : Chain) : Prop := ∀ x, x ∈ interior a → x ∉ interior b

instance (a b : Chain) : Decidable (InteriorDisjoint a b) := by
  unfold InteriorDisjoint; exact inferInstance

/-- A family whose chains are pairwise interior-disjoint. -/
def DisjointFamily (fam : List Chain) : Prop := fam.Pairwise InteriorDisjoint

/-- `C` hits every chain of the family in its interior. -/
def Hits (C : List Nat) (fam : List Chain) : Prop := ∀ c ∈ fam, ∃ x ∈ C, x ∈ interior c

/-- **Weak Menger duality.** A disjoint family is no larger than any hitting set. -/
theorem disjoint_le_cut : ∀ (fam : List Chain) (C : List Nat),
    DisjointFamily fam → Hits C fam → fam.length ≤ C.length
  | [], _, _, _ => Nat.zero_le _
  | c :: rest, C, hd, hh => by
    obtain ⟨x, hxC, hxc⟩ := hh c (List.mem_cons_self ..)
    have hd' := List.pairwise_cons.mp hd
    have hrest : Hits (C.erase x) rest := by
      intro c' hc'
      obtain ⟨y, hyC, hyc'⟩ := hh c' (List.mem_cons_of_mem _ hc')
      refine ⟨y, ?_, hyc'⟩
      have hne : y ≠ x := by
        intro hyx
        subst hyx
        exact hd'.1 c' hc' y hxc hyc'
      exact (List.mem_erase_of_ne hne).mpr hyC
    have ih := disjoint_le_cut rest (C.erase x) hd'.2 hrest
    rw [List.length_erase_of_mem hxC] at ih
    have hpos : 0 < C.length := List.length_pos_of_mem hxC
    simp only [List.length_cons]
    omega

/-- **Bottleneck.** If every chain passes through narrator `b` (in its interior),
a disjoint family has at most one chain — however many chains are counted. -/
theorem bottleneck (fam : List Chain) (b : Nat) (hd : DisjointFamily fam)
    (hb : ∀ c ∈ fam, b ∈ interior c) : fam.length ≤ 1 := by
  have := disjoint_le_cut fam [b] hd (fun c hc => ⟨b, List.mem_singleton_self _, hb c hc⟩)
  simpa using this

/-- Valid chains follow attested edges. -/
def Valid (E : List (Nat × Nat)) : Chain → Prop
  | a :: b :: rest => (a, b) ∈ E ∧ Valid E (b :: rest)
  | _ => True

instance (E : List (Nat × Nat)) : (c : Chain) → Decidable (Valid E c)
  | a :: b :: rest =>
    have : Decidable (Valid E (b :: rest)) := instDecidableValid E (b :: rest)
    if h : (a, b) ∈ E ∧ Valid E (b :: rest) then isTrue h else isFalse h
  | [] => isTrue trivial
  | [_] => isTrue trivial

/-- An exact corroboration certificate between source `s` and collector `t`. -/
structure Certificate (E : List (Nat × Nat)) (s t : Nat) (k : Nat) where
  family : List Chain
  cut : List Nat
  family_size : family.length = k
  cut_size : cut.length = k
  valid : ∀ c ∈ family, Valid E c ∧ c.head? = some s ∧ c.getLast? = some t
  disjoint : DisjointFamily family
  /-- Soundness of the cut over *all* valid `s`–`t` chains is the caller's
  obligation (it is what makes `k` the maximum); for the family it is checked. -/
  hits : Hits cut family

/-- A certificate's family is as large as any disjoint family the cut hits. -/
theorem Certificate.maximal {E : List (Nat × Nat)} {s t k : Nat} (cert : Certificate E s t k)
    (fam : List Chain) (hd : DisjointFamily fam) (hh : Hits cert.cut fam) :
    fam.length ≤ cert.family.length := by
  have := disjoint_le_cut fam cert.cut hd hh
  rw [cert.cut_size] at this
  rw [cert.family_size]
  exact this

/-- Classical grading by certified corroboration, with an explicit *tawātur* threshold. -/
inductive Grade
  | gharib | aziz | mashhur | mutawatir
  deriving DecidableEq, Repr

def grade (threshold k : Nat) : Grade :=
  if threshold ≤ k then .mutawatir
  else if k ≥ 3 then .mashhur
  else if k = 2 then .aziz
  else .gharib

/-- Grading is monotone in the threshold: raising the bar never upgrades a report. -/
theorem grade_mutawatir_antitone {t₁ t₂ k : Nat} (h : t₁ ≤ t₂)
    (h₂ : grade t₂ k = .mutawatir) : grade t₁ k = .mutawatir := by
  unfold grade at *
  split at h₂
  · next hk => simp [show t₁ ≤ k by omega]
  · split at h₂ <;> (try split at h₂) <;> cases h₂

end Scripture.Core.Provenance.Corroboration
