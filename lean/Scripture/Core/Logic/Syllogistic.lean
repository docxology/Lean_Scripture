/-!
# Layer 4 — The categorical syllogism: a complete census of the 256 forms

Aristotle's syllogistic (*Prior Analytics* A 4–7) was the shared logic of the
scholastic (Christian), Avicennan (Islamic) and later Indian-comparative
debates.  A categorical proposition says of a subject term and a predicate term
that all (**A**), no (**E**), some (**I**) or some … not (**O**) subjects fall
under the predicate.  A syllogism has a major premise, a minor premise and a
conclusion *S–P*; the middle term *M* sits in one of four **figures**:

| figure | major | minor |
|---|---|---|
| 1 | M–P | S–M |
| 2 | P–M | S–M |
| 3 | M–P | M–S |
| 4 | P–M | M–S |

With three quantified propositions there are 4³ moods per figure, 256 forms in
all.  Semantics: a model is a finite list of individuals with an extension for
each term.  **Existential import** (the traditional reading) requires every
term to be non-empty.

The kernel cannot quantify over all models directly, so the module proves a
**small-model property** first.  The truth of every categorical proposition
depends only on which of the 8 Venn regions of S, M, P are occupied
(`holds_eq_pattern`), and every occupancy pattern is realized by a model
(`pattern_realized`).  Hence validity over *all* finite models coincides with
validity over the 256 patterns (`validB_iff`), which the kernel decides:

* `census` — exactly **24** forms are valid with existential import and **15**
  without;
* `named_valid` — the 24 are exactly the traditional moods (Barbara, Celarent,
  Darii, Ferio, …, Fresison, with the five subalterns Barbari, Celaront,
  Cesaro, Camestros, Calemos);
* `darapti_needs_import` — Darapti (and the other 8 strengthened or
  import-dependent forms) are valid only under existential import.

Not modelled: modal syllogistic (Aristotle's or Avicenna's), singular and
indefinite propositions, Avicenna's temporal readings, and the medieval theory
of supposition.

Layer: **L4** — a logic module alongside FDE and modal logic; nothing in the
lower layers depends on it.
-/

namespace Scripture.Core.Logic.Syllogistic

inductive Term | S | M | P
  deriving DecidableEq, Repr

inductive Q | A | E | I | O
  deriving DecidableEq, Repr

/-- A categorical proposition `q subj pred`. -/
structure Cat where
  q : Q
  subj : Term
  pred : Term
  deriving DecidableEq, Repr

/-! ## Models and Venn patterns -/

structure Model (α : Type) where
  elems : List α
  ext : Term → α → Bool

def holdsModel {α : Type} (m : Model α) (c : Cat) : Bool :=
  match c.q with
  | .A => m.elems.all fun x => !m.ext c.subj x || m.ext c.pred x
  | .E => m.elems.all fun x => !(m.ext c.subj x && m.ext c.pred x)
  | .I => m.elems.any fun x => m.ext c.subj x && m.ext c.pred x
  | .O => m.elems.any fun x => m.ext c.subj x && !m.ext c.pred x

/-- Region `r` (0–7) lies inside term `t`: bit 0 = S, bit 1 = M, bit 2 = P. -/
def inR : Term → Fin 8 → Bool
  | .S, r => r.val % 2 == 1
  | .M, r => r.val / 2 % 2 == 1
  | .P, r => r.val / 4 % 2 == 1

/-- Which regions are occupied. -/
abbrev Pattern := Fin 8 → Bool

def regions : List (Fin 8) := List.finRange 8

def holdsPat (pat : Pattern) (c : Cat) : Bool :=
  match c.q with
  | .A => regions.all fun r => !(pat r && inR c.subj r) || inR c.pred r
  | .E => regions.all fun r => !(pat r && inR c.subj r && inR c.pred r)
  | .I => regions.any fun r => pat r && inR c.subj r && inR c.pred r
  | .O => regions.any fun r => pat r && inR c.subj r && !inR c.pred r

/-- The region of an individual. -/
def region {α : Type} (m : Model α) (x : α) : Fin 8 :=
  ⟨(if m.ext .S x then 1 else 0) + (if m.ext .M x then 2 else 0) + (if m.ext .P x then 4 else 0), by
    split <;> split <;> split <;> omega⟩

theorem inR_region {α : Type} (m : Model α) (x : α) (t : Term) : inR t (region m x) = m.ext t x := by
  cases hs : m.ext .S x <;> cases hm : m.ext .M x <;> cases hp : m.ext .P x <;>
    cases t <;> simp [region, inR, hs, hm, hp] <;> first | rfl | decide

def patternOf {α : Type} (m : Model α) : Pattern := fun r => m.elems.any fun x => region m x == r

theorem mem_regions (r : Fin 8) : r ∈ regions := List.mem_finRange r

/-! Bool–Prop bridges used by the small-model proof. -/

theorem all_imp {β : Type} (l : List β) (f g : β → Bool) :
    (l.all fun x => !f x || g x) = true ↔ ∀ x ∈ l, f x = true → g x = true := by
  rw [List.all_eq_true]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  cases f x <;> cases g x <;> decide

theorem all_nand {β : Type} (l : List β) (f g : β → Bool) :
    (l.all fun x => !(f x && g x)) = true ↔ ∀ x ∈ l, f x = true → g x = true → False := by
  rw [List.all_eq_true]
  apply forall_congr'; intro x; apply imp_congr_right; intro _
  cases f x <;> cases g x <;> decide

theorem any_and {β : Type} (l : List β) (f g : β → Bool) :
    (l.any fun x => f x && g x) = true ↔ ∃ x ∈ l, f x = true ∧ g x = true := by
  rw [List.any_eq_true]
  apply exists_congr; intro x; apply and_congr_right; intro _
  rw [Bool.and_eq_true]

theorem occ_iff {α : Type} (m : Model α) (r : Fin 8) :
    patternOf m r = true ↔ ∃ x ∈ m.elems, region m x = r := by
  unfold patternOf
  rw [List.any_eq_true]
  apply exists_congr; intro x; apply and_congr_right; intro _
  exact beq_iff_eq

theorem and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  rw [Bool.and_eq_true]

/-- **Small-model property, part 1.** A proposition's truth depends only on the
occupancy pattern of the eight regions. -/
theorem holds_eq_pattern {α : Type} (m : Model α) (c : Cat) :
    holdsModel m c = holdsPat (patternOf m) c := by
  rcases c with ⟨q, s, p⟩
  apply Bool.eq_iff_iff.mpr
  cases q
  · show (m.elems.all fun x => !m.ext s x || m.ext p x) = true ↔
      (regions.all fun r => !(patternOf m r && inR s r) || inR p r) = true
    rw [all_imp, all_imp]
    constructor
    · intro h r _ hrs
      obtain ⟨hocc, hs⟩ := (and_true_iff _ _).mp hrs
      obtain ⟨x, hx, rfl⟩ := (occ_iff m r).mp hocc
      rw [inR_region] at hs ⊢
      exact h x hx hs
    · intro h x hx hs
      have := h (region m x) (mem_regions _)
        ((and_true_iff _ _).mpr ⟨(occ_iff m _).mpr ⟨x, hx, rfl⟩, by rw [inR_region]; exact hs⟩)
      rwa [inR_region] at this
  · show (m.elems.all fun x => !(m.ext s x && m.ext p x)) = true ↔
      (regions.all fun r => !((patternOf m r && inR s r) && inR p r)) = true
    rw [all_nand, all_nand]
    constructor
    · intro h r _ hrs hp
      obtain ⟨hocc, hs⟩ := (and_true_iff _ _).mp hrs
      obtain ⟨x, hx, rfl⟩ := (occ_iff m r).mp hocc
      rw [inR_region] at hs hp
      exact h x hx hs hp
    · intro h x hx hs hp
      exact h (region m x) (mem_regions _)
        ((and_true_iff _ _).mpr ⟨(occ_iff m _).mpr ⟨x, hx, rfl⟩, by rw [inR_region]; exact hs⟩)
        (by rw [inR_region]; exact hp)
  · show (m.elems.any fun x => m.ext s x && m.ext p x) = true ↔
      (regions.any fun r => (patternOf m r && inR s r) && inR p r) = true
    rw [any_and, any_and]
    constructor
    · rintro ⟨x, hx, hs, hp⟩
      exact ⟨region m x, mem_regions _,
        (and_true_iff _ _).mpr ⟨(occ_iff m _).mpr ⟨x, hx, rfl⟩, by rw [inR_region]; exact hs⟩,
        by rw [inR_region]; exact hp⟩
    · rintro ⟨r, _, hrs, hp⟩
      obtain ⟨hocc, hs⟩ := (and_true_iff _ _).mp hrs
      obtain ⟨x, hx, rfl⟩ := (occ_iff m r).mp hocc
      rw [inR_region] at hs hp
      exact ⟨x, hx, hs, hp⟩
  · show (m.elems.any fun x => m.ext s x && !m.ext p x) = true ↔
      (regions.any fun r => (patternOf m r && inR s r) && !inR p r) = true
    rw [any_and, any_and]
    constructor
    · rintro ⟨x, hx, hs, hp⟩
      exact ⟨region m x, mem_regions _,
        (and_true_iff _ _).mpr ⟨(occ_iff m _).mpr ⟨x, hx, rfl⟩, by rw [inR_region]; exact hs⟩,
        by rw [inR_region]; exact hp⟩
    · rintro ⟨r, _, hrs, hp⟩
      obtain ⟨hocc, hs⟩ := (and_true_iff _ _).mp hrs
      obtain ⟨x, hx, rfl⟩ := (occ_iff m r).mp hocc
      rw [inR_region] at hs hp
      exact ⟨x, hx, hs, hp⟩

/-- Non-emptiness of a term, in a model and in a pattern. -/
def neModel {α : Type} (m : Model α) (t : Term) : Bool := m.elems.any (m.ext t)
def nePat (pat : Pattern) (t : Term) : Bool := regions.any fun r => pat r && inR t r

theorem ne_eq_pattern {α : Type} (m : Model α) (t : Term) : neModel m t = nePat (patternOf m) t := by
  apply Bool.eq_iff_iff.mpr
  unfold neModel nePat
  rw [List.any_eq_true, any_and]
  constructor
  · rintro ⟨x, hx, ht⟩
    exact ⟨region m x, mem_regions _, (occ_iff m _).mpr ⟨x, hx, rfl⟩, by rw [inR_region]; exact ht⟩
  · rintro ⟨r, _, hocc, ht⟩
    obtain ⟨x, hx, rfl⟩ := (occ_iff m r).mp hocc
    exact ⟨x, hx, by rw [inR_region] at ht; exact ht⟩

/-- **Small-model property, part 2.** Every pattern is the pattern of a model:
one individual per occupied region. -/
def canonical (pat : Pattern) : Model (Fin 8) := ⟨regions.filter pat, inR⟩

theorem region_canonical (pat : Pattern) (r : Fin 8) : region (canonical pat) r = r := by
  have key : ∀ r : Fin 8, ((if inR .S r then 1 else 0) + (if inR .M r then 2 else 0) +
      (if inR .P r then 4 else 0)) = r.val := by decide
  exact Fin.ext (key r)

theorem pattern_realized (pat : Pattern) (r : Fin 8) : patternOf (canonical pat) r = pat r := by
  simp only [patternOf, region_canonical]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, beq_iff_eq, canonical, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩; exact hx
  · intro h; exact ⟨r, ⟨mem_regions r, h⟩, rfl⟩

theorem holdsPat_congr {p q : Pattern} (h : ∀ r, p r = q r) (c : Cat) : holdsPat p c = holdsPat q c := by
  have : p = q := funext h
  rw [this]

theorem nePat_congr {p q : Pattern} (h : ∀ r, p r = q r) (t : Term) : nePat p t = nePat q t := by
  have : p = q := funext h
  rw [this]

/-! ## Syllogisms and validity -/

structure Syll where
  major : Cat
  minor : Cat
  concl : Cat
  deriving DecidableEq, Repr

def terms : List Term := [.S, .M, .P]

/-- Validity over all finite models; `ei` imposes existential import. -/
def Valid (ei : Bool) (σ : Syll) : Prop :=
  ∀ (α : Type) (m : Model α), (ei = true → ∀ t ∈ terms, neModel m t = true) →
    holdsModel m σ.major = true → holdsModel m σ.minor = true → holdsModel m σ.concl = true

/-- All Boolean lists of length `n`. -/
def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (boolLists n).flatMap fun l => [false :: l, true :: l]

theorem mem_boolLists : ∀ (l : List Bool), l ∈ boolLists l.length
  | [] => by simp [boolLists]
  | b :: l => by
    simp only [boolLists, List.length_cons, List.mem_flatMap]
    exact ⟨l, mem_boolLists l, by cases b <;> simp⟩

def patterns : List Pattern := (boolLists 8).map fun l r => l.getD r.val false

theorem patterns_complete (pat : Pattern) : ∃ p ∈ patterns, ∀ r, p r = pat r := by
  refine ⟨fun r => (regions.map pat).getD r.val false, ?_, ?_⟩
  · apply List.mem_map.mpr
    exact ⟨regions.map pat, by simpa [regions] using mem_boolLists (regions.map pat), rfl⟩
  · intro r
    simp [regions, List.getD_eq_getElem?_getD]

def checkPat (ei : Bool) (σ : Syll) (pat : Pattern) : Bool :=
  !((!ei || terms.all (nePat pat)) && holdsPat pat σ.major && holdsPat pat σ.minor) ||
    holdsPat pat σ.concl

/-- The decision procedure: check the 256 occupancy patterns. -/
def validB (ei : Bool) (σ : Syll) : Bool := patterns.all (checkPat ei σ)

/-- **Small-model theorem.** The 256-pattern check decides validity over all
finite models. -/
theorem validB_iff (ei : Bool) (σ : Syll) : validB ei σ = true ↔ Valid ei σ := by
  constructor
  · intro h α m hne h1 h2
    obtain ⟨p, hp, hpe⟩ := patterns_complete (patternOf m)
    rw [holds_eq_pattern, ← holdsPat_congr hpe] at h1 h2 ⊢
    have hterms : (!ei || terms.all (nePat p)) = true := by
      cases ei
      · rfl
      · simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
        intro t ht
        rw [nePat_congr hpe, ← ne_eq_pattern]
        exact hne rfl t ht
    have hc := List.all_eq_true.mp h p hp
    unfold checkPat at hc
    rw [hterms, h1, h2] at hc
    simpa using hc
  · intro h
    apply List.all_eq_true.mpr
    intro pat _
    have hv := h (Fin 8) (canonical pat)
    simp only [checkPat, Bool.or_eq_true, Bool.not_eq_true']
    have e : ∀ c, holdsModel (canonical pat) c = holdsPat pat c := fun c => by
      rw [holds_eq_pattern]; exact holdsPat_congr (pattern_realized pat) c
    have et : ∀ t, neModel (canonical pat) t = nePat pat t := fun t => by
      rw [ne_eq_pattern]; exact nePat_congr (pattern_realized pat) t
    by_cases hc : holdsPat pat σ.concl = true
    · exact Or.inr hc
    · left
      cases hm : holdsPat pat σ.major
      · simp
      cases hn : holdsPat pat σ.minor
      · simp
      cases hei : (!ei || terms.all (nePat pat))
      · rfl
      · exfalso; apply hc
        rw [← e]
        refine hv (fun hei' t ht => ?_) (by rw [e]; exact hm) (by rw [e]; exact hn)
        rw [et]
        subst hei'
        simp only [Bool.not_true, Bool.false_or, List.all_eq_true] at hei
        exact hei t ht

/-! ## The 256 forms -/

inductive Fig | one | two | three | four
  deriving DecidableEq, Repr

def mk (f : Fig) (a b c : Q) : Syll :=
  match f with
  | .one => ⟨⟨a, .M, .P⟩, ⟨b, .S, .M⟩, ⟨c, .S, .P⟩⟩
  | .two => ⟨⟨a, .P, .M⟩, ⟨b, .S, .M⟩, ⟨c, .S, .P⟩⟩
  | .three => ⟨⟨a, .M, .P⟩, ⟨b, .M, .S⟩, ⟨c, .S, .P⟩⟩
  | .four => ⟨⟨a, .P, .M⟩, ⟨b, .M, .S⟩, ⟨c, .S, .P⟩⟩

def qs : List Q := [.A, .E, .I, .O]
def figs : List Fig := [.one, .two, .three, .four]

def allForms : List Syll :=
  figs.flatMap fun f => qs.flatMap fun a => qs.flatMap fun b => qs.map fun c => mk f a b c

set_option maxRecDepth 100000 in
theorem allForms_length : allForms.length = 256 := by decide

/-- The traditional names (mood letters major-minor-conclusion). -/
def named : List (String × Syll) :=
  [("Barbara", mk .one .A .A .A), ("Celarent", mk .one .E .A .E), ("Darii", mk .one .A .I .I),
   ("Ferio", mk .one .E .I .O), ("Barbari", mk .one .A .A .I), ("Celaront", mk .one .E .A .O),
   ("Cesare", mk .two .E .A .E), ("Camestres", mk .two .A .E .E), ("Festino", mk .two .E .I .O),
   ("Baroco", mk .two .A .O .O), ("Cesaro", mk .two .E .A .O), ("Camestros", mk .two .A .E .O),
   ("Darapti", mk .three .A .A .I), ("Disamis", mk .three .I .A .I), ("Datisi", mk .three .A .I .I),
   ("Felapton", mk .three .E .A .O), ("Bocardo", mk .three .O .A .O), ("Ferison", mk .three .E .I .O),
   ("Bramantip", mk .four .A .A .I), ("Camenes", mk .four .A .E .E), ("Dimaris", mk .four .I .A .I),
   ("Fesapo", mk .four .E .A .O), ("Fresison", mk .four .E .I .O), ("Calemos", mk .four .A .E .O)]

/-- The nine forms valid only under existential import. -/
def importDependent : List String :=
  ["Barbari", "Celaront", "Cesaro", "Camestros", "Darapti", "Felapton", "Bramantip", "Fesapo", "Calemos"]

set_option maxRecDepth 100000 in
/-- **Census.** Exactly 24 of the 256 forms are valid with existential import,
exactly 15 without. -/
theorem census :
    (allForms.filter (validB true)).length = 24 ∧ (allForms.filter (validB false)).length = 15 := by
  decide

set_option maxRecDepth 100000 in
/-- The 24 valid forms are exactly the named moods, and the nine
import-dependent ones are exactly those that fail without import. -/
theorem named_valid :
    named.length = 24 ∧ ((named.map (·.2)).eraseDups).length = 24 ∧
    named.all (fun n => validB true n.2) = true ∧
    (allForms.filter (validB true)).all (fun f => (named.map (·.2)).contains f) = true ∧
    (named.filter (fun n => !validB false n.2)).map (·.1) = importDependent := by
  decide

set_option maxRecDepth 100000 in
theorem barbara_valid : Valid false (mk .one .A .A .A) :=
  (validB_iff false _).mp (by decide)

set_option maxRecDepth 100000 in
theorem darapti_needs_import : Valid true (mk .three .A .A .I) ∧ ¬ Valid false (mk .three .A .A .I) := by
  refine ⟨(validB_iff true _).mp (by decide), fun h => ?_⟩
  have := (validB_iff false _).mpr h
  exact absurd this (by decide)

set_option maxRecDepth 100000 in
/-- The undistributed middle (AAA in the second figure) is invalid even with import. -/
theorem undistributed_middle : ¬ Valid true (mk .two .A .A .A) := fun h =>
  absurd ((validB_iff true _).mpr h) (by decide)

end Scripture.Core.Logic.Syllogistic
