/-!
# Layer 1 — Pāṇinian vowel sandhi as a terminating, rule-ordered rewrite system

A faithful fragment of the *Aṣṭādhyāyī*'s vowel-sandhi section (adhyāya 6.1).
Five sūtras, applied with Pāṇini's exception-before-rule (*apavāda*) priority:

| priority | sūtra | name | effect at a vowel–vowel junction `x + y` |
|---|---|---|---|
| 1 | 6.1.101 | *akaḥ savarṇe dīrghaḥ* | homorganic simple vowels fuse long (`a+ā → ā`, `i+i → ī`) |
| 2 | 6.1.88  | *vṛddhir eci* | `a/ā + e/ai/o/au → ai/au` |
| 3 | 6.1.87  | *ād guṇaḥ* | `a/ā + i/u/ṛ → e/o/ar` |
| 4 | 6.1.77  | *iko yaṇ aci* | `i/u/ṛ + dissimilar vowel → y/v/r + vowel` |
| 5 | 6.1.78  | *eco 'yavāyāvaḥ* | `e/ai/o/au + vowel → ay/āy/av/āv + vowel` |

Main results:

* `rewrite_total`: the five sūtras cover every vowel–vowel junction;
* `step_decreases`: each rewrite strictly decreases a phonological weight
  (simple vowel 2, diphthong 3) — the well-founded measure behind termination,
  established by an exhaustive kernel check of all 144 vowel junctions;
* `derive_normal`: a derivation with the canonical fuel always ends in a
  hiatus-free normal form;
* regression derivations (`devendra`, `maharṣi`, `ityapi`, `svāgatam`,
  `vidyālaya`, `kavīndra`, `devaiśvarya`, `nayanam`, `pavanam`) checked by `decide`.

The ~4,000-sūtra grammar is out of scope; this fragment is the template for
porting further sections (internal sandhi, retroflexion 8.4.x, accent).

Layer: **L1**.
-/

namespace Scripture.Vedic.Panini

/-- Phonemes: the twelve vowels, the four semivowels, and opaque other sounds. -/
inductive Ph
  | a | aa | i | ii | u | uu | r_ | rr_ | e | ai | o | au
  | ya | va | ra | la
  | c (ch : Char)
  deriving DecidableEq, Repr

def Ph.isVowel : Ph → Bool
  | .a | .aa | .i | .ii | .u | .uu | .r_ | .rr_ | .e | .ai | .o | .au => true
  | _ => false

/-- *ak* vowels grouped by place: a-class, i-class, u-class, ṛ-class. -/
def Ph.akClass : Ph → Option Nat
  | .a | .aa => some 0 | .i | .ii => some 1 | .u | .uu => some 2 | .r_ | .rr_ => some 3
  | _ => none

def Ph.isEc : Ph → Bool | .e | .ai | .o | .au => true | _ => false

/-- The long vowel of each *ak* class. -/
def longOf : Nat → Ph | 0 => .aa | 1 => .ii | 2 => .uu | _ => .rr_

/-- A sūtra: identifier and partial junction rewrite. -/
structure Sutra where
  id : String
  apply : Ph → Ph → Option (List Ph)

/-- 6.1.101 *akaḥ savarṇe dīrghaḥ*. -/
def dirgha : Sutra := ⟨"6.1.101", fun x y =>
  match x.akClass, y.akClass with
  | some p, some q => if p = q then some [longOf p] else none
  | _, _ => none⟩

/-- 6.1.88 *vṛddhir eci*. -/
def vrddhi : Sutra := ⟨"6.1.88", fun x y =>
  if x.akClass = some 0 then
    match y with
    | .e | .ai => some [.ai]
    | .o | .au => some [.au]
    | _ => none
  else none⟩

/-- 6.1.87 *ād guṇaḥ*. -/
def guna : Sutra := ⟨"6.1.87", fun x y =>
  if x.akClass = some 0 then
    match y.akClass with
    | some 1 => some [.e]
    | some 2 => some [.o]
    | some 3 => some [.a, .ra]
    | _ => none
  else none⟩

/-- 6.1.77 *iko yaṇ aci* (the vowel `y` survives). -/
def yan : Sutra := ⟨"6.1.77", fun x y =>
  if y.isVowel then
    match x.akClass with
    | some 1 => some [.ya, y]
    | some 2 => some [.va, y]
    | some 3 => some [.ra, y]
    | _ => none
  else none⟩

/-- 6.1.78 *eco 'yavāyāvaḥ*. -/
def ayadi : Sutra := ⟨"6.1.78", fun x y =>
  if y.isVowel then
    match x with
    | .e => some [.a, .ya, y]
    | .ai => some [.aa, .ya, y]
    | .o => some [.a, .va, y]
    | .au => some [.aa, .va, y]
    | _ => none
  else none⟩

/-- Priority order: exceptions (*apavāda*) before general rules (*utsarga*). -/
def sutras : List Sutra := [dirgha, vrddhi, guna, yan, ayadi]

/-- The first applicable sūtra decides the junction. -/
def applyFirst : List Sutra → Ph → Ph → Option (String × List Ph)
  | [], _, _ => none
  | s :: ss, x, y =>
    match s.apply x y with
    | some out => some (s.id, out)
    | none => applyFirst ss x y

/-- Junction rewrite (identity fallback is unreachable on vowel pairs; see `rewrite_total`). -/
def rewrite (x y : Ph) : List Ph :=
  match applyFirst sutras x y with
  | some (_, out) => out
  | none => [x, y]

/-- Which sūtra fires at a junction (for derivation traces). -/
def firing (x y : Ph) : Option String := (applyFirst sutras x y).map (·.1)

/-- **Coverage.** Some sūtra applies to every vowel–vowel junction. -/
theorem rewrite_total : ∀ x y : Ph, x.isVowel = true → y.isVowel = true →
    (applyFirst sutras x y).isSome = true := by
  intro x y hx hy
  cases x <;> cases y <;> simp_all [Ph.isVowel] <;> rfl

/-- Rewrite the leftmost hiatus (adjacent vowel pair), if any. -/
def step : List Ph → Option (List Ph)
  | x :: y :: rest =>
    if x.isVowel && y.isVowel then some (rewrite x y ++ rest)
    else (step (y :: rest)).map (x :: ·)
  | _ => none

/-- Phonological weight: simple vowels 2, diphthongs 3, everything else 0.
Every sūtra strictly lowers it, which is the termination certificate. -/
def Ph.weight : Ph → Nat
  | .e | .ai | .o | .au => 3
  | p => if p.isVowel then 2 else 0

def weight : List Ph → Nat
  | [] => 0
  | p :: ps => p.weight + weight ps

theorem weight_append (l₁ l₂ : List Ph) : weight (l₁ ++ l₂) = weight l₁ + weight l₂ := by
  induction l₁ with
  | nil => simp [weight]
  | cons p ps ih => simp [weight, ih]; omega

/-- The twelve vowels. -/
def vowels : List Ph := [.a, .aa, .i, .ii, .u, .uu, .r_, .rr_, .e, .ai, .o, .au]

theorem mem_vowels {p : Ph} (h : p.isVowel = true) : p ∈ vowels := by
  cases p <;> simp_all [Ph.isVowel, vowels]

/-- Exhaustive local check over all 144 vowel junctions. -/
theorem local_decrease_table :
    (vowels.all fun x => vowels.all fun y =>
      decide (weight (rewrite x y) < weight [x, y])) = true := by decide

theorem local_decrease {x y : Ph} (hx : x.isVowel = true) (hy : y.isVowel = true) :
    weight (rewrite x y) < weight [x, y] := by
  have h := local_decrease_table
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h x (mem_vowels hx) y (mem_vowels hy)

/-- **Termination measure.** Every rewrite step strictly decreases the weight. -/
theorem step_decreases : ∀ (l l' : List Ph), step l = some l' → weight l' < weight l
  | [], _, h => by simp [step] at h
  | [_], _, h => by simp [step] at h
  | x :: y :: rest, l', h => by
    unfold step at h
    split at h
    · next hv =>
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hv
      have := local_decrease hv.1 hv.2
      simp only [weight_append, weight] at this ⊢
      omega
    · cases hs : step (y :: rest) with
      | none => simp [hs] at h
      | some t =>
        simp only [hs, Option.map_some, Option.some.injEq] at h
        subst h
        have ih := step_decreases (y :: rest) t hs
        simp only [weight] at ih ⊢
        omega

/-- Fuelled derivation (structural, hence kernel-reducible). -/
def deriveFuel : Nat → List Ph → List Ph
  | 0, l => l
  | n + 1, l =>
    match step l with
    | some l' => deriveFuel n l'
    | none => l

/-- Canonical derivation: fuel `weight l + 1` always suffices. -/
def derive (l : List Ph) : List Ph := deriveFuel (weight l + 1) l

theorem deriveFuel_normal : ∀ (n : Nat) (l : List Ph), weight l < n → step (deriveFuel n l) = none
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, l, h => by
    simp only [deriveFuel]
    cases hs : step l with
    | none => simpa using hs
    | some l' =>
      simp only
      have := step_decreases l l' hs
      exact deriveFuel_normal n l' (by omega)

/-- **Normal form.** Every derivation ends hiatus-free. -/
theorem derive_normal (l : List Ph) : step (derive l) = none :=
  deriveFuel_normal _ l (Nat.lt_succ_self _)

/-! ## IAST interface -/

/-- Read an IAST string into phonemes (digraphs `ai`, `au` are diphthongs). -/
def ofChars : List Char → List Ph
  | 'a' :: 'i' :: cs => .ai :: ofChars cs
  | 'a' :: 'u' :: cs => .au :: ofChars cs
  | 'a' :: cs => .a :: ofChars cs
  | 'ā' :: cs => .aa :: ofChars cs
  | 'i' :: cs => .i :: ofChars cs
  | 'ī' :: cs => .ii :: ofChars cs
  | 'u' :: cs => .u :: ofChars cs
  | 'ū' :: cs => .uu :: ofChars cs
  | 'ṛ' :: cs => .r_ :: ofChars cs
  | 'ṝ' :: cs => .rr_ :: ofChars cs
  | 'e' :: cs => .e :: ofChars cs
  | 'o' :: cs => .o :: ofChars cs
  | 'y' :: cs => .ya :: ofChars cs
  | 'v' :: cs => .va :: ofChars cs
  | 'r' :: cs => .ra :: ofChars cs
  | 'l' :: cs => .la :: ofChars cs
  | ch :: cs => .c ch :: ofChars cs
  | [] => []

def Ph.toIAST : Ph → String
  | .a => "a" | .aa => "ā" | .i => "i" | .ii => "ī" | .u => "u" | .uu => "ū"
  | .r_ => "ṛ" | .rr_ => "ṝ" | .e => "e" | .ai => "ai" | .o => "o" | .au => "au"
  | .ya => "y" | .va => "v" | .ra => "r" | .la => "l" | .c ch => ch.toString

def iast (s : String) : List Ph := ofChars s.toList
def render (l : List Ph) : String := String.join (l.map Ph.toIAST)

/-- External sandhi of two words. -/
def sandhi (w₁ w₂ : String) : List Ph := derive (iast w₁ ++ iast w₂)

/-! ## Regression derivations (kernel-checked) -/

example : sandhi "deva" "indra" = iast "devendra" := by decide        -- 6.1.87 guṇa
example : sandhi "mahā" "ṛṣi" = iast "maharṣi" := by decide           -- 6.1.87 guṇa (ar)
example : sandhi "iti" "api" = iast "ityapi" := by decide             -- 6.1.77 yaṇ
example : sandhi "su" "āgatam" = iast "svāgatam" := by decide         -- 6.1.77 yaṇ
example : sandhi "vidyā" "ālaya" = iast "vidyālaya" := by decide      -- 6.1.101 dīrgha
example : sandhi "kavi" "indra" = iast "kavīndra" := by decide        -- 6.1.101 dīrgha
example : sandhi "deva" "aiśvarya" = iast "devaiśvarya" := by decide  -- 6.1.88 vṛddhi
example : sandhi "ne" "anam" = iast "nayanam" := by decide            -- 6.1.78 ayādi
example : sandhi "po" "anam" = iast "pavanam" := by decide            -- 6.1.78 ayādi

/-- Priority matters: for `i + i` the exception 6.1.101 (dīrgha) pre-empts 6.1.77 (yaṇ). -/
example : firing .i .i = some "6.1.101" := by decide
/-- For `a + e`, 6.1.88 (vṛddhi) pre-empts 6.1.87 (guṇa). -/
example : firing .a .e = some "6.1.88" := by decide

end Scripture.Vedic.Panini
