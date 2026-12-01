/-!
# Layer 1 — OSHB Hebrew/Aramaic morphology codes

The Open Scriptures Hebrew Bible (OSHB) tags every word with a positional code
such as `HVqp3ms` (Hebrew · Verb · qal · perfect · 3rd · masculine · singular)
or `HR/Ncfsa` (preposition prefix `/` noun common feminine singular absolute).
This module gives the code a typed abstract syntax, a printer, a parser, and a
kernel-checked round-trip theorem `parse (print m) = some m`.

Coverage: the seven major Hebrew stems (qal, niphal, piel, pual, hiphil,
hophal, hithpael); all eleven verb conjugation/form letters; nouns, adjectives,
pronouns, particles, prepositions, conjunctions, adverbs and suffixes.  Rarer
stems (polel, pilpel, …) are rejected by the parser rather than mis-tagged.

Layer: **L1**.
-/

namespace Scripture.Biblical.Morphology

/-- Source language marker. -/
inductive Lang | hebrew | aramaic
  deriving DecidableEq, Repr

/-- The seven major binyanim. -/
inductive Stem | qal | niphal | piel | pual | hiphil | hophal | hithpael
  deriving DecidableEq, Repr

/-- Finite conjugations. -/
inductive Conj
  | perfect | seqPerfect | imperfect | seqImperfect | cohortative | jussive | imperative
  deriving DecidableEq, Repr

inductive Person | first | second | third
  deriving DecidableEq, Repr

inductive Gender | masc | fem | both | common
  deriving DecidableEq, Repr

inductive Number | sg | pl | du
  deriving DecidableEq, Repr

inductive State | absolute | construct | determined
  deriving DecidableEq, Repr

inductive NounType | common | gentilic
  deriving DecidableEq, Repr

inductive AdjType | adjective | cardinal | gentilic | ordinal
  deriving DecidableEq, Repr

inductive PronType | personal | demonstrative | indefinite | interrogative | relative
  deriving DecidableEq, Repr

inductive PartType
  | affirmation | article | exhortation | interrogative | interjection | demonstrative
  | negative | objectMarker | relative
  deriving DecidableEq, Repr

/-- One `/`-separated morpheme segment. -/
inductive Segment
  | finite (st : Stem) (c : Conj) (p : Person) (g : Gender) (n : Number)
  | participle (st : Stem) (passive : Bool) (g : Gender) (n : Number) (s : State)
  | infinitive (st : Stem) (absolute : Bool)
  | noun (t : NounType) (g : Gender) (n : Number) (s : State)
  | properName
  | adjective (t : AdjType) (g : Gender) (n : Number) (s : State)
  | pronoun (t : PronType) (p : Person) (g : Gender) (n : Number)
  | particle (t : PartType)
  | preposition | conjunction | adverb
  | suffixPron (p : Person) (g : Gender) (n : Number)
  | suffixDirHe | suffixParHe | suffixParNun
  deriving DecidableEq, Repr

/-- A complete word tag. -/
structure Morph where
  lang : Lang
  head : Segment
  rest : List Segment
  deriving DecidableEq, Repr

/-! ## Single-character codes with proven inverses -/

section Codes

def Lang.code : Lang → Char | .hebrew => 'H' | .aramaic => 'A'
def Lang.ofCode : Char → Option Lang | 'H' => some .hebrew | 'A' => some .aramaic | _ => none
theorem Lang.ofCode_code (x : Lang) : Lang.ofCode x.code = some x := by cases x <;> rfl

def Stem.code : Stem → Char
  | .qal => 'q' | .niphal => 'N' | .piel => 'p' | .pual => 'P'
  | .hiphil => 'h' | .hophal => 'H' | .hithpael => 't'
def Stem.ofCode : Char → Option Stem
  | 'q' => some .qal | 'N' => some .niphal | 'p' => some .piel | 'P' => some .pual
  | 'h' => some .hiphil | 'H' => some .hophal | 't' => some .hithpael | _ => none
theorem Stem.ofCode_code (x : Stem) : Stem.ofCode x.code = some x := by cases x <;> rfl

/-- The verb-form letter: a finite conjugation, a participle or an infinitive. -/
inductive VKind | fin (c : Conj) | ptcAct | ptcPass | infAbs | infCons

def VKind.code : VKind → Char
  | .fin .perfect => 'p' | .fin .seqPerfect => 'q' | .fin .imperfect => 'i'
  | .fin .seqImperfect => 'w' | .fin .cohortative => 'h' | .fin .jussive => 'j'
  | .fin .imperative => 'v' | .ptcAct => 'r' | .ptcPass => 's'
  | .infAbs => 'a' | .infCons => 'c'
def VKind.ofCode : Char → Option VKind
  | 'p' => some (.fin .perfect) | 'q' => some (.fin .seqPerfect) | 'i' => some (.fin .imperfect)
  | 'w' => some (.fin .seqImperfect) | 'h' => some (.fin .cohortative)
  | 'j' => some (.fin .jussive) | 'v' => some (.fin .imperative)
  | 'r' => some .ptcAct | 's' => some .ptcPass | 'a' => some .infAbs | 'c' => some .infCons
  | _ => none
theorem VKind.ofCode_code (x : VKind) : VKind.ofCode x.code = some x := by
  cases x with
  | fin c => cases c <;> rfl
  | _ => rfl

def Person.code : Person → Char | .first => '1' | .second => '2' | .third => '3'
def Person.ofCode : Char → Option Person
  | '1' => some .first | '2' => some .second | '3' => some .third | _ => none
theorem Person.ofCode_code (x : Person) : Person.ofCode x.code = some x := by cases x <;> rfl

def Gender.code : Gender → Char | .masc => 'm' | .fem => 'f' | .both => 'b' | .common => 'c'
def Gender.ofCode : Char → Option Gender
  | 'm' => some .masc | 'f' => some .fem | 'b' => some .both | 'c' => some .common | _ => none
theorem Gender.ofCode_code (x : Gender) : Gender.ofCode x.code = some x := by cases x <;> rfl

def Number.code : Number → Char | .sg => 's' | .pl => 'p' | .du => 'd'
def Number.ofCode : Char → Option Number
  | 's' => some .sg | 'p' => some .pl | 'd' => some .du | _ => none
theorem Number.ofCode_code (x : Number) : Number.ofCode x.code = some x := by cases x <;> rfl

def State.code : State → Char | .absolute => 'a' | .construct => 'c' | .determined => 'd'
def State.ofCode : Char → Option State
  | 'a' => some .absolute | 'c' => some .construct | 'd' => some .determined | _ => none
theorem State.ofCode_code (x : State) : State.ofCode x.code = some x := by cases x <;> rfl

def NounType.code : NounType → Char | .common => 'c' | .gentilic => 'g'
def NounType.ofCode : Char → Option NounType
  | 'c' => some .common | 'g' => some .gentilic | _ => none
theorem NounType.ofCode_code (x : NounType) : NounType.ofCode x.code = some x := by
  cases x <;> rfl

def AdjType.code : AdjType → Char
  | .adjective => 'a' | .cardinal => 'c' | .gentilic => 'g' | .ordinal => 'o'
def AdjType.ofCode : Char → Option AdjType
  | 'a' => some .adjective | 'c' => some .cardinal | 'g' => some .gentilic
  | 'o' => some .ordinal | _ => none
theorem AdjType.ofCode_code (x : AdjType) : AdjType.ofCode x.code = some x := by
  cases x <;> rfl

def PronType.code : PronType → Char
  | .personal => 'p' | .demonstrative => 'd' | .indefinite => 'f'
  | .interrogative => 'i' | .relative => 'r'
def PronType.ofCode : Char → Option PronType
  | 'p' => some .personal | 'd' => some .demonstrative | 'f' => some .indefinite
  | 'i' => some .interrogative | 'r' => some .relative | _ => none
theorem PronType.ofCode_code (x : PronType) : PronType.ofCode x.code = some x := by
  cases x <;> rfl

def PartType.code : PartType → Char
  | .affirmation => 'a' | .article => 'd' | .exhortation => 'e' | .interrogative => 'i'
  | .interjection => 'j' | .demonstrative => 'm' | .negative => 'n'
  | .objectMarker => 'o' | .relative => 'r'
def PartType.ofCode : Char → Option PartType
  | 'a' => some .affirmation | 'd' => some .article | 'e' => some .exhortation
  | 'i' => some .interrogative | 'j' => some .interjection | 'm' => some .demonstrative
  | 'n' => some .negative | 'o' => some .objectMarker | 'r' => some .relative | _ => none
theorem PartType.ofCode_code (x : PartType) : PartType.ofCode x.code = some x := by
  cases x <;> rfl

end Codes

/-! ## Printer -/

def Segment.toChars : Segment → List Char
  | .finite st c p g n => ['V', st.code, (VKind.fin c).code, p.code, g.code, n.code]
  | .participle st pas g n s =>
      ['V', st.code, (if pas then VKind.ptcPass else VKind.ptcAct).code, g.code, n.code, s.code]
  | .infinitive st ab => ['V', st.code, (if ab then VKind.infAbs else VKind.infCons).code]
  | .noun t g n s => ['N', t.code, g.code, n.code, s.code]
  | .properName => ['N', 'p']
  | .adjective t g n s => ['A', t.code, g.code, n.code, s.code]
  | .pronoun t p g n => ['P', t.code, p.code, g.code, n.code]
  | .particle t => ['T', t.code]
  | .preposition => ['R']
  | .conjunction => ['C']
  | .adverb => ['D']
  | .suffixPron p g n => ['S', 'p', p.code, g.code, n.code]
  | .suffixDirHe => ['S', 'd']
  | .suffixParHe => ['S', 'h']
  | .suffixParNun => ['S', 'n']

def segsToChars : List Segment → List Char
  | [] => []
  | s :: ss => '/' :: s.toChars ++ segsToChars ss

def Morph.toChars (m : Morph) : List Char :=
  m.lang.code :: m.head.toChars ++ segsToChars m.rest

def Morph.print (m : Morph) : String := String.ofList m.toChars

/-! ## Parser -/

/-- Parse one segment from the front of the stream, returning the remainder. -/
def parseSeg : List Char → Option (Segment × List Char)
  | 'V' :: s :: k :: rest =>
    (Stem.ofCode s).bind fun st => (VKind.ofCode k).bind fun vk =>
      match vk, rest with
      | .fin c, p :: g :: n :: r =>
        (Person.ofCode p).bind fun p' => (Gender.ofCode g).bind fun g' =>
        (Number.ofCode n).bind fun n' => some (.finite st c p' g' n', r)
      | .ptcAct, g :: n :: x :: r =>
        (Gender.ofCode g).bind fun g' => (Number.ofCode n).bind fun n' =>
        (State.ofCode x).bind fun x' => some (.participle st false g' n' x', r)
      | .ptcPass, g :: n :: x :: r =>
        (Gender.ofCode g).bind fun g' => (Number.ofCode n).bind fun n' =>
        (State.ofCode x).bind fun x' => some (.participle st true g' n' x', r)
      | .infAbs, r => some (.infinitive st true, r)
      | .infCons, r => some (.infinitive st false, r)
      | _, _ => none
  | 'N' :: 'p' :: rest => some (.properName, rest)
  | 'N' :: t :: g :: n :: x :: rest =>
    (NounType.ofCode t).bind fun t' => (Gender.ofCode g).bind fun g' =>
    (Number.ofCode n).bind fun n' => (State.ofCode x).bind fun x' => some (.noun t' g' n' x', rest)
  | 'A' :: t :: g :: n :: x :: rest =>
    (AdjType.ofCode t).bind fun t' => (Gender.ofCode g).bind fun g' =>
    (Number.ofCode n).bind fun n' => (State.ofCode x).bind fun x' =>
    some (.adjective t' g' n' x', rest)
  | 'P' :: t :: p :: g :: n :: rest =>
    (PronType.ofCode t).bind fun t' => (Person.ofCode p).bind fun p' =>
    (Gender.ofCode g).bind fun g' => (Number.ofCode n).bind fun n' =>
    some (.pronoun t' p' g' n', rest)
  | 'T' :: t :: rest => (PartType.ofCode t).bind fun t' => some (.particle t', rest)
  | 'R' :: rest => some (.preposition, rest)
  | 'C' :: rest => some (.conjunction, rest)
  | 'D' :: rest => some (.adverb, rest)
  | 'S' :: 'p' :: p :: g :: n :: rest =>
    (Person.ofCode p).bind fun p' => (Gender.ofCode g).bind fun g' =>
    (Number.ofCode n).bind fun n' => some (.suffixPron p' g' n', rest)
  | 'S' :: 'd' :: rest => some (.suffixDirHe, rest)
  | 'S' :: 'h' :: rest => some (.suffixParHe, rest)
  | 'S' :: 'n' :: rest => some (.suffixParNun, rest)
  | _ => none

/-- Parse `/seg/seg…` with explicit fuel (each segment consumes ≥ 1 character). -/
def parseSegs : Nat → List Char → Option (List Segment)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, '/' :: cs =>
    (parseSeg cs).bind fun (s, r) => (parseSegs fuel r).bind fun ss => some (s :: ss)
  | _ + 1, _ :: _ => none

def parseChars : List Char → Option Morph
  | l :: cs =>
    (Lang.ofCode l).bind fun lang => (parseSeg cs).bind fun (h, r) =>
    (parseSegs r.length r).bind fun rest => some ⟨lang, h, rest⟩
  | [] => none

def parse (s : String) : Option Morph := parseChars s.toList

/-! ## Round-trip theorems -/

theorem parseSeg_toChars (s : Segment) (rest : List Char) :
    parseSeg (s.toChars ++ rest) = some (s, rest) := by
  cases s with
  | finite st c p g n =>
    cases c <;> simp [Segment.toChars, VKind.code, parseSeg, Stem.ofCode_code, VKind.ofCode,
      Person.ofCode_code, Gender.ofCode_code, Number.ofCode_code]
  | participle st pas g n x =>
    cases pas <;> simp [Segment.toChars, VKind.code, parseSeg, Stem.ofCode_code, VKind.ofCode,
      Gender.ofCode_code, Number.ofCode_code, State.ofCode_code]
  | infinitive st ab =>
    cases ab <;> simp [Segment.toChars, VKind.code, parseSeg, Stem.ofCode_code, VKind.ofCode]
  | noun t g n x =>
    cases t <;> simp [Segment.toChars, NounType.code, parseSeg, NounType.ofCode,
      Gender.ofCode_code, Number.ofCode_code, State.ofCode_code]
  | adjective t g n x =>
    simp [Segment.toChars, parseSeg, AdjType.ofCode_code, Gender.ofCode_code,
      Number.ofCode_code, State.ofCode_code]
  | pronoun t p g n =>
    simp [Segment.toChars, parseSeg, PronType.ofCode_code, Person.ofCode_code,
      Gender.ofCode_code, Number.ofCode_code]
  | particle t => simp [Segment.toChars, parseSeg, PartType.ofCode_code]
  | suffixPron p g n =>
    simp [Segment.toChars, parseSeg, Person.ofCode_code, Gender.ofCode_code, Number.ofCode_code]
  | _ => rfl

theorem Segment.toChars_length_pos (s : Segment) : 0 < s.toChars.length := by
  cases s <;> simp [Segment.toChars]

theorem parseSegs_segsToChars (ss : List Segment) (fuel : Nat)
    (h : (segsToChars ss).length ≤ fuel) : parseSegs fuel (segsToChars ss) = some ss := by
  induction ss generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons s ss ih =>
    cases fuel with
    | zero => simp [segsToChars] at h
    | succ fuel =>
      have hs := Segment.toChars_length_pos s
      have h' : (segsToChars ss).length ≤ fuel := by
        simp [segsToChars] at h; omega
      simp [segsToChars, parseSegs, parseSeg_toChars, ih fuel h']

/-- **Round trip.** Every typed tag prints to a code the parser reads back exactly. -/
theorem parseChars_toChars (m : Morph) : parseChars m.toChars = some m := by
  obtain ⟨lang, hd, rest⟩ := m
  cases lang <;>
  simp [Morph.toChars, Lang.code, parseChars, Lang.ofCode, parseSeg_toChars,
    parseSegs_segsToChars]

theorem parse_print (m : Morph) : parse m.print = some m := by
  simp [parse, Morph.print, parseChars_toChars]

/-- Printing is injective: distinct analyses never share a code. -/
theorem print_injective {m₁ m₂ : Morph} (h : m₁.print = m₂.print) : m₁ = m₂ := by
  have h₁ := parse_print m₁
  rw [h, parse_print] at h₁
  exact (Option.some.inj h₁).symm

/-! ## Regression: Genesis 1:1 (OSHB tags) -/

/-- בָּרָא *bārāʾ* — "he created": `HVqp3ms`. -/
example : parse "HVqp3ms" =
    some ⟨.hebrew, .finite .qal .perfect .third .masc .sg, []⟩ := by decide

/-- בְּ/רֵאשִׁית *bə-rēʾšît* — "in (the) beginning": `HR/Ncfsa`. -/
example : parse "HR/Ncfsa" =
    some ⟨.hebrew, .preposition, [.noun .common .fem .sg .absolute]⟩ := by decide

/-- אֱלֹהִים *ʾĕlōhîm*: `HNcmpa` (morphologically plural). -/
example : parse "HNcmpa" = some ⟨.hebrew, .noun .common .masc .pl .absolute, []⟩ := by decide

/-- וְ/אֵת: `HC/To` (conjunction + direct-object marker). -/
example : parse "HC/To" = some ⟨.hebrew, .conjunction, [.particle .objectMarker]⟩ := by decide

/-- הָ/אָרֶץ: `HTd/Ncbsa` (article + noun of either gender). -/
example : parse "HTd/Ncbsa" =
    some ⟨.hebrew, .particle .article, [.noun .common .both .sg .absolute]⟩ := by decide

/-- A rarer stem (polel, `o`) is rejected, not silently mis-tagged. -/
example : parse "HVop3ms" = none := by decide

/-! ## Ketiv / Qere -/

/-- A written (*ketiv*) and a read (*qere*) form are typed word-level witness
variants, never merged into one string. -/
structure KetivQere where
  ketiv : String
  qere : String
  distinct : ketiv ≠ qere

end Scripture.Biblical.Morphology
