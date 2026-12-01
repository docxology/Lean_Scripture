/-!
# Layer 1 — OSHB Hebrew and Aramaic morphology codes (full code table)

The Open Scriptures Hebrew Bible (OSHB) tags every word of the Westminster
Leningrad Codex with a positional code such as `HVqp3ms` (Hebrew · verb · qal ·
perfect · 3rd · masculine · singular) or `HRd/Ncbsa` (preposition carrying an
implicit article `/` noun common both singular absolute).

This module implements the **complete** OSHB code table
(`morphhb/parsing/HebrewMorphologyCodes.html` at the pinned commit):

* the 27 Hebrew and the 26 Aramaic verb stems — the stem letter is
  **language-dependent** (`t` is *hithpael* in Hebrew, *hishtaphel* in Aramaic);
* all conjugation, adjective, noun, pronoun, preposition, suffix and particle
  types, person, gender, number and state;
* the placeholder `x` for unknown values (e.g. `Pdxms`, Aramaic `Nxxxa`);
* the short forms that occur in the data: `Np`, `Rd`, bare `Pf`/`Pi`, bare `T`.

Main results: `parse_print` (round trip for every language-consistent tag),
`print_injective`, and — measured by `Reports/Export.lean` over the whole
corpus — that every one of the 3,464 distinct codes in the pinned WLC parses
and prints back to itself.

Layer: **L1**.
-/

namespace Scripture.Biblical.Morphology

/-! ## Single-character codes -/

/-- A field with a one-character code that never uses the placeholder `x`. -/
class Code (α : Type) where
  enc : α → Char
  dec : Char → Option α
  dec_enc : ∀ a, dec (enc a) = some a
  enc_ne_x : ∀ a, enc a ≠ 'x'

/-- Optional field: `none` prints as the placeholder `x`. -/
def encO {α : Type} [Code α] : Option α → Char
  | none => 'x'
  | some a => Code.enc a

def decO {α : Type} [Code α] (c : Char) : Option (Option α) :=
  if c = 'x' then some none else (Code.dec c).map some

theorem decO_encO {α : Type} [Code α] (o : Option α) : decO (encO o) = some o := by
  cases o with
  | none => simp [decO, encO]
  | some a => simp [decO, encO, Code.enc_ne_x a, Code.dec_enc a]

/-- Segment separator never decodes as a field. -/
theorem decO_slash {α : Type} [Code α] (h : (Code.dec '/' : Option α) = none) :
    (decO '/' : Option (Option α)) = none := by
  simp [decO, h]

inductive Lang | hebrew | aramaic
  deriving DecidableEq, Repr

def Lang.code : Lang → Char | .hebrew => 'H' | .aramaic => 'A'
def Lang.ofCode : Char → Option Lang | 'H' => some .hebrew | 'A' => some .aramaic | _ => none

/-- The 27 Hebrew stems. -/
inductive HebStem
  | qal | niphal | piel | pual | hiphil | hophal | hithpael | polel | polal | hithpolel
  | poel | poal | palel | pulal | qalPassive | pilpel | polpal | hithpalpel | nithpael
  | pealal | pilel | hothpaal | tiphil | hishtaphel | nithpalel | nithpoel | hithpoel
  deriving DecidableEq, Repr

def HebStem.code : HebStem → Char
  | .qal => 'q' | .niphal => 'N' | .piel => 'p' | .pual => 'P' | .hiphil => 'h'
  | .hophal => 'H' | .hithpael => 't' | .polel => 'o' | .polal => 'O' | .hithpolel => 'r'
  | .poel => 'm' | .poal => 'M' | .palel => 'k' | .pulal => 'K' | .qalPassive => 'Q'
  | .pilpel => 'l' | .polpal => 'L' | .hithpalpel => 'f' | .nithpael => 'D' | .pealal => 'j'
  | .pilel => 'i' | .hothpaal => 'u' | .tiphil => 'c' | .hishtaphel => 'v'
  | .nithpalel => 'w' | .nithpoel => 'y' | .hithpoel => 'z'

def HebStem.ofCode : Char → Option HebStem
  | 'q' => some .qal | 'N' => some .niphal | 'p' => some .piel | 'P' => some .pual
  | 'h' => some .hiphil | 'H' => some .hophal | 't' => some .hithpael | 'o' => some .polel
  | 'O' => some .polal | 'r' => some .hithpolel | 'm' => some .poel | 'M' => some .poal
  | 'k' => some .palel | 'K' => some .pulal | 'Q' => some .qalPassive | 'l' => some .pilpel
  | 'L' => some .polpal | 'f' => some .hithpalpel | 'D' => some .nithpael | 'j' => some .pealal
  | 'i' => some .pilel | 'u' => some .hothpaal | 'c' => some .tiphil | 'v' => some .hishtaphel
  | 'w' => some .nithpalel | 'y' => some .nithpoel | 'z' => some .hithpoel | _ => none

/-- The 26 Aramaic stems. -/
inductive AramStem
  | peal | peil | hithpeel | pael | ithpaal | hithpaal | aphel | haphel | saphel | shaphel
  | hophal | ithpeel | hishtaphel | ishtaphel | hithaphel | polel | ithpoel | hithpolel
  | hithpalpel | hephal | tiphel | poel | palpel | ithpalpel | ithpolel | ittaphal
  deriving DecidableEq, Repr

def AramStem.code : AramStem → Char
  | .peal => 'q' | .peil => 'Q' | .hithpeel => 'u' | .pael => 'p' | .ithpaal => 'P'
  | .hithpaal => 'M' | .aphel => 'a' | .haphel => 'h' | .saphel => 's' | .shaphel => 'e'
  | .hophal => 'H' | .ithpeel => 'i' | .hishtaphel => 't' | .ishtaphel => 'v'
  | .hithaphel => 'w' | .polel => 'o' | .ithpoel => 'z' | .hithpolel => 'r'
  | .hithpalpel => 'f' | .hephal => 'b' | .tiphel => 'c' | .poel => 'm' | .palpel => 'l'
  | .ithpalpel => 'L' | .ithpolel => 'O' | .ittaphal => 'G'

def AramStem.ofCode : Char → Option AramStem
  | 'q' => some .peal | 'Q' => some .peil | 'u' => some .hithpeel | 'p' => some .pael
  | 'P' => some .ithpaal | 'M' => some .hithpaal | 'a' => some .aphel | 'h' => some .haphel
  | 's' => some .saphel | 'e' => some .shaphel | 'H' => some .hophal | 'i' => some .ithpeel
  | 't' => some .hishtaphel | 'v' => some .ishtaphel | 'w' => some .hithaphel
  | 'o' => some .polel | 'z' => some .ithpoel | 'r' => some .hithpolel | 'f' => some .hithpalpel
  | 'b' => some .hephal | 'c' => some .tiphel | 'm' => some .poel | 'l' => some .palpel
  | 'L' => some .ithpalpel | 'O' => some .ithpolel | 'G' => some .ittaphal | _ => none

/-- A stem tagged with its language. -/
inductive Stem | heb (s : HebStem) | aram (s : AramStem)
  deriving DecidableEq, Repr

def Stem.lang : Stem → Lang | .heb _ => .hebrew | .aram _ => .aramaic
def Stem.code : Stem → Char | .heb s => s.code | .aram s => s.code
def Stem.ofCode : Lang → Char → Option Stem
  | .hebrew, c => (HebStem.ofCode c).map .heb
  | .aramaic, c => (AramStem.ofCode c).map .aram

theorem Stem.ofCode_code (s : Stem) : Stem.ofCode s.lang s.code = some s := by
  cases s with
  | heb s => cases s <;> rfl
  | aram s => cases s <;> rfl

theorem HebStem.count : [HebStem.qal, .niphal, .piel, .pual, .hiphil, .hophal, .hithpael, .polel,
    .polal, .hithpolel, .poel, .poal, .palel, .pulal, .qalPassive, .pilpel, .polpal, .hithpalpel,
    .nithpael, .pealal, .pilel, .hothpaal, .tiphil, .hishtaphel, .nithpalel, .nithpoel,
    .hithpoel].length = 27 := rfl

/-- Finite conjugations. -/
inductive Conj
  | perfect | seqPerfect | imperfect | seqImperfect | cohortative | jussive | imperative
  deriving DecidableEq, Repr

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

instance : Code Person where
  enc | .first => '1' | .second => '2' | .third => '3'
  dec | '1' => some .first | '2' => some .second | '3' => some .third | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

instance : Code Gender where
  enc | .masc => 'm' | .fem => 'f' | .both => 'b' | .common => 'c'
  dec | 'm' => some .masc | 'f' => some .fem | 'b' => some .both | 'c' => some .common | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

instance : Code Number where
  enc | .sg => 's' | .pl => 'p' | .du => 'd'
  dec | 's' => some .sg | 'p' => some .pl | 'd' => some .du | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

instance : Code State where
  enc | .absolute => 'a' | .construct => 'c' | .determined => 'd'
  dec | 'a' => some .absolute | 'c' => some .construct | 'd' => some .determined | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

instance : Code NounType where
  enc | .common => 'c' | .gentilic => 'g'
  dec | 'c' => some .common | 'g' => some .gentilic | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

instance : Code AdjType where
  enc | .adjective => 'a' | .cardinal => 'c' | .gentilic => 'g' | .ordinal => 'o'
  dec | 'a' => some .adjective | 'c' => some .cardinal | 'g' => some .gentilic
      | 'o' => some .ordinal | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

instance : Code PronType where
  enc | .personal => 'p' | .demonstrative => 'd' | .indefinite => 'f' | .interrogative => 'i'
      | .relative => 'r'
  dec | 'p' => some .personal | 'd' => some .demonstrative | 'f' => some .indefinite
      | 'i' => some .interrogative | 'r' => some .relative | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

instance : Code PartType where
  enc | .affirmation => 'a' | .article => 'd' | .exhortation => 'e' | .interrogative => 'i'
      | .interjection => 'j' | .demonstrative => 'm' | .negative => 'n' | .objectMarker => 'o'
      | .relative => 'r'
  dec | 'a' => some .affirmation | 'd' => some .article | 'e' => some .exhortation
      | 'i' => some .interrogative | 'j' => some .interjection | 'm' => some .demonstrative
      | 'n' => some .negative | 'o' => some .objectMarker | 'r' => some .relative | _ => none
  dec_enc a := by cases a <;> rfl
  enc_ne_x a := by cases a <;> decide

/-! ## Abstract syntax -/

/-- One `/`-separated morpheme segment. -/
inductive Segment
  | finite (st : Stem) (c : Conj) (p : Option Person) (g : Option Gender) (n : Option Number)
  | participle (st : Stem) (passive : Bool) (g : Option Gender) (n : Option Number) (s : Option State)
  | infinitive (st : Stem) (absolute : Bool)
  | noun (t : Option NounType) (g : Option Gender) (n : Option Number) (s : Option State)
  | properName
  | adjective (t : Option AdjType) (g : Option Gender) (n : Option Number) (s : Option State)
  | pronoun (t : PronType) (p : Option Person) (g : Option Gender) (n : Option Number)
  | pronounBare (t : PronType)
  | particle (t : PartType)
  | particleBare
  | preposition (definite : Bool)
  | conjunction | adverb
  | suffixPron (p : Option Person) (g : Option Gender) (n : Option Number)
  | suffixDirHe | suffixParHe | suffixParNun
  deriving DecidableEq, Repr

/-- A complete word tag. -/
structure Morph where
  lang : Lang
  head : Segment
  rest : List Segment
  deriving DecidableEq, Repr

/-- Verb stems must belong to the tag's language. -/
def Segment.langOk (l : Lang) : Segment → Bool
  | .finite st .. | .participle st .. | .infinitive st _ => st.lang == l
  | _ => true

def Morph.WellFormed (m : Morph) : Prop := m.head.langOk m.lang ∧ ∀ s ∈ m.rest, s.langOk m.lang

def Morph.wellFormedB (m : Morph) : Bool := m.head.langOk m.lang && m.rest.all (·.langOk m.lang)

instance (m : Morph) : Decidable m.WellFormed :=
  decidable_of_iff (m.wellFormedB = true) (by simp [Morph.wellFormedB, Morph.WellFormed])

/-! ## Printer -/

open Code in
def Segment.toChars : Segment → List Char
  | .finite st c p g n => ['V', st.code, (VKind.fin c).code, encO p, encO g, encO n]
  | .participle st pas g n s =>
      ['V', st.code, (if pas then VKind.ptcPass else VKind.ptcAct).code, encO g, encO n, encO s]
  | .infinitive st ab => ['V', st.code, (if ab then VKind.infAbs else VKind.infCons).code]
  | .noun t g n s => ['N', encO t, encO g, encO n, encO s]
  | .properName => ['N', 'p']
  | .adjective t g n s => ['A', encO t, encO g, encO n, encO s]
  | .pronoun t p g n => ['P', enc t, encO p, encO g, encO n]
  | .pronounBare t => ['P', enc t]
  | .particle t => ['T', enc t]
  | .particleBare => ['T']
  | .preposition d => if d then ['R', 'd'] else ['R']
  | .conjunction => ['C']
  | .adverb => ['D']
  | .suffixPron p g n => ['S', 'p', encO p, encO g, encO n]
  | .suffixDirHe => ['S', 'd']
  | .suffixParHe => ['S', 'h']
  | .suffixParNun => ['S', 'n']

def segsToChars : List Segment → List Char
  | [] => []
  | s :: ss => '/' :: s.toChars ++ segsToChars ss

def Morph.toChars (m : Morph) : List Char := m.lang.code :: m.head.toChars ++ segsToChars m.rest

def Morph.print (m : Morph) : String := String.ofList m.toChars

/-! ## Parser -/

open Code in
/-- Parse one segment of language `l` from the front of the stream. -/
def parseSeg (l : Lang) : List Char → Option (Segment × List Char)
  | 'V' :: s :: k :: rest =>
    (Stem.ofCode l s).bind fun st => (VKind.ofCode k).bind fun vk =>
      match vk, rest with
      | .fin c, p :: g :: n :: r =>
        (decO p).bind fun p' => (decO g).bind fun g' => (decO n).bind fun n' =>
          some (.finite st c p' g' n', r)
      | .ptcAct, g :: n :: x :: r =>
        (decO g).bind fun g' => (decO n).bind fun n' => (decO x).bind fun x' =>
          some (.participle st false g' n' x', r)
      | .ptcPass, g :: n :: x :: r =>
        (decO g).bind fun g' => (decO n).bind fun n' => (decO x).bind fun x' =>
          some (.participle st true g' n' x', r)
      | .infAbs, r => some (.infinitive st true, r)
      | .infCons, r => some (.infinitive st false, r)
      | _, _ => none
  | 'N' :: t :: rest =>
    if t = 'p' then some (.properName, rest) else
    match rest with
    | g :: n :: x :: r =>
      (decO t).bind fun t' => (decO g).bind fun g' => (decO n).bind fun n' =>
        (decO x).bind fun x' => some (.noun t' g' n' x', r)
    | _ => none
  | 'A' :: t :: g :: n :: x :: rest =>
    (decO t).bind fun t' => (decO g).bind fun g' => (decO n).bind fun n' =>
      (decO x).bind fun x' => some (.adjective t' g' n' x', rest)
  | 'P' :: t :: rest =>
    (dec t).bind fun t' =>
      match rest with
      | p :: g :: n :: r =>
        match decO p, decO g, decO n with
        | some p', some g', some n' => some (.pronoun t' p' g' n', r)
        | _, _, _ => some (.pronounBare t', p :: g :: n :: r)
      | r => some (.pronounBare t', r)
  | 'T' :: t :: rest =>
    match (dec t : Option PartType) with
    | some t' => some (.particle t', rest)
    | none => some (.particleBare, t :: rest)
  | ['T'] => some (.particleBare, [])
  | 'R' :: 'd' :: rest => some (.preposition true, rest)
  | 'R' :: rest => some (.preposition false, rest)
  | 'C' :: rest => some (.conjunction, rest)
  | 'D' :: rest => some (.adverb, rest)
  | 'S' :: 'p' :: p :: g :: n :: rest =>
    (decO p).bind fun p' => (decO g).bind fun g' => (decO n).bind fun n' =>
      some (.suffixPron p' g' n', rest)
  | 'S' :: 'd' :: rest => some (.suffixDirHe, rest)
  | 'S' :: 'h' :: rest => some (.suffixParHe, rest)
  | 'S' :: 'n' :: rest => some (.suffixParNun, rest)
  | _ => none

/-- Parse `/seg/seg…` with explicit fuel (each segment consumes ≥ 1 character). -/
def parseSegs (l : Lang) : Nat → List Char → Option (List Segment)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, '/' :: cs =>
    (parseSeg l cs).bind fun (s, r) => (parseSegs l fuel r).bind fun ss => some (s :: ss)
  | _ + 1, _ :: _ => none

def parseChars : List Char → Option Morph
  | c :: cs =>
    (Lang.ofCode c).bind fun lang => (parseSeg lang cs).bind fun (h, r) =>
      (parseSegs lang r.length r).bind fun rest => some ⟨lang, h, rest⟩
  | [] => none

def parse (s : String) : Option Morph := parseChars s.toList

/-! ## Round-trip theorems -/

/-- What may follow a segment in a printed tag. -/
def SegEnd (rest : List Char) : Prop := rest = [] ∨ ∃ r, rest = '/' :: r

theorem encO_noun_ne_p (t : Option NounType) : encO t ≠ 'p' := by
  cases t with
  | none => decide
  | some t => cases t <;> decide

theorem decO_person_slash : (decO '/' : Option (Option Person)) = none := by decide
theorem dec_part_slash : (Code.dec '/' : Option PartType) = none := by decide

theorem parseSeg_toChars (l : Lang) (s : Segment) (hl : s.langOk l = true) (rest : List Char)
    (hr : SegEnd rest) : parseSeg l (s.toChars ++ rest) = some (s, rest) := by
  cases s with
  | finite st c p g n =>
    have : st.lang = l := by simpa [Segment.langOk] using hl
    subst this
    cases c <;> simp [Segment.toChars, VKind.code, parseSeg, Stem.ofCode_code, VKind.ofCode,
      decO_encO]
  | participle st pas g n x =>
    have : st.lang = l := by simpa [Segment.langOk] using hl
    subst this
    cases pas <;> simp [Segment.toChars, VKind.code, parseSeg, Stem.ofCode_code, VKind.ofCode,
      decO_encO]
  | infinitive st ab =>
    have : st.lang = l := by simpa [Segment.langOk] using hl
    subst this
    cases ab <;> simp [Segment.toChars, VKind.code, parseSeg, Stem.ofCode_code, VKind.ofCode]
  | noun t g n x => simp [Segment.toChars, parseSeg, encO_noun_ne_p, decO_encO]
  | adjective t g n x => simp [Segment.toChars, parseSeg, decO_encO]
  | pronoun t p g n => simp [Segment.toChars, parseSeg, Code.dec_enc, decO_encO]
  | pronounBare t =>
    rcases hr with rfl | ⟨r, rfl⟩
    · simp [Segment.toChars, parseSeg, Code.dec_enc]
    · cases r with
      | nil => simp [Segment.toChars, parseSeg, Code.dec_enc]
      | cons a r =>
        cases r with
        | nil => simp [Segment.toChars, parseSeg, Code.dec_enc]
        | cons b r => simp [Segment.toChars, parseSeg, Code.dec_enc, decO_person_slash]
  | particle t => simp [Segment.toChars, parseSeg, Code.dec_enc]
  | particleBare =>
    rcases hr with rfl | ⟨r, rfl⟩
    · rfl
    · simp [Segment.toChars, parseSeg, dec_part_slash]
  | preposition d =>
    cases d
    · rcases hr with rfl | ⟨r, rfl⟩ <;> rfl
    · rfl
  | suffixPron p g n => simp [Segment.toChars, parseSeg, decO_encO]
  | _ => rfl

theorem Segment.toChars_length_pos (s : Segment) : 0 < s.toChars.length := by
  cases s <;> simp [Segment.toChars] <;> split <;> simp

theorem segsToChars_end (ss : List Segment) : SegEnd (segsToChars ss) := by
  cases ss with
  | nil => exact Or.inl rfl
  | cons s ss => exact Or.inr ⟨_, rfl⟩

theorem parseSegs_segsToChars (l : Lang) (ss : List Segment) (hl : ∀ s ∈ ss, s.langOk l = true)
    (fuel : Nat) (h : (segsToChars ss).length ≤ fuel) : parseSegs l fuel (segsToChars ss) = some ss := by
  induction ss generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons s ss ih =>
    cases fuel with
    | zero => simp [segsToChars] at h
    | succ fuel =>
      have hs := Segment.toChars_length_pos s
      have h' : (segsToChars ss).length ≤ fuel := by simp [segsToChars] at h; omega
      have hl' : ∀ t ∈ ss, t.langOk l = true := fun t ht => hl t (List.mem_cons_of_mem _ ht)
      simp [segsToChars, parseSegs,
        parseSeg_toChars l s (hl s (List.mem_cons_self ..)) _ (segsToChars_end ss), ih hl' fuel h']

/-- **Round trip.** Every language-consistent tag prints to a code the parser reads back. -/
theorem parseChars_toChars (m : Morph) (hw : m.WellFormed) : parseChars m.toChars = some m := by
  obtain ⟨lang, hd, rest⟩ := m
  obtain ⟨hh, hr⟩ := hw
  cases lang <;>
  simp [Morph.toChars, Lang.code, parseChars, Lang.ofCode,
    parseSeg_toChars _ hd hh _ (segsToChars_end rest), parseSegs_segsToChars _ rest hr]

theorem parse_print (m : Morph) (hw : m.WellFormed) : parse m.print = some m := by
  simp [parse, Morph.print, parseChars_toChars m hw]

/-- Printing is injective on well-formed tags. -/
theorem print_injective {m₁ m₂ : Morph} (h₁ : m₁.WellFormed) (h₂ : m₂.WellFormed)
    (h : m₁.print = m₂.print) : m₁ = m₂ := by
  have := parse_print m₁ h₁
  rw [h, parse_print m₂ h₂] at this
  exact (Option.some.inj this).symm

/-! ## Regression: Genesis 1:1, Gen 1:5, Aramaic and placeholder forms -/

example : parse "HVqp3ms" =
    some ⟨.hebrew, .finite (.heb .qal) .perfect (some .third) (some .masc) (some .sg), []⟩ := by decide
example : parse "HRd/Ncbsa" = some ⟨.hebrew, .preposition true,
    [.noun (some .common) (some .both) (some .sg) (some .absolute)]⟩ := by decide
example : parse "HC/To" = some ⟨.hebrew, .conjunction, [.particle .objectMarker]⟩ := by decide
/-- A Hebrew polel (`o`), formerly rejected, now parses. -/
example : (parse "HVop3ms").isSome = true := by decide
/-- The same letter `t` is *hithpael* in Hebrew but *hishtaphel* in Aramaic. -/
example : parse "HVtp3ms" =
    some ⟨.hebrew, .finite (.heb .hithpael) .perfect (some .third) (some .masc) (some .sg), []⟩ ∧
    parse "AVtp3ms" =
    some ⟨.aramaic, .finite (.aram .hishtaphel) .perfect (some .third) (some .masc) (some .sg), []⟩ := by
  decide
/-- Placeholders and short forms. -/
example : parse "HPdxms" = some ⟨.hebrew, .pronoun .demonstrative none (some .masc) (some .sg), []⟩ ∧
    parse "ANxxxa" = some ⟨.aramaic, .noun none none none (some .absolute), []⟩ ∧
    parse "HPf" = some ⟨.hebrew, .pronounBare .indefinite, []⟩ := by decide

/-- A written (*ketiv*) and a read (*qere*) form are typed word-level witness
variants, never merged into one string. -/
structure KetivQere where
  ketiv : String
  qere : String
  distinct : ketiv ≠ qere

end Scripture.Biblical.Morphology
