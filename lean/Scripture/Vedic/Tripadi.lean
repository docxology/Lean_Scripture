import Scripture.Vedic.Panini

/-!
# Layer 1 — The *tripādī*: retroflexion, palatal/retroflex assimilation, accent

A rule-ordered fragment of the last three quarters of the *Aṣṭādhyāyī*
(8.2–8.4, the *tripādī*), whose rules apply strictly in sūtra order
(8.2.1 *pūrvatrāsiddham*: an earlier rule does not see the output of a later one).
The rewrites operate on a phoneme stream with pada boundaries.

| order | sūtra | name | effect |
|---|---|---|---|
| 1 | 8.3.34 | *visarjanīyasya saḥ* | `ḥ → s` before a voiceless dental, retroflex or palatal stop |
| 2 | 8.4.1 | *raṣābhyāṃ no ṇaḥ samānapade* | `n → ṇ` after `r`/`ṣ` in the same pada (with the vārttika *ṛvarṇāc ca*: also after `ṛ`/`ṝ`) |
|   | 8.4.2 | *aṭkupvāṅnumvyavāye 'pi* | …even across vowels, `h y v r`, velars, labials, *āṅ* and *num* (anusvāra) |
|   | 8.4.37 | *padāntasya* | …but never a pada-final `n` |
| 3 | 8.4.40 | *stoḥ ścunā ścuḥ* | `s`/dental → `ś`/palatal in contact with `ś`/palatal |
|   | 8.4.44 | *śāt* | …except a dental after `ś` |
| 4 | 8.4.41 | *ṣṭunā ṣṭuḥ* | `s`/dental → `ṣ`/retroflex in contact with `ṣ`/retroflex |

Accent (on the syllable string, separately):

* 6.1.158 *anudāttaṃ padam ekavarjam* — a pada has one udātta, all other
  syllables anudātta;
* 8.4.66 *udāttād anudāttasya svaritaḥ* — an anudātta immediately after an
  udātta becomes svarita.

Main results:

* `natva_neutral` — ṇatva changes nothing but `n ↦ ṇ`: erasing the
  dental/retroflex nasal contrast, input and output coincide;
* `natva_untriggered` — without `r`, `ṛ`, `ṝ` or `ṣ` in the stream ṇatva is the identity;
* `natva_padanta` — the final phoneme of a stream is never rewritten (8.4.37);
* `svarita_udatta_count`, `accent_one_udatta` — 8.4.66 preserves the udātta
  count, so a pada accented by 6.1.158 keeps exactly one udātta;
* `svarita_inert` — without an udātta, 8.4.66 does nothing;
* the regression derivations below, each with its sūtra trace, checked by `decide`.

**What is not modelled.** Only the sūtras above.  In particular: 8.3.35–37
(before `ś ṣ s` and before velars/labials the visarga is kept, i.e. the
optional forms of 8.3.36–37 are not generated); 8.4.3 ff. (ṇatva across
compound members, after prefixes, the many lexical restrictions); 8.4.42–43
(no ṣṭutva after a pada-final retroflex or before `ṣ`); 8.4.63 (`ś → ch`);
the *pracaya* (ekaśruti) of 1.2.39; and accent placement itself (which syllable
is udātta is input data, as is the unaccentedness of a main-clause verb, 8.1.28).
Each contact rule makes one left-to-right pass.  Inputs are IAST strings: a
stop followed by `h` is read as an aspirate; `ai`, `au` are diphthongs; a space
is a pada boundary and `-` a compound-member boundary (rendered without a space).

Layer: **L1**.
-/

namespace Scripture.Vedic.Tripadi

/-- Places of articulation (*sthāna*). -/
inductive Place
  | kantha  -- velar (ku)
  | talu    -- palatal (cu)
  | murdha  -- retroflex (ṭu)
  | danta   -- dental (tu)
  | ostha   -- labial (pu)
  deriving DecidableEq, Repr

inductive Vow
  | a | aa | i | ii | u | uu | r | rr | l | e | ai | o | au
  deriving DecidableEq, Repr

/-- Phonemes, with pada (`sp`) and compound-member (`cb`) boundaries. -/
inductive Ph
  | vow (v : Vow)
  | stop (p : Place) (voiced aspirated : Bool)
  | nasal (p : Place)
  | ya | ra | la | va
  | sib (p : Place)       -- ś = talu, ṣ = murdha, s = danta
  | ha | visarga | anusvara
  | sp | cb
  | other (c : Char)
  deriving DecidableEq, Repr

open Place Ph

/-! ## IAST interface -/

def single : Char → Ph
  | 'a' => vow .a | 'ā' => vow .aa | 'i' => vow .i | 'ī' => vow .ii
  | 'u' => vow .u | 'ū' => vow .uu | 'ṛ' => vow .r | 'ṝ' => vow .rr
  | 'ḷ' => vow .l | 'e' => vow .e | 'o' => vow .o
  | 'k' => stop kantha false false | 'g' => stop kantha true false
  | 'c' => stop talu false false   | 'j' => stop talu true false
  | 'ṭ' => stop murdha false false | 'ḍ' => stop murdha true false
  | 't' => stop danta false false  | 'd' => stop danta true false
  | 'p' => stop ostha false false  | 'b' => stop ostha true false
  | 'ṅ' => nasal kantha | 'ñ' => nasal talu | 'ṇ' => nasal murdha
  | 'n' => nasal danta  | 'm' => nasal ostha
  | 'y' => ya | 'r' => ra | 'l' => la | 'v' => va
  | 'ś' => sib talu | 'ṣ' => sib murdha | 's' => sib danta
  | 'h' => ha | 'ḥ' => visarga | 'ṃ' => anusvara
  | ' ' => sp | '-' => cb
  | c => other c

/-- Read IAST characters (aspirates and diphthongs are digraphs). -/
def parse : List Char → List Ph
  | 'a' :: 'i' :: cs => vow .ai :: parse cs
  | 'a' :: 'u' :: cs => vow .au :: parse cs
  | 'k' :: 'h' :: cs => stop kantha false true :: parse cs
  | 'g' :: 'h' :: cs => stop kantha true true :: parse cs
  | 'c' :: 'h' :: cs => stop talu false true :: parse cs
  | 'j' :: 'h' :: cs => stop talu true true :: parse cs
  | 'ṭ' :: 'h' :: cs => stop murdha false true :: parse cs
  | 'ḍ' :: 'h' :: cs => stop murdha true true :: parse cs
  | 't' :: 'h' :: cs => stop danta false true :: parse cs
  | 'd' :: 'h' :: cs => stop danta true true :: parse cs
  | 'p' :: 'h' :: cs => stop ostha false true :: parse cs
  | 'b' :: 'h' :: cs => stop ostha true true :: parse cs
  | c :: cs => single c :: parse cs
  | [] => []

def iast (s : String) : List Ph := parse s.toList

def Vow.chars : Vow → List Char
  | .a => ['a'] | .aa => ['ā'] | .i => ['i'] | .ii => ['ī'] | .u => ['u'] | .uu => ['ū']
  | .r => ['ṛ'] | .rr => ['ṝ'] | .l => ['ḷ'] | .e => ['e'] | .ai => ['a', 'i']
  | .o => ['o'] | .au => ['a', 'u']

def stopChar : Place → Bool → Char
  | kantha, false => 'k' | kantha, true => 'g' | talu, false => 'c' | talu, true => 'j'
  | murdha, false => 'ṭ' | murdha, true => 'ḍ' | danta, false => 't' | danta, true => 'd'
  | ostha, false => 'p' | ostha, true => 'b'

def Ph.chars : Ph → List Char
  | vow q => q.chars
  | stop p vd asp => stopChar p vd :: (if asp then ['h'] else [])
  | nasal kantha => ['ṅ'] | nasal talu => ['ñ'] | nasal murdha => ['ṇ']
  | nasal danta => ['n'] | nasal ostha => ['m']
  | ya => ['y'] | ra => ['r'] | la => ['l'] | va => ['v']
  | sib talu => ['ś'] | sib murdha => ['ṣ'] | sib _ => ['s']
  | ha => ['h'] | visarga => ['ḥ'] | anusvara => ['ṃ']
  | sp => [' '] | cb => [] | other c => [c]

def render (l : List Ph) : String := String.ofList (l.flatMap Ph.chars)

/-- Bridge from the vowel-sandhi module: re-read its output in this alphabet. -/
def ofPanini (l : List Panini.Ph) : List Ph := parse (l.flatMap fun p => (Panini.Ph.toIAST p).toList)

/-! ## Classes (pratyāhāras) -/

def Ph.isBoundary : Ph → Bool | sp | cb => true | _ => false

/-- Triggers of ṇatva: `r`, `ṣ` (8.4.1) and `ṛ`, `ṝ` (vārttika *ṛvarṇāc ca*). -/
def Ph.isTrigger : Ph → Bool
  | ra | sib murdha | vow .r | vow .rr => true
  | _ => false

/-- Permitted interveners of 8.4.2: *aṭ* (vowels, `h y v r`), *ku*, *pu*, *āṅ* (a vowel), *num* (anusvāra). -/
def Ph.atKuPu : Ph → Bool
  | vow _ | ha | ya | va | ra => true
  | stop kantha _ _ | nasal kantha => true
  | stop ostha _ _ | nasal ostha => true
  | anusvara => true
  | _ => false

def Ph.isS : Ph → Bool | sib danta => true | _ => false
/-- *tu*: the dental stops and nasal. -/
def Ph.isTu : Ph → Bool | stop danta _ _ | nasal danta => true | _ => false
/-- `ś` and *cu*. -/
def Ph.isScu : Ph → Bool | sib talu | stop talu _ _ | nasal talu => true | _ => false
/-- `ṣ` and *ṭu*. -/
def Ph.isStu : Ph → Bool | sib murdha | stop murdha _ _ | nasal murdha => true | _ => false

/-- Move `s`/*tu* to place `q`, keeping voice and aspiration (*yathāsaṅkhya*). -/
def Ph.toPlace (q : Place) : Ph → Ph
  | sib danta => sib q
  | stop danta vd asp => stop q vd asp
  | nasal danta => nasal q
  | x => x

/-- The next segment, looking across boundaries (*saṃhitā*). -/
def nextSeg : List Ph → Option Ph
  | [] => none
  | x :: xs => if x.isBoundary then nextSeg xs else some x

/-! ## 8.3.34 *visarjanīyasya saḥ* -/

/-- Voiceless palatal, retroflex or dental stop (the part of *khar* where 8.3.34 is not
pre-empted by 8.3.35–37). -/
def Ph.sTrigger : Ph → Bool
  | stop talu false _ | stop murdha false _ | stop danta false _ => true
  | _ => false

def visarga8334 : List Ph → List Ph
  | [] => []
  | x :: xs =>
    (if x == visarga && ((nextSeg xs).map Ph.sTrigger).getD false then sib danta else x) ::
      visarga8334 xs

/-! ## 8.4.1–2, 8.4.37 ṇatva -/

/-- Is the next phoneme a pada end? -/
def padaEnd : List Ph → Bool
  | [] => true
  | x :: _ => x.isBoundary

/-- ṇatva scan.  `armed` records a trigger seen with only 8.4.2 interveners since. -/
def natvaAux : Bool → List Ph → List Ph
  | _, [] => []
  | armed, x :: xs =>
    (if armed && x == nasal danta && !padaEnd xs then nasal murdha else x) ::
      natvaAux (x.isTrigger || (armed && x.atKuPu)) xs

def natva (l : List Ph) : List Ph := natvaAux false l

/-! ## 8.4.40–41, 8.4.44 contact assimilation -/

/-- One left-to-right pass: an `s`/*tu* in contact (left: the already-rewritten
previous segment; right: the next segment) with a `trig` sound moves to place `q`,
unless `block prev x`. -/
def contactAux (trig : Ph → Bool) (block : Ph → Ph → Bool) (q : Place) :
    Option Ph → List Ph → List Ph
  | _, [] => []
  | prev, x :: xs =>
    let left := match prev with
      | some p => trig p && !block p x
      | none => false
    let right := ((nextSeg xs).map trig).getD false
    let x' := if (x.isS || x.isTu) && (left || right) then x.toPlace q else x
    x' :: contactAux trig block q (if x.isBoundary then prev else some x') xs

/-- 8.4.40 *stoḥ ścunā ścuḥ*, with 8.4.44 *śāt* (no *tu* → *cu* after `ś`). -/
def scutva : List Ph → List Ph :=
  contactAux Ph.isScu (fun p x => p == sib talu && x.isTu) talu none

/-- 8.4.41 *ṣṭunā ṣṭuḥ*. -/
def stutva : List Ph → List Ph := contactAux Ph.isStu (fun _ _ => false) murdha none

/-! ## Rule-ordered pipeline with trace -/

/-- The modelled tripādī rules in sūtra order. -/
def rules : List (String × (List Ph → List Ph)) :=
  [("8.3.34", visarga8334), ("8.4.1-2", natva), ("8.4.40", scutva), ("8.4.41", stutva)]

/-- Apply rules in order; record which ones changed the form. -/
def runTrace : List (String × (List Ph → List Ph)) → List Ph → List Ph × List String
  | [], l => (l, [])
  | (id, f) :: rs, l =>
    let l' := f l
    let res := runTrace rs l'
    (res.1, if l' == l then res.2 else id :: res.2)

def tripadi (l : List Ph) : List Ph := (runTrace rules l).1
def fired (l : List Ph) : List String := (runTrace rules l).2

/-- Derive an IAST form. -/
def run (s : String) : String := render (tripadi (iast s))

/-! ## General properties of ṇatva -/

/-- Neutralize the dental/retroflex nasal contrast. -/
def neutral : Ph → Ph
  | nasal murdha => nasal danta
  | x => x

/-- ṇatva rewrites nothing but `n ↦ ṇ`. -/
theorem natva_neutral : ∀ (a : Bool) (l : List Ph), (natvaAux a l).map neutral = l.map neutral
  | _, [] => rfl
  | a, x :: xs => by
    simp only [natvaAux, List.map_cons, natva_neutral _ xs, List.cons.injEq, and_true]
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
      rw [hc.1.2]; rfl
    · rfl

theorem natva_length (a : Bool) (l : List Ph) : (natvaAux a l).length = l.length := by
  have := congrArg List.length (natva_neutral a l)
  simpa using this

/-- Without a trigger (`r`, `ṛ`, `ṝ`, `ṣ`), ṇatva is the identity. -/
theorem natva_untriggered : ∀ (l : List Ph), (∀ x ∈ l, x.isTrigger = false) → natva l = l
  | [], _ => rfl
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have ih := natva_untriggered xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [natva, natvaAux, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hx,
      Bool.or_self] at ih ⊢
    rw [ih]

/-- **8.4.37 *padāntasya*.** The final phoneme of a stream is never rewritten. -/
theorem natva_padanta : ∀ (a : Bool) (l : List Ph) (x : Ph),
    ∃ l', natvaAux a (l ++ [x]) = l' ++ [x]
  | a, [], x => ⟨[], by simp [natvaAux, padaEnd]⟩
  | a, y :: ys, x => by
    obtain ⟨l', h⟩ := natva_padanta (y.isTrigger || (a && y.atKuPu)) ys x
    exact ⟨(if a && y == nasal danta && !padaEnd (ys ++ [x]) then nasal murdha else y) :: l',
      by simp only [List.cons_append, natvaAux, h]⟩

/-! ## Accent: 6.1.158 and 8.4.66 -/

inductive Svara
  | udatta | anudatta | svarita
  deriving DecidableEq, Repr

/-- 6.1.158 *anudāttaṃ padam ekavarjam*: `n` syllables, udātta at `k` (`none`: an
unaccented pada, e.g. a main-clause finite verb by 8.1.28 — supplied as input). -/
def ekavarjam (n : Nat) (k : Option Nat) : List Svara :=
  (List.range n).map fun i => if k = some i then .udatta else .anudatta

/-- 8.4.66 scan: `prevUdatta` records whether the previous syllable was udātta. -/
def svaritaAux : Bool → List Svara → List Svara
  | _, [] => []
  | p, x :: xs => (if p && x == .anudatta then .svarita else x) :: svaritaAux (x == .udatta) xs

/-- 8.4.66 *udāttād anudāttasya svaritaḥ*. -/
def svarita (l : List Svara) : List Svara := svaritaAux false l

/-- Accent a sentence in *saṃhitā*: 6.1.158 per pada, then 8.4.66 across the whole string. -/
def accentSentence (padas : List (Nat × Option Nat)) : List Svara :=
  svarita (padas.flatMap fun p => ekavarjam p.1 p.2)

theorem svarita_udatta_count : ∀ (p : Bool) (l : List Svara),
    (svaritaAux p l).count .udatta = l.count .udatta
  | _, [] => rfl
  | p, x :: xs => by
    simp only [svaritaAux, List.count_cons, svarita_udatta_count _ xs]
    split
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rw [hc.2]; rfl
    · rfl

/-- Without an udātta, 8.4.66 does nothing. -/
theorem svarita_inert : ∀ (l : List Svara), Svara.udatta ∉ l → svaritaAux false l = l
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x ≠ .udatta := fun e => h (e ▸ List.mem_cons_self ..)
    have ih := svarita_inert xs (fun m => h (List.mem_cons_of_mem _ m))
    have : (x == Svara.udatta) = false := by simpa using hx
    simp only [svaritaAux, Bool.false_and, Bool.false_eq_true, ↓reduceIte, this, ih]

theorem ekavarjam_count_ge (n k : Nat) (h : n ≤ k) : (ekavarjam n (some k)).count .udatta = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ekavarjam, List.range_succ, List.map_append, List.count_append] at ih ⊢
    rw [ih (by omega)]
    simp only [List.map_cons, List.map_nil, Option.some.injEq]
    have : k ≠ n := by omega
    simp [this]

theorem ekavarjam_count (n k : Nat) (h : k < n) : (ekavarjam n (some k)).count .udatta = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ekavarjam, List.range_succ, List.map_append, List.count_append] at ih ⊢
    by_cases hk : k = n
    · subst hk
      have h0 := ekavarjam_count_ge k k (Nat.le_refl _)
      simp only [ekavarjam] at h0
      rw [h0]; simp
    · rw [ih (by omega)]
      simp [hk]

/-- A pada accented by 6.1.158 and then 8.4.66 keeps exactly one udātta. -/
theorem accent_one_udatta (n k : Nat) (h : k < n) :
    (svarita (ekavarjam n (some k))).count .udatta = 1 := by
  rw [svarita, svarita_udatta_count, ekavarjam_count n k h]

/-! ## Regression derivations (kernel-checked, with sūtra traces) -/

/-- ṇatva across vowels and a labial (`rāma-ayana`: Pāṇini licenses the compound case
by 8.4.3; the string is given here as one unit, so 8.4.1–2 compute it). -/
theorem ramayana : tripadi (iast "rāmāyana") = iast "rāmāyaṇa" ∧
    fired (iast "rāmāyana") = ["8.4.1-2"] := by decide

/-- Vowel sandhi (6.1.87, previous module) feeds ṇatva: `rāma + ina → rāmena → rāmeṇa`. -/
theorem ramena : tripadi (ofPanini (Panini.sandhi "rāma" "ina")) = iast "rāmeṇa" := by decide

/-- `h` (aṭ) and `m` (pu) intervene. -/
theorem brahmana : tripadi (iast "brāhmana") = iast "brāhmaṇa" := by decide

/-- 8.4.37: the pada-final `n` of `brahman` stays; the instrumental takes `ṇ`. -/
theorem brahman_padanta : tripadi (iast "brahman") = iast "brahman" ∧
    tripadi (iast "brahmanā") = iast "brahmaṇā" := by decide

/-- The vārttika *ṛvarṇāc ca*: `ṝ` triggers. -/
theorem pitrnam : tripadi (iast "pitṝnām") = iast "pitṝṇām" := by decide

/-- Blocking (8.4.2 lists no palatal, no `ś`, no dental): `c`, `ś`, `th` intervene. -/
theorem natva_blocked : tripadi (iast "arcanā") = iast "arcanā" ∧
    tripadi (iast "darśana") = iast "darśana" ∧
    tripadi (iast "rathena") = iast "rathena" ∧
    fired (iast "rathena") = [] := by decide

/-- 8.4.40 across a word boundary: `tat ca → tac ca` (written *tacca*). -/
theorem tacca : run "tat ca" = "tac ca" := by decide

/-- 8.4.40 in a compound: `sat-cit → saccit`. -/
theorem saccit : run "sat-cit" = "saccit" := by decide

/-- 8.3.34 feeds 8.4.40: `rāmaḥ ca → rāmas ca → rāmaś ca`. -/
theorem ramas_ca : run "rāmaḥ ca" = "rāmaś ca" ∧ fired (iast "rāmaḥ ca") = ["8.3.34", "8.4.40"] := by
  decide

/-- 8.4.40 with a left trigger: `yaj + na → yajña`. -/
theorem yajna : run "yajna" = "yajña" := by decide

/-- 8.4.44 *śāt* blocks 8.4.40 after `ś` (and `ś` blocks ṇatva): `praśna` is unchanged. -/
theorem prasna : run "praśna" = "praśna" ∧ fired (iast "praśna") = [] := by decide

/-- Without 8.4.44 the dental would have become palatal. -/
theorem prasna_without_8_4_44 :
    contactAux Ph.isScu (fun _ _ => false) talu none (iast "praśna") = iast "praśña" := by decide

/-- 8.4.41 in a compound: `tat-ṭīkā → taṭṭīkā`. -/
theorem tattika : run "tat-ṭīkā" = "taṭṭīkā" ∧ fired (iast "tat-ṭīkā") = ["8.4.41"] := by decide

/-- 8.4.41 with a left trigger: `iṣ + ta → iṣṭa`. -/
theorem ista : run "iṣta" = "iṣṭa" := by decide

/-- 6.1.158 + 8.4.66 (Ṛgveda 1.1.1 *agním īḷe*): `a` anudātta, `gní` udātta, the
following `ī` of the unaccented verb svarita, `ḷe` anudātta. -/
theorem agnim_ile : accentSentence [(2, some 1), (2, none)] =
    [.anudatta, .udatta, .svarita, .anudatta] := by decide

/-- The modelled sūtras, in order of application. -/
def sutras : List String :=
  ["6.1.158", "8.3.34", "8.4.1", "8.4.2", "8.4.37", "8.4.40", "8.4.41", "8.4.44", "8.4.66"]

theorem sutras_count : sutras.length = 9 := rfl

end Scripture.Vedic.Tripadi
