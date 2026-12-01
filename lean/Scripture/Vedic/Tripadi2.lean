import Scripture.Vedic.Tripadi

/-!
# Layer 1 — The *tripādī*, extended: word-final sandhi, compound ṇatva, optional rules

`Scripture.Vedic.Tripadi` models nine sūtras and keeps its pipeline unchanged.
This module builds a longer pipeline on the same phoneme stream.  Rules still apply
strictly in sūtra order (8.2.1 *pūrvatrāsiddham*), and some are **optional** (*vā*,
*anyatarasyām*), so a derivation yields a *list of outputs*.

| sūtra | name | effect | kind |
|---|---|---|---|
| 8.2.30 | *coḥ kuḥ* | palatal stop → velar at pada end or before *jhal* | obligatory |
| 8.2.39 | *jhalāṃ jaśo 'nte* | pada-final stop → voiced unaspirated (*jaś*) | obligatory |
| 8.3.23 | *mo 'nusvāraḥ* | pada-final `m` → anusvāra before a consonant (*hal*) | obligatory |
| 8.3.34 | *visarjanīyasya saḥ* | visarga → `s` before a voiceless palatal/retroflex/dental stop | obligatory |
| 8.3.35 | *śarpare visarjanīyaḥ* | …but visarga stays before *khar* followed by *śar* | blocks 8.3.34, 8.3.36–37 |
| 8.3.36 | *vā śari* | before `ś ṣ s`: visarga, or `s` (then assimilated by 8.4.40–41) | optional |
| 8.3.37 | *kupvoḥ ≍ka≍pau ca* | before `k(h)`/`p(h)`: visarga, or jihvāmūlīya `ẖ` / upadhmānīya `ḫ` | optional |
| 8.4.1–2 | ṇatva | as in `Tripadi` | obligatory |
| 8.4.3 | *pūrvapadāt saṃjñāyām agaḥ* | in a name, a trigger in the prior member reaches `n` in the next, unless the prior member contains `g` | obligatory (names) |
| 8.4.40, 8.4.44 | *ścutva*, *śāt* | as in `Tripadi` | obligatory |
| 8.4.41 | *ṣṭunā ṣṭuḥ* | as in `Tripadi`, now with 8.4.42–43 | obligatory |
| 8.4.42 | *na padāntāṭ ṭor anām* | no ṣṭutva after a pada-final *ṭu*, except for `nām` | blocks 8.4.41 |
| 8.4.43 | *toḥ ṣi* | no ṣṭutva of *tu* before `ṣ` | blocks 8.4.41 |
| 8.4.45 | *yaro 'nunāsike 'nunāsiko vā* | pada-final stop before a nasal: optionally the nasal of its place | optional |
| 8.4.55 | *khari ca* | stop → voiceless unaspirated (*car*) before *khar* | obligatory |
| 8.4.56 | *vāvasāne* | in pausa, a stop optionally → *car* | optional |
| 8.4.63 | *śaś cho 'ṭi* | `ś` after a stop and before *aṭ* → optionally `ch` | optional |

Main results:

* `mem_optScan_self` — not applying an optional rule is always one of its outcomes;
* `optScan_length` — optional rules substitute segment for segment (no insertion or deletion);
* `obligatory_mem_derive` — for **every** rule list, the form produced by the obligatory
  rules alone is among the derived forms;
* `natvaC_nonsamjna` — outside names, the 8.4.3-aware ṇatva *is* the ṇatva of 8.4.1–2;
* `natvaC_padanta` — 8.4.37 still holds: the final phoneme is never retroflexed;
* `agrees_with_tripadi` — on the earlier regression inputs that end in a vowel or
  sonorant, the extended pipeline gives the earlier outputs;
* regression derivations with sūtra traces and option sets, checked by `decide`.

**What is not modelled.** Only the sūtras above, restricted to stops where the sūtra's
class is wider (8.2.30 on `ñ`; 8.2.39, 8.4.55–56 on sibilants and `h`; 8.4.45 on
semivowels, whose nasalized counterparts the alphabet lacks).  The vārttika *yaro
'nunāsike pratyaye bhāṣāyāṃ nityam* is not modelled: before a nasal *suffix* it makes
8.4.45 obligatory (classical *ṣaṇṇām*, *vāṅmaya*), so the option set below keeps the
non-nasal form as well.  Also not modelled: 8.2.36 ff. (`ś`, `j` of particular roots
→ `ṣ`), 8.2.66 ff. (`s` → *ru* → visarga; inputs carry the visarga), 8.4.4 ff. (the
lexical cases of ṇatva), 8.4.59 (anusvāra → homorganic nasal), 8.4.62 (`h` after a
stop), and saṃjñā-hood itself, which is an input flag.

Layer: **L1**.
-/

namespace Scripture.Vedic.Tripadi2

open Scripture.Vedic.Tripadi
open Place Ph

/-! ## Classes -/

/-- *hal*: consonants (not vowels, visarga, anusvāra or boundaries). -/
def isHal : Ph → Bool
  | stop .. | nasal _ | ya | ra | la | va | sib _ | ha => true
  | _ => false

/-- *jhal*: obstruents (stops, sibilants, `h`). -/
def isJhal : Ph → Bool
  | stop .. | sib _ | ha => true
  | _ => false

/-- *khar*: voiceless stops and sibilants. -/
def isKhar : Ph → Bool
  | stop _ false _ | sib _ => true
  | _ => false

/-- *śar*: sibilants. -/
def isShar : Ph → Bool
  | sib _ => true
  | _ => false

/-- *aṭ*: vowels, `h y v r`. -/
def isAt : Ph → Bool
  | vow _ | ha | ya | va | ra => true
  | _ => false

def isStop : Ph → Bool
  | stop .. => true
  | _ => false

def isNasal : Ph → Bool
  | nasal _ => true
  | _ => false

/-- *ṭu* proper: retroflex stops and `ṇ` (not `ṣ`). -/
def isTuR : Ph → Bool
  | stop murdha _ _ | nasal murdha => true
  | _ => false

/-- Drop leading boundaries. -/
def skipB : List Ph → List Ph
  | [] => []
  | x :: xs => if x.isBoundary then skipB xs else x :: xs

/-- `p` holds of the next segment, across boundaries. -/
def nextIs (p : Ph → Bool) (xs : List Ph) : Bool := ((nextSeg xs).map p).getD false

/-! ## Obligatory rules -/

/-- 8.2.30 *coḥ kuḥ*: a palatal stop at pada end or before *jhal* becomes velar. -/
def kutva : List Ph → List Ph
  | [] => []
  | x :: xs =>
    (match x with
     | stop talu vd asp => if padaEnd xs || nextIs isJhal xs then stop kantha vd asp else x
     | _ => x) :: kutva xs

/-- 8.2.39 *jhalāṃ jaśo 'nte*: a pada-final stop becomes voiced and unaspirated. -/
def jastva : List Ph → List Ph
  | [] => []
  | x :: xs =>
    (match x with
     | stop p _ _ => if padaEnd xs then stop p true false else x
     | _ => x) :: jastva xs

/-- 8.3.23 *mo 'nusvāraḥ*: a pada-final `m` before a consonant becomes anusvāra. -/
def anusvara823 : List Ph → List Ph
  | [] => []
  | x :: xs => (if x == nasal ostha && padaEnd xs && nextIs isHal xs then anusvara else x) ::
      anusvara823 xs

/-- The context of 8.3.35: the next segment is *khar* and the one after it *śar*. -/
def sharpare (xs : List Ph) : Bool :=
  match skipB xs with
  | y :: z :: _ => isKhar y && isShar z
  | _ => false

/-- 8.3.34 *visarjanīyasya saḥ*, blocked by 8.3.35 *śarpare visarjanīyaḥ*. -/
def visarga2 : List Ph → List Ph
  | [] => []
  | x :: xs => (if x == visarga && nextIs Ph.sTrigger xs && !sharpare xs then sib danta else x) ::
      visarga2 xs

/-- ṇatva with 8.4.3.  `armed`: a trigger seen with only permitted interveners since;
`g`: the current member contains `g`.  In a name (`samjna`) a compound boundary is
crossed when the prior member has no `g` (*agaḥ*; the check is switched by `agah`). -/
def natvaCAux (samjna agah : Bool) : Bool → Bool → List Ph → List Ph
  | _, _, [] => []
  | armed, g, x :: xs =>
    (if armed && x == nasal danta && !padaEnd xs then nasal murdha else x) ::
      natvaCAux samjna agah
        (x.isTrigger || (armed && (x.atKuPu || (samjna && x == cb && !(agah && g)))))
        (if x.isBoundary then false else (g || x == stop kantha true false)) xs

/-- 8.4.1–3 (8.4.37 included). -/
def natvaC (samjna : Bool) (l : List Ph) : List Ph := natvaCAux samjna true false false l

/-- Is `x :: xs` the suffix `nām` (the exception *anām* of 8.4.42)? -/
def isNam (x : Ph) (xs : List Ph) : Bool := x == nasal danta && xs.take 2 == [vow .aa, nasal ostha]

/-- 8.4.41 *ṣṭunā ṣṭuḥ* with 8.4.42 *na padāntāṭ ṭor anām* and 8.4.43 *toḥ ṣi*.
`crossed`: a pada boundary lies between the previous segment and this one. -/
def stutvaAux2 : Option Ph → Bool → List Ph → List Ph
  | _, _, [] => []
  | prev, crossed, x :: xs =>
    if x.isBoundary then x :: stutvaAux2 prev true xs
    else
      let left := match prev with
        | some p => p.isStu && !(crossed && isTuR p && !isNam x xs)
        | none => false
      let right := nextIs Ph.isStu xs && !(x.isTu && nextSeg xs == some (sib murdha))
      let x' := if (x.isS || x.isTu) && (left || right) then x.toPlace murdha else x
      x' :: stutvaAux2 (some x') false xs

def stutva2 (l : List Ph) : List Ph := stutvaAux2 none false l

/-- 8.4.55 *khari ca*: a stop before *khar* becomes voiceless and unaspirated. -/
def cartva : List Ph → List Ph
  | [] => []
  | x :: xs =>
    (match x with
     | stop p _ _ => if nextIs isKhar xs then stop p false false else x
     | _ => x) :: cartva xs

/-! ## Optional rules: a scan with an alternative per site -/

/-- The outcomes at one site: the unchanged segment first, then the alternative if any. -/
def choices (alt : Option Ph → Ph → List Ph → Option Ph) (prev : Option Ph) (x : Ph)
    (xs : List Ph) : List Ph :=
  match alt prev x xs with
  | some a => if a == x then [x] else [x, a]
  | none => [x]

/-- All combinations of choices, left to right (the left context is the chosen segment). -/
def optScan (alt : Option Ph → Ph → List Ph → Option Ph) : Option Ph → List Ph → List (List Ph)
  | _, [] => [[]]
  | prev, x :: xs =>
    (choices alt prev x xs).flatMap fun y =>
      (optScan alt (if x.isBoundary then prev else some y) xs).map (y :: ·)

/-- 8.3.36 *vā śari* and 8.3.37 *kupvoḥ ≍ka≍pau ca*, both blocked by 8.3.35. -/
def visargaAlt : Option Ph → Ph → List Ph → Option Ph
  | _, x, xs =>
    if x == visarga && !sharpare xs then
      match nextSeg xs with
      | some (sib _) => some (sib danta)
      | some (stop kantha false _) => some (other 'ẖ')
      | some (stop ostha false _) => some (other 'ḫ')
      | _ => none
    else none

/-- 8.4.45 *yaro 'nunāsike 'nunāsiko vā* (stops only). -/
def anunasikaAlt : Option Ph → Ph → List Ph → Option Ph
  | _, stop p _ _, xs => if padaEnd xs && nextIs isNasal xs then some (nasal p) else none
  | _, _, _ => none

/-- 8.4.56 *vāvasāne* (stops only): in pausa, optionally voiceless unaspirated. -/
def avasanaAlt : Option Ph → Ph → List Ph → Option Ph
  | _, stop p _ _, xs => if (skipB xs).isEmpty then some (stop p false false) else none
  | _, _, _ => none

/-- 8.4.63 *śaś cho 'ṭi*: `ś` after a stop (*jhay*) and before *aṭ*, optionally `ch`. -/
def chatvaAlt : Option Ph → Ph → List Ph → Option Ph
  | some p, sib talu, xs => if isStop p && nextIs isAt xs then some (stop talu false true) else none
  | _, _, _ => none

/-! ## Rule lists, derivations, traces -/

inductive Rule
  | ob (id : String) (f : List Ph → List Ph)
  | opt (id : String) (alt : Option Ph → Ph → List Ph → Option Ph)

def Rule.apply : Rule → List Ph → List (List Ph)
  | .ob _ f, l => [f l]
  | .opt _ a, l => optScan a none l

/-- All derived forms. -/
def derive : List Rule → List Ph → List (List Ph)
  | [], l => [l]
  | r :: rs, l => (r.apply l).flatMap (derive rs)

/-- The form produced by the obligatory rules alone. -/
def obligatory : List Rule → List Ph → List Ph
  | [], l => l
  | .ob _ f :: rs, l => obligatory rs (f l)
  | .opt _ _ :: rs, l => obligatory rs l

/-- Obligatory rules that changed the form, in order. -/
def traceOb : List Rule → List Ph → List String
  | [], _ => []
  | .ob id f :: rs, l => let l' := f l; (if l' == l then [] else [id]) ++ traceOb rs l'
  | .opt _ _ :: rs, l => traceOb rs l

/-- The extended pipeline in sūtra order (`samjna`: the compound is a name, for 8.4.3). -/
def rules2 (samjna : Bool) : List Rule :=
  [.ob "8.2.30" kutva, .ob "8.2.39" jastva, .ob "8.3.23" anusvara823, .ob "8.3.34" visarga2,
   .opt "8.3.36-37" visargaAlt, .ob "8.4.1-3" (natvaC samjna), .ob "8.4.40" scutva,
   .ob "8.4.41" stutva2, .opt "8.4.45" anunasikaAlt, .ob "8.4.55" cartva,
   .opt "8.4.56" avasanaAlt, .opt "8.4.63" chatvaAlt]

def run2 (samjna : Bool) (s : String) : String := render (obligatory (rules2 samjna) (iast s))
def fired2 (samjna : Bool) (s : String) : List String := traceOb (rules2 samjna) (iast s)
/-- All derived forms, rendered, without repetitions. -/
def outputs (samjna : Bool) (s : String) : List String :=
  ((derive (rules2 samjna) (iast s)).map render).eraseDups

/-! ## General results -/

theorem mem_choices (alt : Option Ph → Ph → List Ph → Option Ph) (prev : Option Ph) (x : Ph)
    (xs : List Ph) : x ∈ choices alt prev x xs := by
  unfold choices
  split
  · split <;> simp
  · simp

/-- Not applying an optional rule is always one of its outcomes. -/
theorem mem_optScan_self (alt : Option Ph → Ph → List Ph → Option Ph) :
    ∀ (prev : Option Ph) (l : List Ph), l ∈ optScan alt prev l
  | _, [] => by simp [optScan]
  | prev, x :: xs => by
    simp only [optScan, List.mem_flatMap, List.mem_map]
    exact ⟨x, mem_choices alt prev x xs, xs, mem_optScan_self alt _ xs, rfl⟩

/-- Optional rules substitute segment for segment. -/
theorem optScan_length (alt : Option Ph → Ph → List Ph → Option Ph) :
    ∀ (prev : Option Ph) (l : List Ph), ∀ m ∈ optScan alt prev l, m.length = l.length
  | _, [], m, h => by
    simp only [optScan, List.mem_cons, List.not_mem_nil, or_false] at h
    simp [h]
  | prev, x :: xs, m, h => by
    simp only [optScan, List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, _, m', hm', rfl⟩ := h
    simp [optScan_length alt _ xs m' hm']

/-- **The obligatory form is always derived**, for every rule list. -/
theorem obligatory_mem_derive : ∀ (rs : List Rule) (l : List Ph), obligatory rs l ∈ derive rs l
  | [], l => by simp [obligatory, derive]
  | .ob _ f :: rs, l => by
    simp only [obligatory, derive, Rule.apply, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact obligatory_mem_derive rs (f l)
  | .opt _ a :: rs, l => by
    simp only [obligatory, derive, Rule.apply, List.mem_flatMap]
    exact ⟨l, mem_optScan_self a none l, obligatory_mem_derive rs l⟩

/-- Outside names, the 8.4.3-aware scan is the ṇatva of 8.4.1–2. -/
theorem natvaC_nonsamjna (agah : Bool) :
    ∀ (a g : Bool) (l : List Ph), natvaCAux false agah a g l = natvaAux a l
  | _, _, [] => rfl
  | a, g, x :: xs => by
    simp only [natvaCAux, natvaAux, Bool.false_and, Bool.or_false, natvaC_nonsamjna agah _ _ xs]

/-- 8.4.37 survives 8.4.3: the final phoneme is never rewritten. -/
theorem natvaC_padanta (s ag : Bool) :
    ∀ (a g : Bool) (l : List Ph) (x : Ph), ∃ l', natvaCAux s ag a g (l ++ [x]) = l' ++ [x]
  | a, g, [], x => ⟨[], by simp [natvaCAux, padaEnd]⟩
  | a, g, y :: ys, x => by
    obtain ⟨l', h⟩ := natvaC_padanta s ag
      (y.isTrigger || (a && (y.atKuPu || (s && y == cb && !(ag && g)))))
      (if y.isBoundary then false else (g || y == stop kantha true false)) ys x
    exact ⟨(if a && y == nasal danta && !padaEnd (ys ++ [x]) then nasal murdha else y) :: l',
      by simp only [List.cons_append, natvaCAux, h]⟩

/-! ## Regression derivations (kernel-checked) -/

/-- Earlier regression inputs that end in a vowel or a sonorant: same outputs. -/
theorem agrees_with_tripadi :
    ["rāmāyana", "brāhmana", "brahman", "brahmanā", "pitṝnām", "arcanā", "darśana", "rathena",
      "tat ca", "rāmaḥ ca", "yajna", "praśna", "tat-ṭīkā", "iṣta"].all
      (fun s => run2 false s == run s) = true := by decide

/-- 8.2.39 then 8.4.40 then 8.4.55: `tat ca → tad ca → taj ca → tac ca`. -/
theorem tacca2 : run2 false "tat ca" = "tac ca" ∧
    fired2 false "tat ca" = ["8.2.39", "8.4.40", "8.4.55"] := by decide

/-- 8.2.30 then 8.2.39: `vāc-īśa → vāk-īśa → vāgīśa`. -/
theorem vagisa : run2 false "vāc-īśa" = "vāgīśa" ∧
    fired2 false "vāc-īśa" = ["8.2.30", "8.2.39"] := by decide

/-- 8.2.30 before *jhal* inside a word, and 8.4.40 no longer sees a palatal: `vac-ti`
(`vacti`) → `vakti`. -/
theorem vakti : run2 false "vacti" = "vakti" ∧ fired2 false "vacti" = ["8.2.30"] := by decide

/-- 8.4.56 in pausa: `vāc → vāg` (obligatory) and optionally `vāk`. -/
theorem vak_pausa : outputs false "vāc" = ["vāg", "vāk"] := by decide

/-- In pausa the earlier `saccit` is one of two forms. -/
theorem saccit2 : outputs false "sat-cit" = ["saccid", "saccit"] := by decide

/-- 8.2.39 then 8.4.55: `sat-kāra → sad-kāra → satkāra`. -/
theorem satkara : run2 false "sat-kāra" = "satkāra" ∧
    fired2 false "sat-kāra" = ["8.2.39", "8.4.55"] := by decide

/-- 8.3.23: `rāmam vande → rāmaṃ vande`, but not before a vowel. -/
theorem ramam_vande : run2 false "rāmam vande" = "rāmaṃ vande" ∧
    fired2 false "rāmam vande" = ["8.3.23"] ∧ run2 false "rāmam atra" = "rāmam atra" := by decide

/-- 8.3.36: before `ś` the visarga is kept or becomes `s`, which 8.4.40 makes `ś`. -/
theorem ramah_sete : outputs false "rāmaḥ śete" = ["rāmaḥ śete", "rāmaś śete"] := by decide

/-- 8.3.37: jihvāmūlīya before `k`, upadhmānīya before `p`. -/
theorem ramah_karoti : outputs false "rāmaḥ karoti" = ["rāmaḥ karoti", "rāmaẖ karoti"] ∧
    outputs false "rāmaḥ paṭhati" = ["rāmaḥ paṭhati", "rāmaḫ paṭhati"] := by decide

/-- 8.3.35 *śarpare visarjanīyaḥ*: before `kṣ` only the visarga. -/
theorem vasah_ksaumam : outputs false "vāsaḥ kṣaumam" = ["vāsaḥ kṣaumam"] := by decide

/-- Without 8.3.35, 8.3.37 would have offered the jihvāmūlīya. -/
theorem vasah_without_8_3_35 :
    (optScan (fun _ x xs => if x == visarga then
        match nextSeg xs with
        | some (stop kantha false _) => some (other 'ẖ')
        | _ => none
      else none) none (iast "vāsaḥ kṣaumam")).map render = ["vāsaḥ kṣaumam", "vāsaẖ kṣaumam"] := by
  decide

/-- 8.4.3 in a name: `śūrpa-nakhā → śūrpaṇakhā`; not as a non-name. -/
theorem surpanakha : run2 true "śūrpa-nakhā" = "śūrpaṇakhā" ∧
    fired2 true "śūrpa-nakhā" = ["8.4.1-3"] ∧ run2 false "śūrpa-nakhā" = "śūrpanakhā" := by decide

/-- 8.4.3 with the boundary kept explicit (6.1.85 *antādivac ca* lets the merged `ā`
close the prior member): `rāmā-yana → rāmāyaṇa`. -/
theorem ramayana_8_4_3 : run2 true "rāmā-yana" = "rāmāyaṇa" ∧
    run2 false "rāmā-yana" = "rāmāyana" := by decide

/-- *agaḥ*: `ṛc-ayana → ṛg-ayana` (8.2.30, 8.2.39), and the `g` blocks 8.4.3. -/
theorem rgayana : run2 true "ṛc-ayana" = "ṛgayana" ∧
    fired2 true "ṛc-ayana" = ["8.2.30", "8.2.39"] := by decide

/-- Without the *agaḥ* condition the form would have been `ṛgayaṇa`. -/
theorem rgayana_without_agah :
    render (natvaCAux true false false false (iast "ṛg-ayana")) = "ṛgayaṇa" := by decide

/-- 8.4.42: no ṣṭutva after a pada-final *ṭu*: `madhuliṭ tarati`. -/
theorem madhulit_tarati : run2 false "madhuliṭ tarati" = "madhuliṭ tarati" := by decide

/-- Without 8.4.42 (the 8.4.41 of `Tripadi`), the `t` would have become `ṭ`. -/
theorem madhulit_without_8_4_42 :
    stutva (iast "madhuliḍ tarati") = iast "madhuliḍ ṭarati" := by decide

/-- 8.4.42 *anām*: ṣṭutva does reach `nām`; 8.4.45 then offers the nasal: `ṣaṭ-nām`
yields `ṣaḍṇām` and `ṣaṇṇām` (the unmodelled vārttika keeps only the second). -/
theorem sannam : outputs false "ṣaṭ-nām" = ["ṣaḍṇām", "ṣaṇṇām"] := by decide

/-- 8.4.43 *toḥ ṣi*: a dental before `ṣ` stays dental: `bhavān ṣaṇḍe`, `tat ṣaṣṭham`. -/
theorem toh_si : run2 false "bhavān ṣaṇḍe" = "bhavān ṣaṇḍe" ∧
    run2 false "tat ṣaṣṭham" = "tat ṣaṣṭham" := by decide

/-- Without 8.4.43 (the 8.4.41 of `Tripadi`), `n` would have become `ṇ`. -/
theorem toh_si_without :
    stutva (iast "bhavān ṣaṇḍe") = iast "bhavāṇ ṣaṇḍe" := by decide

/-- 8.4.45: `etat murāriḥ → etad murāriḥ` or `etan murāriḥ`. -/
theorem etan_murarih : outputs false "etat murāriḥ" = ["etad murāriḥ", "etan murāriḥ"] := by
  decide

/-- 8.4.63 after 8.2.39, 8.4.40 and 8.4.55: `tat śivaḥ → tac śivaḥ` or `tac chivaḥ`. -/
theorem tac_chivah : outputs false "tat śivaḥ" = ["tac śivaḥ", "tac chivaḥ"] ∧
    fired2 false "tat śivaḥ" = ["8.2.39", "8.4.40", "8.4.55"] := by decide

/-- The sūtras modelled by `Tripadi` and this module together. -/
def sutras : List String :=
  ["6.1.158", "8.2.30", "8.2.39", "8.3.23", "8.3.34", "8.3.35", "8.3.36", "8.3.37",
   "8.4.1", "8.4.2", "8.4.3", "8.4.37", "8.4.40", "8.4.41", "8.4.42", "8.4.43", "8.4.44",
   "8.4.45", "8.4.55", "8.4.56", "8.4.63", "8.4.66"]

theorem sutras_count : sutras.length = 22 := rfl

/-- Every sūtra of the base module is still modelled. -/
theorem extends_base : Tripadi.sutras.all (sutras.contains ·) = true := by decide

end Scripture.Vedic.Tripadi2
