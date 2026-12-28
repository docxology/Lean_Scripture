import Scripture.Audit.Check
import Std.Data.HashMap

/-!
# Reports — domain data computed by the formal definitions

Every figure in the manuscript's statistics section is drawn from this
export, which *evaluates the same Lean definitions the theorems are about*
(compiled evaluation via `#eval`; the theorems themselves are kernel-checked).
`scripts/stats.py` captures the block between `EXPORT-BEGIN` and `EXPORT-END`
into `data/stats/domain.jsonl`.

Contents:

* `readings` — full and perturbed least models for the comparative readings,
* `psalms` — `psalmMTtoLXX n` for MT psalms 1–150;
* `yijing` — every hexagram with its trigrams, complement, reversal and the
  first two nuclear iterates;
* `sandhi` — all 144 vowel junctions: firing sūtra, output and weight drop;
* `af_census` — all 512 attack relations on three arguments (self-attacks
  included): number of stable and of CF2 extensions, and whether a rank
  certificate exists;
* `syadvada` — all 81 pairs of three-valued valuations over two standpoints with
  the *bhaṅga*s of both conjuncts and of the conjunction;
* `logic_profile` — validity of ten classical inference forms in CL, K3, LP,
  FDE and FDEₑ, decided by exhausting the valuations of `p`, `q`;
* `isnad` — the chains of the ḥadīth of intentions;
* `menger` — the exact Menger certificates (disjoint chains = cut size);
* `faraid` — the named inheritance cases distributed by `Islamic.Faraid`;
* `syllogistic` — all 256 mood–figure forms, valid with and without existential import;
* `hetucakra` — Dignāga's nine cells with their verdicts;
* `easter` — Gregorian and Julian Easter for 1583–4099 (`Christian.Computus`);
* `hebrew_years` — weekday of Rosh Hashanah and year length for AM 5001–6000 (`Judaic.Calendar`);
* `hebrew_month_patterns` — the month-length pattern of each Hebrew year length (`Core.Calendar.HebrewMonths`);
* `hijri_variants` — the tabular Hijri scheme variants with their leap-year residues (`Islamic.HijriSchemes`);
* `oshb_coverage` — the verified OSHB parser run over every distinct morphology
  code of the committed `oshb` shard (parse, print, well-formedness).
-/

open Lean
open Scripture.Biblical.Versification
open Scripture.Chinese.Yijing
open Scripture.Core.Logic.Argumentation
open Scripture.Core.Logic.FDE

namespace Scripture.Reports

/-! ## Argumentation census -/

def attOf (bits : Nat) : AF 3 := fun a b => bits.testBit (3 * a.val + b.val)

def ext3 (k : Nat) : Ext 3 := fun i => k.testBit i.val

def stableCount (att : AF 3) : Nat :=
  ((List.range 8).filter fun k => stableB att (ext3 k)).length

def perms3 : List (Fin 3 → Nat) :=
  [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]].map
    fun r => fun i => r.getD i.val 0

def rankCertified (att : AF 3) : Bool :=
  perms3.any fun rank => (List.finRange 3).all fun a => (List.finRange 3).all fun b =>
    !att a b || decide (rank a < rank b)

def afCensus : Json :=
  toJson <| (List.range 512).map fun bits =>
    let att := attOf bits
    Json.mkObj [("relation", toJson bits), ("attacks", toJson ((List.range 9).filter (bits.testBit ·)).length),
      ("stable", toJson (stableCount att)), ("cf2", toJson (Scripture.Core.Logic.CF2.cf2 att).length),
      ("acyclic", toJson (rankCertified att))]

/-! ## Logic profile -/

def p : Fm := .atom 0
def q : Fm := .atom 1

/-- Ten inference forms over `p`, `q`: name, premises, conclusion. -/
def laws : List (String × List Fm × Fm) :=
  [("Explosion", [.conj p (.neg p)], q),
   ("Excluded middle", [], .disj p (.neg p)),
   ("Non-contradiction", [], .neg (.conj p (.neg p))),
   ("Disjunctive syllogism", [.disj p q, .neg p], q),
   ("Modus ponens (material)", [p, Fm.imp p q], q),
   ("Modus tollens (material)", [Fm.imp p q, .neg q], .neg p),
   ("Contraposition", [Fm.imp p q], Fm.imp (.neg q) (.neg p)),
   ("Double negation", [.neg (.neg p)], p),
   ("Addition", [p], .disj p q),
   ("Simplification", [.conj p q], p)]

def corners : List V4 := [t, f, b, n]

/-- Valid in the sub-matrix of allowed values (designation = told true). -/
def valid4 (allowed : V4 → Bool) (prem : List Fm) (concl : Fm) : Bool :=
  (corners.filter allowed).all fun x => (corners.filter allowed).all fun y =>
    let v := val2 x y
    !(prem.all fun g => (eval v g).designated) || (eval v concl).designated

def values5 : List V5 := e :: corners.map some

def valid5 (prem : List Fm) (concl : Fm) : Bool :=
  values5.all fun x => values5.all fun y =>
    let v : Nat → V5 := fun i => if i = 0 then x else y
    !(prem.all fun g => V5.designated (eval5 v g)) || V5.designated (eval5 v concl)

def logicProfile : Json :=
  toJson <| laws.map fun (name, prem, concl) =>
    Json.mkObj [("law", toJson name),
      ("CL", toJson (valid4 (fun x => x.nonGlut && x.nonGap) prem concl)),
      ("K3", toJson (valid4 V4.nonGlut prem concl)),
      ("LP", toJson (valid4 V4.nonGap prem concl)),
      ("FDE", toJson (valid4 (fun _ => true) prem concl)),
      ("FDEe", toJson (valid5 prem concl))]

/-! ## Syādvāda compositionality -/

open Scripture.Core.Logic.Syadvada in
def valuations2 : List (Fin 2 → V3) :=
  let vs := [V3.t, V3.f, V3.u]
  vs.flatMap fun a => vs.map fun c => fun i => if i.val = 0 then a else c

open Scripture.Core.Logic.Syadvada in
def bhangaName (o : Option Saptabhangi) : String :=
  match o with
  | some .asti => "asti" | some .nasti => "nasti" | some .astiNasti => "asti-nasti"
  | some .avaktavya => "avaktavya" | some .astiAvaktavya => "asti-avaktavya"
  | some .nastiAvaktavya => "nasti-avaktavya" | some .allThree => "all-three" | none => "none"

open Scripture.Core.Logic.Syadvada in
def syadvadaPairs : Json :=
  toJson <| valuations2.flatMap fun pv => valuations2.map fun qv =>
    Json.mkObj [("p", toJson (bhangaName (bhanga two pv))),
      ("q", toJson (bhangaName (bhanga two qv))),
      ("conj", toJson (bhangaName (bhanga two fun i => (pv i).conj (qv i))))]

/-! ## Sandhi junctions -/

open Scripture.Vedic.Panini in
def sandhiTable : Json :=
  toJson <| vowels.flatMap fun x => vowels.map fun y =>
    Json.mkObj [("left", toJson x.toIAST), ("right", toJson y.toIAST),
      ("sutra", toJson ((firing x y).getD "none")),
      ("output", toJson (render (rewrite x y))),
      ("drop", toJson (weight [x, y] - weight (rewrite x y)))]

/-! ## Hexagrams -/

def lines (h : Hex) : List Nat := (List.range 6).map fun k => if line h k then 1 else 0

def yijingTable : Json :=
  toJson <| (List.finRange 64).map fun h =>
    Json.mkObj [("hex", toJson h.val), ("lines", toJson (lines h)),
      ("lower", toJson (lower h).val), ("upper", toJson (upper h).val),
      ("complement", toJson (complement h).val), ("reverse", toJson (reverse h).val),
      ("nuclear", toJson (nuclear h).val), ("nuclear2", toJson (nuclear (nuclear h)).val)]

/-! ## Psalms and isnād -/

def psalmTable : Json :=
  toJson <| (List.range 150).map fun i =>
    Json.mkObj [("mt", toJson (i + 1)), ("lxx", toJson (psalmMTtoLXX (i + 1)))]

/-! ## Exact Menger certificates -/

open Scripture.Core.Provenance.Menger in
def certJson {n : Nat} {E : List (Nat × Nat)} {s t : Nat} (name : String) (c : ExactCert n E s t) : Json :=
  Json.mkObj [("graph", toJson name), ("vertices", toJson n), ("edges", toJson E.length),
    ("disjoint_chains", toJson c.family.length), ("cut", toJson c.cut)]

open Scripture.Core.Provenance.Menger in
def mengerTable : Json :=
  toJson [certJson "intentions" intentionsCert, certJson "aziz" azizCert]

/-! ## OSHB morphology coverage (reads the committed shard's code table) -/

open Scripture.Biblical.Morphology in
/-- Language and constructor name of the verbal stem of a segment, if any. -/
def segStem : Segment → Option (String × String)
  | .finite st .. | .participle st .. | .infinitive st .. =>
    let last (s : String) := (s.splitOn ".").getLast!
    match st with
    | .heb s => some ("hebrew", last (reprStr s))
    | .aram s => some ("aramaic", last (reprStr s))
  | _ => none

open Scripture.Biblical.Morphology in
def oshbCoverage (path : System.FilePath) : IO Json := do
  let txt ← IO.FS.readFile path
  let mut codes := 0; let mut toks := 0; let mut okC := 0; let mut okT := 0
  let mut heb := 0; let mut arc := 0
  let mut stems : Std.HashMap (String × String) Nat := {}
  for line in txt.splitOn "\n" do
    match line.splitOn "\t" with
    | [c, k] =>
      let k := k.toNat!
      codes := codes + 1; toks := toks + k
      if c.startsWith "H" then heb := heb + 1 else if c.startsWith "A" then arc := arc + 1
      match parse c with
      | some m =>
        if m.print == c && decide m.WellFormed then okC := okC + 1; okT := okT + k
        for seg in m.head :: m.rest do
          if let some key := segStem seg then stems := stems.insert key (stems.getD key 0 + k)
      | none => pure ()
    | _ => pure ()
  return Json.mkObj [("codes", toJson codes), ("tokens", toJson toks), ("codes_roundtrip", toJson okC),
    ("tokens_roundtrip", toJson okT), ("hebrew_codes", toJson heb), ("aramaic_codes", toJson arc),
    ("stem_tokens", toJson <| (stems.toList.mergeSort fun a b => decide (a.1.1 < b.1.1) || (a.1.1 == b.1.1 && decide (a.1.2 ≤ b.1.2))).map fun ((l, n), k) =>
      Json.mkObj [("lang", toJson l), ("stem", toJson n), ("tokens", toJson k)])]

/-! ## Farāʾiḍ: the named cases, distributed by the verified engine -/

open Scripture.Islamic.Faraid in
def faraidCase (name : String) (h : Heirs) : Json :=
  let d := distribute .majority h
  let last (x : String) := (x.splitOn ".").getLast!
  Json.mkObj [("case", toJson name), ("den", toJson d.den),
    ("parts", toJson <| d.parts.map fun (c, k) => Json.mkObj [("heir", toJson (last (reprStr c))), ("num", toJson k)])]

open Scripture.Islamic.Faraid in
def faraidTable : Json :=
  toJson [faraidCase "al-minbariyya" minbariyya, faraidCase "ʿumariyya (husband)" gharra1,
    faraidCase "ʿumariyya (wife)" gharra2, faraidCase "al-mubāhala" mubahala,
    faraidCase "radd with a wife" wifeMotherDaughter]

/-! ## Syllogistic census: every mood-figure form, with and without existential import -/

open Scripture.Core.Logic.Syllogistic in
def syllogisticTable : Json :=
  let last (x : String) := (x.splitOn ".").getLast!
  toJson <| figs.flatMap fun f => qs.flatMap fun a => qs.flatMap fun b => qs.map fun c =>
    let σ := mk f a b c
    let nm := (named.find? fun (_, τ) => τ == σ).map (·.1)
    Json.mkObj [("figure", toJson (last (reprStr f))),
      ("mood", toJson (last (reprStr a) ++ last (reprStr b) ++ last (reprStr c))),
      ("valid_import", toJson (validB true σ)), ("valid_no_import", toJson (validB false σ)),
      ("name", toJson (nm.getD ""))]

/-! ## Dignāga's wheel of reasons -/

open Scripture.Buddhist.Hetucakra in
def hetucakraTable : Json :=
  let last (x : String) := (x.splitOn ".").getLast!
  toJson <| cells.map fun c => Json.mkObj [("sapaksa", toJson (last (reprStr c.sapaksa))),
    ("vipaksa", toJson (last (reprStr c.vipaksa))), ("verdict", toJson (last (reprStr (verdict c))))]

/-! ## Calendars: Easter dates and Hebrew year types, by the verified algorithms -/

open Scripture.Christian.Computus in
def easterTable : Json :=
  toJson <| (List.range 2517).map fun i =>
    let y := 1583 + i
    let (m, d) := gregorianEaster y
    let (jm, jd) := julianEaster y
    Json.mkObj [("year", toJson y), ("month", toJson m), ("day", toJson d),
      ("julian_month", toJson jm), ("julian_day", toJson jd)]

open Scripture.Judaic.Calendar in
/-- Anno Mundi years 5001–6000: weekday of Rosh Hashanah (0 = Sunday) and year length. -/
def hebrewTable : Json :=
  toJson <| (List.range 1000).map fun i =>
    let j := 5000 + i
    Json.mkObj [("am", toJson (j + 1)), ("weekday", toJson (rosh j % 7)), ("length", toJson (yearLength j))]

open Scripture.Core.Calendar.HebrewMonths in
/-- The month-length pattern of each Hebrew year length (ḥaser 353/383, kesidrah 354/384, shalem 355/385). -/
def monthPatternTable : Json :=
  toJson <| [353, 354, 355, 383, 384, 385].map fun L =>
    Json.mkObj [("length", toJson L), ("months", toJson (monthPattern L))]

open Scripture.Islamic.HijriSchemes in
/-- The tabular Hijri scheme variants: leap-year residues in the 30-year cycle and the epoch. -/
def hijriVariantTable : Json :=
  toJson <| [("standard", standard), ("movedOne", movedOne), ("movedTwo", movedTwo)].map fun p =>
    Json.mkObj [("name", toJson p.1), ("residues", toJson p.2.residues),
      ("leapYears", toJson (leapYears p.2)), ("epochJDN", toJson p.2.epochJDN)]

/-! ## Least models with single-premise omissions and alternative starting points

The browser displays these evaluated rows without running a second inference engine.
Full closures satisfy result_eq and separating_model. The intermediate
rounds instead use within_iff and need not be closed.
-/

open Scripture.Core.Logic Scripture.Core.Logic.Consequence in
def trialTable {n : Nat} (id : String) (r : Reading n) : Json :=
  let row (t : Reading n) :=
    (rounds t.rules n (seed t.seeds)).toList
  let pairs := (List.range r.rules.length).flatMap fun j =>
    (List.range j).map fun i => Json.mkObj [
      ("indices", toJson [i, j]), ("model", toJson (row (Support.omitPair r i j)))]
  let profiles := (Support.choices r.seeds).map fun s =>
    Json.mkObj [("facts", toJson (s.map Fin.val)),
                ("model", toJson (row (Support.scenario r s)))]
  let stages := (List.range (n + 1)).map fun k =>
    (rounds r.rules k (seed r.seeds)).toList
  Json.mkObj [
    ("profiles", toJson profiles), ("pairs", toJson pairs),
    ("supports", toJson ((Support.supports r).map fun s => s.map Fin.val)),
    ("cuts", toJson ((Support.cuts r).map fun s => s.map Fin.val)),
    ("stages", toJson stages),
    ("id", toJson id), ("labels", toJson r.labels.toList),
    ("rules", toJson (r.rules.map fun c =>
      Json.mkObj [("body", toJson (c.body.map Fin.val)), ("head", toJson c.head.val)])),
    ("seeds", toJson (r.seeds.map Fin.val)), ("goal", toJson r.goal.val),
    ("baseline", toJson (row r)),
    ("omitRule", toJson ((List.range r.rules.length).map fun i => row (r.omitRule i))),
    ("omitSeed", toJson ((List.range r.seeds.length).map fun i => row (r.omitSeed i))),
    ("singleton", toJson ((List.finRange n).map fun x => row {r with seeds := [x]}))]

open Scripture in
def readings : Json := toJson [
  trialTable "gita" Dharmic.Gita.descent,
  trialTable "arising" Buddhist.DependentOrigination.arising,
  trialTable "cessation" Buddhist.DependentOrigination.cessation,
  trialTable "reeds" Buddhist.DependentOrigination.reeds,
  trialTable "dao" Daoist.Generation.generation,
  trialTable "yoga" Yoga.Samyama.focus,
  trialTable "jewels" Jain.ThreeJewels.jewels,
  trialTable "flour" Talmudic.Flour.absences,
  trialTable "romans" Christian.Romans.endurance,
  trialTable "witnesses" Biblical.Witnesses.hearing,
  trialTable "primary" Islamic.Oath.primary,
  trialTable "fallback" Islamic.Oath.fallback,
  trialTable "ritual" Confucian.Ritual.cautions,
  trialTable "euclid" Greek.CommonNotions.totals,
  trialTable "local" Zoroastrian.Recitation.localRecall,
  trialTable "shared" Zoroastrian.Recitation.sharedRecall,
  trialTable "matched" Sikh.Cleansing.matched,
  trialTable "pooled" Sikh.Cleansing.pooled,
  trialTable "indexed" Mesopotamian.Remedies.indexedRemedy,
  trialTable "unguarded" Mesopotamian.Remedies.unguarded,
  trialTable "either" Jain.Origins.eitherOrigin,
  trialTable "both" Jain.Origins.bothOrigins]

open Scripture.Core.Logic.Comparison Scripture.Core.Logic.Consequence in
def compareTable {n : Nat} (a b : String) (l r : Reading n) : Json :=
  let side (x y : Reading n) := Json.mkObj [
    ("only", toJson ((separators x y).map fun s => s.map Fin.val)),
    ("all", toJson (validates x.rules y.rules))]
  Json.mkObj [("left", toJson a), ("right", toJson b),
    ("forward", side l r), ("backward", side r l)]

open Scripture in
def comparisons : Json := toJson [
  compareTable "local" "shared" Zoroastrian.Recitation.localRecall Zoroastrian.Recitation.sharedRecall,
  compareTable "matched" "pooled" Sikh.Cleansing.matched Sikh.Cleansing.pooled,
  compareTable "indexed" "unguarded" Mesopotamian.Remedies.indexedRemedy Mesopotamian.Remedies.unguarded,
  compareTable "either" "both" Jain.Origins.eitherOrigin Jain.Origins.bothOrigins]

def exportAll : Json :=
  Json.mkObj [("schema", toJson "lean-scripture-domain-export-v1"),
    ("readings", readings), ("comparisons", comparisons), ("psalms", psalmTable), ("yijing", yijingTable), ("sandhi", sandhiTable),
    ("af_census", afCensus), ("syadvada", syadvadaPairs), ("logic_profile", logicProfile),
    ("isnad", toJson Scripture.Islamic.Isnad.intentionsChains), ("menger", mengerTable),
    ("faraid", faraidTable), ("easter", easterTable), ("hebrew_years", hebrewTable), ("syllogistic", syllogisticTable), ("hetucakra", hetucakraTable),
    ("hebrew_month_patterns", monthPatternTable), ("hijri_variants", hijriVariantTable)]


end Scripture.Reports

#eval show IO Unit from do
  let cov ← Scripture.Reports.oshbCoverage "../data/corpus/shards/oshb_morph_codes.tsv"
  IO.println "EXPORT-BEGIN"
  IO.println (Scripture.Reports.exportAll.setObjVal! "oshb_coverage" cov).compress
  IO.println "EXPORT-END"
