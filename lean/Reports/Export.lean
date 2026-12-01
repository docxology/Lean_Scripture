import Scripture.Audit.Check

/-!
# Reports — domain data computed by the formal definitions

Every figure in the manuscript's statistics section is drawn from this
export, which *evaluates the same Lean definitions the theorems are about*
(compiled evaluation via `#eval`; the theorems themselves are kernel-checked).
`scripts/stats.py` captures the block between `EXPORT-BEGIN` and `EXPORT-END`
into `data/stats/domain.json`.

Contents:

* `psalms` — `psalmMTtoLXX n` for MT psalms 1–150;
* `yijing` — every hexagram with its trigrams, complement, reversal and the
  first two nuclear iterates;
* `sandhi` — all 144 vowel junctions: firing sūtra, output and weight drop;
* `af_census` — all 512 attack relations on three arguments (self-attacks
  included): number of stable extensions and whether a rank certificate exists;
* `syadvada` — all 81 pairs of three-valued valuations over two standpoints with
  the *bhaṅga*s of both conjuncts and of the conjunction;
* `logic_profile` — validity of ten classical inference forms in CL, K3, LP,
  FDE and FDEₑ, decided by exhausting the valuations of `p`, `q`;
* `isnad` — the chains of the ḥadīth of intentions.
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
      ("stable", toJson (stableCount att)), ("acyclic", toJson (rankCertified att))]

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

def exportAll : Json :=
  Json.mkObj [("schema", toJson "lean-scripture-domain-export-v1"),
    ("psalms", psalmTable), ("yijing", yijingTable), ("sandhi", sandhiTable),
    ("af_census", afCensus), ("syadvada", syadvadaPairs), ("logic_profile", logicProfile),
    ("isnad", toJson Scripture.Islamic.Isnad.intentionsChains)]

end Scripture.Reports

#eval show IO Unit from do
  IO.println "EXPORT-BEGIN"
  IO.println Scripture.Reports.exportAll.compress
  IO.println "EXPORT-END"
