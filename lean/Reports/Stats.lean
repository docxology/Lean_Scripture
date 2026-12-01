import Scripture.Audit.Check

/-!
# Audit — per-declaration statistics

`#scripture_stats` prints one JSON object per declaration of every registered
module, between `STATS-BEGIN` and `STATS-END`:

| field | meaning |
|---|---|
| `name`, `module`, `layer` | identity and placement |
| `kind` | `theorem`, `def`, `axiom`, `inductive`, `constructor`, `recursor`, `opaque`, `quot` |
| `generated` | elaborator-generated companion or structure-field projection |
| `axioms` | `Lean.collectAxioms` (sorted) |
| `type_size`, `value_size` | number of distinct sub-expressions (sharing-aware DAG size) |
| `scripture_refs` | `Scripture.*` constants referenced directly by type and value |

`scripts/stats.py` turns this into `data/stats/declarations.json` and the
aggregates reported in the manuscript.
-/

namespace Scripture.Audit

open Lean Elab Command

/-- Sharing-aware size: count distinct sub-expressions. -/
partial def dagSize (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  modify (·.insert e)
  match e with
  | .app f a => dagSize f; dagSize a
  | .lam _ t b _ => dagSize t; dagSize b
  | .forallE _ t b _ => dagSize t; dagSize b
  | .letE _ t v b _ => dagSize t; dagSize v; dagSize b
  | .mdata _ b => dagSize b
  | .proj _ _ b => dagSize b
  | _ => pure ()

def exprSize (e : Expr) : Nat := ((dagSize e).run {}).2.size

/-- The body of a declaration (theorem proofs included, unlike `value?`). -/
def bodyOf : ConstantInfo → Option Expr
  | .thmInfo v => some v.value
  | .defnInfo v => some v.value
  | .opaqueInfo v => some v.value
  | _ => none

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
  | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"

elab "#scripture_stats" : command => do
  let env ← getEnv
  let decls := (registeredDecls env).qsort fun a b => a.1.toString < b.1.toString
  let mut lines : Array String := #["STATS-BEGIN"]
  for (c, m, l) in decls do
    let some ci := env.find? c | continue
    let axs := (← Lean.collectAxioms c).qsort (·.toString < ·.toString)
    let body := bodyOf ci
    let used := ci.type.getUsedConstants ++ ((body.map (·.getUsedConstants)).getD #[])
    let refs := (used.toList.eraseDups).filter fun n => (`Scripture).isPrefixOf n && n != c
    let json := Json.mkObj [
      ("name", toJson c.toString), ("module", toJson m.toString), ("layer", toJson l),
      ("kind", toJson (kindOf ci)), ("generated", toJson !(isReportable env c)),
      ("axioms", toJson (axs.toList.map toString)),
      ("type_size", toJson (exprSize ci.type)),
      ("value_size", toJson ((body.map exprSize).getD 0)),
      ("scripture_refs", toJson refs.length)]
    lines := lines.push json.compress
  lines := lines.push "STATS-END"
  logInfo (String.intercalate "\n" lines.toList)

end Scripture.Audit

#scripture_stats
