import Lean
import Scripture.Audit.Layers

/-!
# Audit — kernel-side CI gates

Three commands, run by `Scripture.Audit.Check` during every `lake build`, so a
violation is a **build failure**, not a lint warning:

* `#scripture_dag_gate` (Gate 0) — every `Scripture.*` module is registered in a
  layer, and no module imports a module of a higher layer;
* `#scripture_axiom_gate` (Gates 2–3) — every declaration of every registered
  module depends only on Lean's standard axioms, except that Layer-4 modules
  may also use registered confessional premises; `sorryAx` is refused
  everywhere (the allowance list is empty since v0.2.3);
* `#scripture_ledger` — prints, for every Layer-4 theorem, the axioms it uses
  (consumed by `scripts/axiom_ledger.py` to write `docs/AXIOM_LEDGER.md`).
-/

namespace Scripture.Audit

open Lean Elab Command

/-- Module that defines a constant, if it was imported. -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).bind fun idx => env.header.moduleNames[idx.toNat]?

def isScriptureModule (m : Name) : Bool :=
  (`Scripture).isPrefixOf m && !(`Scripture.Audit).isPrefixOf m && m != `Scripture

/-- Gate 0: registry coverage and layer monotonicity of imports. -/
def dagViolations (env : Environment) : Array String := Id.run do
  let mut out := #[]
  let names := env.header.moduleNames
  let mut seen : NameSet := {}
  for (m, l) in layers do
    if seen.contains m then
      out := out.push s!"duplicate layer entry {m}"
    seen := seen.insert m
    if l > 4 then
      out := out.push s!"invalid layer {l} for {m}"
    unless names.contains m do
      out := out.push s!"registered module absent from audit imports: {m}"
  for i in [0:names.size] do
    let m := names[i]!
    if isScriptureModule m then
      match layerOf m with
      | none => out := out.push s!"unregistered module {m}"
      | some l =>
        for imp in env.header.moduleData[i]!.imports do
          if isScriptureModule imp.module then
            match layerOf imp.module with
            | some l' =>
              if l' > l then
                out := out.push s!"{m} (L{l}) imports higher-layer {imp.module} (L{l'})"
            | none => pure ()
  return out

elab "#scripture_dag_gate" : command => do
  let env ← getEnv
  let v := dagViolations env
  if v.isEmpty then
    logInfo m!"Gate 0 ok: {layers.length} registered modules, imports respect the layer order"
  else
    throwError m!"Gate 0 FAILED:\n{String.intercalate "\n" v.toList}"

/-- Declarations defined in registered modules, with their layer. -/
def registeredDecls (env : Environment) : Array (Name × Name × Nat) := Id.run do
  let mut out := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some m := moduleOf env c then
      if let some l := layerOf m then
        out := out.push (c, m, l)
  return out

elab "#scripture_axiom_gate" : command => do
  let env ← getEnv
  let decls := registeredDecls env
  let mut violations : Array String := #[]
  let mut sorryUsers : Array Name := #[]
  for (c, m, l) in decls do
    let axs ← Lean.collectAxioms c
    for a in axs do
      if standardAxioms.contains a then
        pure ()
      else if a == ``sorryAx then
        sorryUsers := sorryUsers.push c
        unless sorryAllowance.contains c do
          violations := violations.push s!"{c} ({m}, L{l}) depends on sorryAx"
      else if registeredAxioms.contains a then
        unless l == 4 do
          violations := violations.push s!"{c} ({m}, L{l}) uses Layer-4 premise {a}"
      else
        violations := violations.push s!"{c} ({m}, L{l}) depends on unregistered axiom {a}"
  for allowed in sorryAllowance do
    unless sorryUsers.contains allowed do
      violations := violations.push s!"tracked open goal {allowed} no longer uses sorryAx: update the ledger"
  if violations.isEmpty then
    if sorryUsers.isEmpty then
      logInfo m!"Gates 2–3 ok: {decls.size} declarations audited; no sorryAx"
    else
      logInfo m!"Gates 2–3 ok: {decls.size} declarations audited; sorryAx in {sorryUsers}"
  else
    throwError m!"Gates 2–3 FAILED:\n{String.intercalate "\n" violations.toList}"

/-- Compiler- and elaborator-generated companions (injectivity, `sizeOf`, equation
lemmas, structural-recursion helpers, …) are audited by the gate but omitted from
the human-facing ledger and statistics. -/
def isGenerated (c : Name) : Bool :=
  let auxInner := ["brecOn", "below", "recOn", "casesOn", "noConfusion", "noConfusionType",
    "rec", "binductionOn", "ibelow"]
  let auxLast := ["inj", "injEq", "sizeOf_spec", "ofNat_ctorIdx", "eq_def", "induct", "ctorIdx",
    "eq", "congr_simp"]
  let inner := c.components.any fun n =>
    match n with
    | .str _ s => auxInner.contains s || s.startsWith "match_" || s.startsWith "proof_" ||
        s.startsWith "_"
    | _ => true
  let last := match c with
    | .str _ s => auxLast.contains s || (s.startsWith "eq_" && (s.drop 3).toString.toNat?.isSome)
    | _ => true
  inner || last

/-- Generated companions and structure-field projections (authored as fields,
not as theorems) are excluded from the human-facing reports. -/
def isReportable (env : Environment) (c : Name) : Bool :=
  !c.isInternal && !isGenerated c && (env.getProjectionFnInfo? c).isNone

elab "#scripture_ledger" : command => do
  let env ← getEnv
  let decls := (registeredDecls env).filter fun (c, _, l) =>
    l == 4 && isReportable env c &&
      (match env.find? c with | some (.thmInfo _) => true | some (.axiomInfo _) => true | _ => false)
  let sorted := decls.qsort fun a b => a.1.toString < b.1.toString
  let mut lines : Array String := #["| Theorem | Module | Axioms |", "|---|---|---|"]
  for (c, m, _) in sorted do
    let axs ← Lean.collectAxioms c
    let shown := if axs.isEmpty then "(none)" else String.intercalate ", " (axs.toList.map toString)
    lines := lines.push s!"| `{c}` | `{m}` | {shown} |"
  logInfo m!"LEDGER-BEGIN\n{String.intercalate "\n" lines.toList}\nLEDGER-END"

end Scripture.Audit
