"""Cross-checks between the Lean audit registry, ``docs/PREMISES.md`` and imports.

* ``registry_from_lean`` reads ``Scripture/Audit/Layers.lean`` (layers,
  registered axioms, ``sorry`` allowance) with simple, anchored regexes.
* ``registry_from_markdown`` reads the premise table of ``docs/PREMISES.md``.
* ``dag_violations`` re-checks Gate 0 from source ``import`` lines, independently
  of the Lean metaprogram.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path

LAYER_RE = re.compile(r"\(`(Scripture(?:\.\w+)+),\s*(\d+)\)")
AXIOMS_RE = re.compile(r"def registeredAxioms\s*:\s*List Name\s*:=\s*\[(.*?)\]", re.S)
SORRY_RE = re.compile(r"def sorryAllowance\s*:\s*List Name\s*:=\s*\[(.*?)\]", re.S)
NAME_RE = re.compile(r"`([\w.]+)")
IMPORT_RE = re.compile(r"^import\s+(Scripture(?:\.\w+)+)\s*$", re.M)
PREMISE_ROW_RE = re.compile(r"^\|\s*(P-[A-Z]+-[A-Z0-9-]+)\s*\|\s*`([\w.]+)`\s*\|\s*(\w[\w-]*)\s*\|", re.M)


@dataclass
class Registry:
    layers: dict[str, int] = field(default_factory=dict)
    axioms: list[str] = field(default_factory=list)
    sorry: list[str] = field(default_factory=list)
    duplicates: list[str] = field(default_factory=list)


def registry_from_lean(text: str) -> Registry:
    """Parse ``Layers.lean``."""
    reg = Registry()
    for mod, layer in LAYER_RE.findall(text):
        if mod in reg.layers:
            reg.duplicates.append(mod)
        reg.layers[mod] = int(layer)
    m = AXIOMS_RE.search(text)
    reg.axioms = NAME_RE.findall(m.group(1)) if m else []
    s = SORRY_RE.search(text)
    reg.sorry = NAME_RE.findall(s.group(1)) if s else []
    return reg


@dataclass(frozen=True)
class PremiseRow:
    ident: str
    lean_name: str
    kind: str


def registry_from_markdown(text: str) -> list[PremiseRow]:
    """Rows ``| P-… | `Lean.Name` | kind |`` of ``docs/PREMISES.md``."""
    return [PremiseRow(i, n, k) for i, n, k in PREMISE_ROW_RE.findall(text)]


def sync_problems(reg: Registry, rows: list[PremiseRow]) -> list[str]:
    """Kernel axioms and ``sorry`` allowances must each have a PREMISES.md row."""
    problems = []
    by_kind: dict[str, set[str]] = {}
    for r in rows:
        by_kind.setdefault(r.kind, set()).add(r.lean_name)
    for ax in reg.axioms:
        if ax not in by_kind.get("axiom", set()):
            problems.append(f"axiom {ax} is not registered in PREMISES.md")
    for s in reg.sorry:
        if s not in by_kind.get("open-goal", set()):
            problems.append(f"open goal {s} is not registered in PREMISES.md")
    for name in by_kind.get("axiom", set()) - set(reg.axioms):
        problems.append(f"PREMISES.md lists axiom {name} unknown to Layers.lean")
    for name in by_kind.get("open-goal", set()) - set(reg.sorry):
        problems.append(f"PREMISES.md lists open goal {name} unknown to Layers.lean")
    return problems


def module_of(path: Path, lean_root: Path) -> str:
    """``lean/Scripture/A/B.lean`` → ``Scripture.A.B``."""
    rel = path.relative_to(lean_root).with_suffix("")
    return ".".join(rel.parts)


def dag_violations(lean_root: Path, reg: Registry) -> list[str]:
    """Check registry, source ownership, direct entry-point imports and layer order."""
    out = [f"duplicate layer entry {m}" for m in reg.duplicates]
    for name, layer in reg.layers.items():
        if not 0 <= layer <= 4:
            out.append(f"invalid layer {layer} for {name}")
    for entry in ("Scripture.lean", "Scripture/Audit/Check.lean"):
        path = lean_root / entry
        imports = set(IMPORT_RE.findall(path.read_text(encoding="utf-8"))) if path.is_file() else set()
        for missing in sorted(reg.layers.keys() - imports):
            out.append(f"{entry} does not import {missing}")
    modules = set()
    for path in sorted((lean_root / "Scripture").rglob("*.lean")):
        mod = module_of(path, lean_root)
        if mod.startswith("Scripture.Audit."):
            continue
        modules.add(mod)
        layer = reg.layers.get(mod)
        if layer is None:
            out.append(f"unregistered module {mod}")
            continue
        for imp in IMPORT_RE.findall(path.read_text(encoding="utf-8")):
            il = reg.layers.get(imp)
            if il is not None and il > layer:
                out.append(f"{mod} (L{layer}) imports higher-layer {imp} (L{il})")
    for missing in sorted(reg.layers.keys() - modules):
        out.append(f"registered module has no source file: {missing}")
    return out
