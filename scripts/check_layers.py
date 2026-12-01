#!/usr/bin/env python3
"""Gate 0 (source mirror) and premise-registry sync between Lean and PREMISES.md."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from premises import (  # noqa: E402
    dag_violations,
    registry_from_lean,
    registry_from_markdown,
    sync_problems,
)


def main() -> int:
    lean_root = ROOT / "lean"
    reg = registry_from_lean((lean_root / "Scripture" / "Audit" / "Layers.lean").read_text(encoding="utf-8"))
    rows = registry_from_markdown((ROOT / "docs" / "PREMISES.md").read_text(encoding="utf-8"))
    problems = dag_violations(lean_root, reg) + sync_problems(reg, rows)
    if problems:
        print("FAILED:\n  " + "\n  ".join(problems))
        return 1
    print(f"ok: {len(reg.layers)} modules layered, {len(reg.axioms)} registered axiom(s), "
          f"{len(reg.sorry)} tracked open goal(s), {len(rows)} PREMISES.md rows")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
