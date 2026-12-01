#!/usr/bin/env python3
"""Regenerate ``data/stats/`` from the Lean reports (``--check``: fail on drift).

Requires a built package (``lake build``) and Lake on PATH.
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from stats import parse_declarations, parse_export, render_outputs, run_reports  # noqa: E402

OUT = ROOT / "data" / "stats"


def main(argv: list[str]) -> int:
    stats_run, export_run = run_reports(ROOT)
    for r in (stats_run, export_run):
        if not r.ok:
            print(r.output[-3000:])
            return r.returncode
    files = render_outputs(parse_declarations(stats_run.output), parse_export(export_run.output))
    if argv == ["--check"]:
        stale = [n for n, text in files.items()
                 if not (OUT / n).exists() or (OUT / n).read_text(encoding="utf-8") != text]
        print("stats up to date" if not stale else "stale: " + ", ".join(stale))
        return 1 if stale else 0
    OUT.mkdir(parents=True, exist_ok=True)
    for name, text in files.items():
        (OUT / name).write_text(text, encoding="utf-8")
    print(f"wrote {', '.join(sorted(files))} to {OUT.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
