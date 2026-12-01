#!/usr/bin/env python3
"""Gate 4 in practice: run every candidate in data/gate4/candidates through the gate.

    uv run --locked --extra dev python scripts/gate4_log.py          # write data/gate4/{log.jsonl,summary.json}
    uv run --locked --extra dev python scripts/gate4_log.py --check  # re-run; fail if any verdict, reason,
                                                                    # axiom set or anchor check has drifted

Each candidate is elaborated with ``lake env lean`` against the built package
(run ``lake build`` first).  Timing and the commit id are recorded in the log but
excluded from ``--check`` and from ``summary.json``.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import gate4_log as g4  # noqa: E402

OUT = ROOT / "data" / "gate4"


def main(argv: list[str]) -> int:
    if argv not in ([], ["--check"]):
        print(__doc__)
        return 2
    records = g4.run_all(OUT / "candidates", ROOT)
    for r in records:
        mark = "ok " if r["matches_expected"] else "!! "
        print(f"{mark}{r['verdict']:8s} {r['id']:28s} {', '.join(r['categories']) or '-'}")
    if argv == ["--check"]:
        problems = g4.drift(g4.read_log(OUT), records)
        summary_now = json.dumps(g4.summarize(records), ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        path = OUT / "summary.json"
        if not path.exists() or path.read_text(encoding="utf-8") != summary_now:
            problems.append("summary.json differs")
        print("gate4 log up to date" if not problems else "drift:\n  " + "\n  ".join(problems))
        return 1 if problems else 0
    g4.write(records, OUT)
    s = g4.summarize(records)
    print(f"{s['candidates']} candidates: {s['verdicts']}; {s['matches_expected']} as designed")
    return 0 if s["matches_expected"] == s["candidates"] else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
