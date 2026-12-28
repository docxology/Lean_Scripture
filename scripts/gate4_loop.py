#!/usr/bin/env python3
"""Run the Gate 4 revision loop over data/gate4/loop/round*/.

    uv run --locked --extra dev python scripts/gate4_loop.py          # run; write log.jsonl + summary.json
    uv run --locked --extra dev python scripts/gate4_loop.py --check  # re-run; fail if any verdict drifted

Each ``round<N>`` directory holds one proposal set; the proposer revises candidates
between rounds in light of the previous round's verdicts, and a proposal has
converged once the gate accepts it and it stays accepted.  The reusable logic lives
in ``src/gate4_loop.py`` and the kernel judge is ``src/gate4_log.py`` (the same
judge as the single-shot run); ``run_loop`` elaborates through Lake, so it lives
here rather than in the unit-tested core.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import gate4_log as g4  # noqa: E402
import gate4_loop as gl  # noqa: E402

LOOP = ROOT / "data" / "gate4" / "loop"


def run_loop(loop_dir: Path = LOOP, root: Path | None = None) -> list[dict]:
    """Gate every round in order, tagging each record with its round number."""
    root = root if root is not None else ROOT
    records: list[dict] = []
    for n, d in enumerate(gl.checked_rounds(loop_dir), start=1):
        submissions = g4.run_all(d, root)
        if not submissions:
            raise ValueError(f"empty {d.name}")
        for rec in submissions:
            rec["round"] = n
            records.append(rec)
    return records


def main(argv: list[str]) -> int:
    if argv not in ([], ["--check"]):
        print(__doc__)
        return 2
    if not gl.round_dirs(LOOP):
        print(f"no round directories under {LOOP.relative_to(ROOT)}")
        return 1
    records = run_loop()
    if argv == ["--check"]:
        fresh = [gl.stable_record(r) for r in records]
        problems = gl.loop_drift(gl.read_loop_log(LOOP), fresh)
        summary_now = json.dumps(gl.summarize_loop(records), ensure_ascii=False, indent=2, sort_keys=True) + "\n"
        path = LOOP / "summary.json"
        if not path.exists() or path.read_text(encoding="utf-8") != summary_now:
            problems.append("summary.json differs")
        print("loop log up to date" if not problems else "drift:\n  " + "\n  ".join(problems))
        return 1 if problems else 0
    gl.write_loop(records, LOOP)
    s = gl.summarize_loop(records)
    for r in s["rounds"]:
        print(f"round {r['round']}: {r['candidates']} candidate(s), "
              f"{r['accepted']} accepted, {r['rejected']} rejected")
    conv = s["convergence"]
    for cid, c in conv["per_candidate"].items():
        mark = "converged" if c["converged"] else "open"
        print(f"  {cid}: {' -> '.join(c['trajectory'])}  [{mark}]")
    print(f"{'ALL CONVERGED' if conv['all_converged'] else 'not all converged'}: "
          f"{s['records']} record(s) over {len(s['rounds'])} round(s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))