#!/usr/bin/env python3
"""Measure and write ``data/evidence.json``.

    python scripts/evidence.py               # measure (runs lake build) and write
    python scripts/evidence.py --with-tests  # also run pytest + coverage and record them
    python scripts/evidence.py --check       # re-measure; fail if the committed file differs
"""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from evidence import collect, coverage_percent, drift, render  # noqa: E402
from lake_orchestrator import run_lake  # noqa: E402

TARGET = ROOT / "data" / "evidence.json"


def python_stats() -> dict | None:
    """Run the suite with coverage; ``None`` (and the suite's tail printed) unless every test passes."""
    with tempfile.TemporaryDirectory() as tmp:
        cov = Path(tmp) / "cov.json"
        proc = subprocess.run(
            [sys.executable, "-m", "pytest", "tests/", "-q", "--cov=src", f"--cov-report=json:{cov}"],
            cwd=ROOT, capture_output=True, text=True, check=False,
        )
        m = re.search(r"(\d+) passed", proc.stdout)
        if proc.returncode != 0 or not m:
            print((proc.stdout + proc.stderr)[-3000:])
            print("the test suite did not pass; data/evidence.json not written")
            return None
        return {"tests_passed": int(m.group(1)), "coverage_percent": coverage_percent(json.loads(cov.read_text()))}


def main(argv: list[str]) -> int:
    build = run_lake(["build"], ROOT)
    if not build.ok:
        print(build.output[-3000:])
        return build.returncode
    facts = collect(ROOT, build.output)
    if argv == ["--check"]:
        committed = json.loads(TARGET.read_text(encoding="utf-8"))
        python = python_stats()
        if python is None:
            return 1
        if drift(committed, facts, python):
            print("data/evidence.json is stale: run scripts/evidence.py --with-tests")
            print(f"measured python: {python}")
            return 1
        print("evidence up to date")
        return 0
    python = None
    if argv == ["--with-tests"]:
        python = python_stats()
        if python is None:
            return 1
    if python is None and TARGET.exists():
        python = json.loads(TARGET.read_text(encoding="utf-8")).get("python")
    TARGET.write_text(render(facts, python), encoding="utf-8")
    print(f"wrote {TARGET.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
