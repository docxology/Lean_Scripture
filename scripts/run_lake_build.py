#!/usr/bin/env python3
"""Thin orchestrator: ``lake build`` (compiles every layer and runs the audit gates)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from lake_orchestrator import run_lake_build  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(run_lake_build(ROOT))
