#!/usr/bin/env python3
"""Regenerate ``data/stats/releases.json`` from the release tags (``--check``: fail on drift)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.release_stats import main  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(main())
