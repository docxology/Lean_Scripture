#!/usr/bin/env python3
"""Regenerate the SBLGNT apparatus Lean module (John) and ``data/stats/apparatus.json``.

    uv run --locked --extra dev python scripts/apparatus_gen.py           # write
    uv run --locked --extra dev python scripts/apparatus_gen.py --check   # fail on drift
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

from apparatus_gen import main  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
