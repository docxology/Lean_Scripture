#!/usr/bin/env python3
"""Render the manuscript figures from ``data/stats/`` into ``output/figures/``.

    uv run --locked --extra dev python scripts/figures.py

Also writes ``output/figures/figure_registry.json`` for the Template renderer.
Run ``scripts/stats.py`` first if the Lean sources changed.
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from figures import build_all  # noqa: E402

if __name__ == "__main__":
    paths = build_all(ROOT, ROOT / "output" / "figures")
    print("\n".join(str(p.relative_to(ROOT)) for p in paths))
