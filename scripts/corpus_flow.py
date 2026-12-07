#!/usr/bin/env python3
"""Kernel-checked flow decomposition of the whole-corpus Menger value.

    uv run --locked --extra dev python scripts/corpus_flow.py          # write Lean module + data/stats/corpus_flow.json
    uv run --locked --extra dev python scripts/corpus_flow.py --check  # fail on drift

The pinned dataset is fetched by `scripts/menger_certs.py fetch`.
"""

from __future__ import annotations

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

import corpus_flow as cf  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(cf.main(sys.argv[1:]))