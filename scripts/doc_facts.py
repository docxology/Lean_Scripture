#!/usr/bin/env python3
"""Re-render the generated fact blocks in README.md and docs/ (``--check``: fail on drift)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from src.doc_facts import main  # noqa: E402

if __name__ == "__main__":
    raise SystemExit(main())
