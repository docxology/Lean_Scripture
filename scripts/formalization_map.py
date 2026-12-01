#!/usr/bin/env python3
"""Regenerate ``docs/FORMALIZATION_MAP.md`` (``--check``: fail on drift or missing names)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from formalization_map import anchors, render  # noqa: E402

TARGET = ROOT / "docs" / "FORMALIZATION_MAP.md"


def main(argv: list[str]) -> int:
    found, missing = anchors(ROOT / "lean")
    if missing:
        print("missing declarations:\n  " + "\n  ".join(missing))
        return 1
    text = render(found)
    if argv == ["--check"]:
        ok = TARGET.exists() and TARGET.read_text(encoding="utf-8") == text
        print("formalization map up to date" if ok else "FORMALIZATION_MAP.md is stale")
        return 0 if ok else 1
    TARGET.write_text(text, encoding="utf-8")
    print(f"wrote {TARGET.relative_to(ROOT)} ({len(found)} claims)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
