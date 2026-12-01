#!/usr/bin/env python3
"""Regenerate ``docs/AXIOM_LEDGER.md`` from the kernel (``--check``: fail on drift)."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from axiom_ledger import extract_block, parse_rows, render_markdown, run_ledger  # noqa: E402

TARGET = ROOT / "docs" / "AXIOM_LEDGER.md"


def main(argv: list[str]) -> int:
    result = run_ledger(ROOT)
    if not result.ok:
        print(result.output)
        return result.returncode
    text = render_markdown(parse_rows(extract_block(result.output)))
    if argv == ["--check"]:
        if not TARGET.exists() or TARGET.read_text(encoding="utf-8") != text:
            print("AXIOM_LEDGER.md is stale: run scripts/axiom_ledger.py")
            return 1
        print("axiom ledger up to date")
        return 0
    TARGET.write_text(text, encoding="utf-8")
    print(f"wrote {TARGET.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
