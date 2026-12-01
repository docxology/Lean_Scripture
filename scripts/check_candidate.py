#!/usr/bin/env python3
"""Gate 4: accept or reject a proposed Lean formalization by kernel audit.

    python scripts/check_candidate.py path/to/Candidate.lean [--allow Name ...]
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from candidate_gate import check_candidate  # noqa: E402


def main(argv: list[str]) -> int:
    if not argv:
        print(__doc__)
        return 2
    path, rest = Path(argv[0]), argv[1:]
    allowed = frozenset(rest[1:]) if rest[:1] == ["--allow"] else frozenset()
    v = check_candidate(path, allowed, ROOT)
    print("ACCEPTED" if v.accepted else "REJECTED")
    for r in v.reasons:
        print(f"  - {r}")
    for name, axs in sorted(v.axioms.items()):
        print(f"  {name}: {', '.join(axs) if axs else '(no axioms)'}")
    return 0 if v.accepted else 1


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
