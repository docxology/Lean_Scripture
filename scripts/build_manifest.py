#!/usr/bin/env python3
"""Write (or with ``--check`` verify) ``MANIFEST_SHA256.txt`` over git-tracked sources."""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

from manifest import check, render, tracked_files  # noqa: E402

TARGET = ROOT / "MANIFEST_SHA256.txt"


def main(argv: list[str]) -> int:
    if argv == ["--check"]:
        problems = check(ROOT, TARGET.read_text(encoding="utf-8"))
        print("\n".join(problems) if problems else "manifest ok")
        return 1 if problems else 0
    files = tracked_files(ROOT)
    if files is None:
        print("cannot write the manifest: root is not a Git worktree", file=sys.stderr)
        return 1
    TARGET.write_text(render(ROOT, files), encoding="utf-8")
    print(f"wrote {TARGET.name}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
