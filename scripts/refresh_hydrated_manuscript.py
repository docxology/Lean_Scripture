#!/usr/bin/env python3
"""Refresh tracked docs/manuscript/hydrated/ copies from output/manuscript/.

The tokenized numbered sections remain canonical for the rendering pipeline.
This script copies the rendered sections listed in docs/manuscript/config.yaml
and rewrites figure links for the hydrated snapshot's depth in docs/.
With --check, regenerate from canonical sources in a fresh temporary directory
and compare without changing the manuscript or relying on an earlier render.
"""

from __future__ import annotations

import re
import sys
import tempfile
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
CONFIG = ROOT / "docs" / "manuscript" / "config.yaml"
RENDERED = ROOT / "output" / "manuscript"
PLACEHOLDER = re.compile(r"\{\{[^{}]+\}\}|<<[A-Z][A-Z0-9_]+>>")


def refresh(rendered: Path, *, check: bool = False) -> int:
    config = yaml.safe_load(CONFIG.read_text(encoding="utf-8"))
    files = config.get("files") or []
    hydrated = [f for f in files if isinstance(f, str) and f.startswith("hydrated/")]
    if not hydrated:
        print("config.yaml has no hydrated/ entries", file=sys.stderr)
        return 2
    missing = []
    stale = []
    updates = {}
    for rel in hydrated:
        name = rel.removeprefix("hydrated/")
        if Path(name).name != name or not name.endswith(".md"):
            print(f"invalid hydrated section: {rel}", file=sys.stderr)
            return 2
        source = rendered / name
        if not source.is_file():
            missing.append(str(source))
            continue
        text = source.read_text(encoding="utf-8")
        text = text.replace("](../figures/", "](../../../output/figures/")
        if PLACEHOLDER.search(text):
            print(f"unresolved placeholder in {source}", file=sys.stderr)
            return 1
        target = ROOT / "docs" / "manuscript" / rel
        if check:
            if not target.is_file() or target.read_text(encoding="utf-8") != text:
                stale.append(rel)
        else:
            updates[target] = text
    if missing:
        print("render the manuscript first; missing: " + ", ".join(missing), file=sys.stderr)
        return 1
    if stale:
        print("stale manuscript snapshots: " + ", ".join(stale), file=sys.stderr)
        return 1
    for target, text in updates.items():
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, encoding="utf-8")
    print(f"{len(hydrated)} manuscript sections " + ("current" if check else "refreshed"))
    return 0


def main() -> int:
    if sys.argv[1:] == ["--check"]:
        sys.path.insert(0, str(ROOT / "src"))
        from manuscript_vars import inject

        with tempfile.TemporaryDirectory() as tmp:
            rendered, _ = inject(ROOT, Path(tmp))
            return refresh(rendered, check=True)
    if sys.argv[1:]:
        print(__doc__, file=sys.stderr)
        return 2
    return refresh(RENDERED)


if __name__ == "__main__":
    raise SystemExit(main())
