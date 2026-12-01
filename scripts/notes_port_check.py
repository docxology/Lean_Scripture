#!/usr/bin/env python3
"""Regenerate or check the premise-explicit port of Benzmüller's Notes dataset.

    uv run --locked python scripts/notes_port_check.py --write   # write lean/.../Notes/*.lean + data/stats/notes_port.json
    uv run --locked python scripts/notes_port_check.py --check   # regenerate in memory; fail on any drift
    uv run --locked python scripts/notes_port_check.py --lean    # run the authors' parse-agreement files against the port

Logic lives in ``src/notes_port.py``; sources are vendored in ``data/upstream/benzmuller2026/``.
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import notes_port as npt  # noqa: E402
from lake_orchestrator import check_file  # noqa: E402

UPSTREAM = ROOT / "data" / "upstream" / "benzmuller2026"
PORT_DIR = ROOT / "lean" / "Scripture" / "Biblical" / "Theology" / "Notes"
SUMMARY = ROOT / "data" / "stats" / "notes_port.json"


def main(argv: list[str]) -> int:
    ported, summary, adapted = npt.build(UPSTREAM)
    if argv == ["--write"]:
        PORT_DIR.mkdir(parents=True, exist_ok=True)
        for m, text in ported.items():
            (PORT_DIR / f"{m}.lean").write_text(text, encoding="utf-8")
        SUMMARY.write_text(summary, encoding="utf-8")
        print(f"wrote {len(ported)} modules and {SUMMARY.relative_to(ROOT)}")
        return 0
    if argv == ["--check"]:
        drift = [m for m, t in ported.items()
                 if not (PORT_DIR / f"{m}.lean").exists() or (PORT_DIR / f"{m}.lean").read_text(encoding="utf-8") != t]
        extra = sorted(p.stem for p in PORT_DIR.glob("*.lean") if p.stem not in ported)
        if not SUMMARY.exists() or SUMMARY.read_text(encoding="utf-8") != summary:
            drift.append(SUMMARY.name)
        if drift or extra:
            print("notes port drift: " + ", ".join(drift + extra))
            return 1
        print("notes port up to date")
        return 0
    if argv == ["--lean"]:
        failed = []
        with tempfile.TemporaryDirectory() as tmp:
            for name, text in adapted.items():
                path = Path(tmp) / name
                path.write_text(text, encoding="utf-8")
                result = check_file(path, ROOT)
                if not result.ok or result.output.strip():
                    failed.append(name)
                    print(result.output[-2000:])
        print(f"parse agreement: {len(adapted) - len(failed)}/{len(adapted)} files silent")
        return 1 if failed else 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
