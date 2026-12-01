#!/usr/bin/env python3
"""Generate docs/manuscript/manuscript_vars.yaml from data/ (template variable injection).

    uv run --locked python scripts/manuscript_vars.py          # write the YAML
    uv run --locked python scripts/manuscript_vars.py --check  # fail on drift, unresolved
                                                                # placeholders or stray measured literals
    uv run --locked python scripts/manuscript_vars.py --inject # also write a resolved copy to
                                                                # output/manuscript/ (both PDF and HTML
                                                                # writers then render resolved text)
"""

from __future__ import annotations

import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import manuscript_vars as mv  # noqa: E402


def main(argv: list[str]) -> int:
    if argv not in ([], ["--check"], ["--inject"]):
        print(__doc__)
        return 2
    text = mv.render(mv.build(ROOT))
    target = ROOT / mv.TARGET
    if argv == ["--check"]:
        flat = mv.flatten(mv.build(ROOT))
        constants = frozenset(mv.domain_constants(ROOT))
        problems = [] if target.exists() and target.read_text(encoding="utf-8") == text else [
            "manuscript_vars.yaml is stale: run scripts/manuscript_vars.py"]
        for path in mv.manuscript_files(ROOT):
            body = path.read_text(encoding="utf-8")
            problems += [f"{path.name}: unresolved {{{{{k}}}}}" for k in mv.placeholders(body) if k not in flat]
            problems += [f"{path.name}:{line}: bare measured literal {tok}" for line, tok in mv.stray_literals(body, flat, constants=constants)]
        print("manuscript variables up to date" if not problems else "\n".join(problems))
        return 1 if problems else 0
    target.write_text(text, encoding="utf-8")
    print(f"wrote {mv.TARGET} ({len(mv.flatten(mv.build(ROOT)))} variables)")
    if argv == ["--inject"]:
        out, count = mv.inject(ROOT)
        print(f"wrote resolved manuscript to {out.relative_to(ROOT)} ({count} placeholders substituted)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
