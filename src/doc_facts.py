"""Generated fact blocks in the repository's Markdown documentation.

The README and the documentation hub state counts that move every release
(modules, declarations, theorems, shards, tests) and the release's own
identifiers (version, DOIs).  Typed by hand they drift; here they are rendered
from the same flattened variables the manuscript uses (``src/manuscript_vars.py``),
which include the release identifiers of ``docs/manuscript/config.yaml``.

A block is an HTML comment holding the template, followed by its rendered text::

    <!-- facts
    The library has {{lean.modules.n}} registered modules.
    -->
    The library has 175 registered modules.
    <!-- /facts -->

GitHub shows only the rendered text.  ``scripts/doc_facts.py`` rewrites every
rendered body; ``--check`` fails when a body has drifted from its template or a
template names a variable that does not exist.
"""

from __future__ import annotations

import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

from src import manuscript_vars

ROOT = Path(__file__).resolve().parent.parent

#: Documentation files that may carry fact blocks, relative to the repository root.
DOC_FILES = (
    "README.md",
    "docs/README.md",
    "docs/FINDINGS.md",
    "docs/HANDOFF.md",
)

BLOCK_RE = re.compile(r"<!-- facts\n(?P<template>.*?)\n-->\n(?P<body>.*?)<!-- /facts -->", re.S)


class FactsError(ValueError):
    """A template names a variable that is not defined."""


def tradition_values(root: Path) -> dict[str, str]:
    """Registered modules and authored theorems per top-level namespace (``Scripture.<Tradition>``)."""
    modules: dict[str, set[str]] = defaultdict(set)
    theorems: Counter[str] = Counter()
    with (root / "data" / "stats" / "declarations.jsonl").open(encoding="utf-8") as fh:
        for line in fh:
            if not line.strip():
                continue
            row = json.loads(line)
            tradition = row["module"].split(".")[1]
            modules[tradition].add(row["module"])
            if row["kind"] == "theorem" and not row["generated"]:
                theorems[tradition] += 1
    flat: dict[str, str] = {}
    for tradition, mods in modules.items():
        flat[f"trad.{tradition}.modules"] = manuscript_vars.num(len(mods))
        flat[f"trad.{tradition}.theorems"] = manuscript_vars.num(theorems[tradition])
    return flat


def values(root: Path = ROOT) -> dict[str, str]:
    """Every variable a fact block may name: the manuscript's variables and the per-tradition counts."""
    return manuscript_vars.flatten(manuscript_vars.build(root)) | tradition_values(root)


def render_text(text: str, flat: dict[str, str]) -> str:
    """``text`` with every fact block's body re-rendered from its template."""

    def rerender(match: re.Match[str]) -> str:
        template = match.group("template")
        missing = sorted({key for key in manuscript_vars.placeholders(template) if key not in flat})
        if missing:
            raise FactsError(f"unknown fact variables: {', '.join(missing)}")
        body = manuscript_vars.substitute(template, flat)
        return f"<!-- facts\n{template}\n-->\n{body}\n<!-- /facts -->"

    return BLOCK_RE.sub(rerender, text)


def blocks(text: str) -> int:
    """How many fact blocks ``text`` holds."""
    return len(BLOCK_RE.findall(text))


def stale_files(root: Path, flat: dict[str, str]) -> list[str]:
    """The documentation files whose fact blocks differ from their rendering."""
    stale = []
    for rel in DOC_FILES:
        path = root / rel
        if path.exists():
            text = path.read_text(encoding="utf-8")
            if render_text(text, flat) != text:
                stale.append(rel)
    return stale


def write(root: Path, flat: dict[str, str]) -> list[str]:
    """Re-render every documentation file in place; returns the files that changed."""
    changed = []
    for rel in DOC_FILES:
        path = root / rel
        if path.exists():
            text = path.read_text(encoding="utf-8")
            rendered = render_text(text, flat)
            if rendered != text:
                path.write_text(rendered, encoding="utf-8")
                changed.append(rel)
    return changed


def main(argv: list[str] | None = None, root: Path = ROOT) -> int:
    """Re-render the fact blocks, or with ``--check`` fail when any is stale."""
    args = sys.argv[1:] if argv is None else list(argv)
    try:
        flat = values(root)
        if args == ["--check"]:
            stale = stale_files(root, flat)
            if stale:
                print("documentation facts stale: run scripts/doc_facts.py (" + ", ".join(stale) + ")")
                return 1
            print("documentation facts up to date")
            return 0
        changed = write(root, flat)
    except FactsError as exc:
        print(exc)
        return 1
    print("rewrote " + ", ".join(changed) if changed else "documentation facts already current")
    return 0
