"""Tradition depth check (HANDOFF.md §9): every pinned shard's locus depth
equals ``Tradition.unitDepth`` from ``lean/Scripture/Core/Corpus/Tradition.lean``.

Source of truth
---------------
The expected depth is *parsed* from the Lean definition itself — the
``def Tradition.unitDepth`` pattern-matching block — and evaluated with
first-match-wins semantics exactly like Lean's equation compiler.  This is
the cleanest deterministic source of truth available without a build:

- the value lives only in the Lean source; no committed artefact (stats,
  lock files) carries it, and ``.olean``/``.ilean`` would require a ``lake``
  build whose internal format is not a stable interface;
- nothing is hard-coded here, so the test stays tied to the definition: if
  ``unitDepth`` changes, the test follows it and fails whenever the
  committed shards no longer agree with it.

The shard loci are read from the committed ``data/corpus/shards/<name>.loci``
files (``locus<TAB>hash<TAB>ref`` lines, one per source unit); a locus depth
is the number of dot-separated components, which ``Scripture.Core.Corpus.Locus``
constrains to positive integers (``unitPath.all (· > 0)``).  Shard traditions
come from ``data/corpus/shards/index.json`` and are cross-checked against the
pins in ``data/upstream/sources.yaml``.

Deterministic and fast: plain file reads, no lake build, no network.
"""

from __future__ import annotations

import json
import re
from pathlib import Path

import pytest
import yaml

ROOT = Path(__file__).resolve().parent.parent
SHARDS = ROOT / "data" / "corpus" / "shards"
SOURCES_YAML = ROOT / "data" / "upstream" / "sources.yaml"
TRADITION_LEAN = ROOT / "lean" / "Scripture" / "Core" / "Corpus" / "Tradition.lean"

# One Lean equation line: `| .<family> [<canon> | _] => <depth>` (comments stripped).
_EQ_RE = re.compile(r"\|\s*\.(\w+)(?:\s+\.(\w+)|\s+_)?\s*=>\s*(\d+)")


def _parse_unit_depth() -> list[tuple[str, str | None, int]]:
    """Return ``(family, canon_or_None, depth)`` equations in file order.

    ``canon_or_None is None`` is the wildcard ``_`` case.  Mirrors the
    ``def Tradition.unitDepth`` block; any deviation from its shape raises.
    """
    lines = TRADITION_LEAN.read_text(encoding="utf-8").splitlines()
    starts = [i for i, ln in enumerate(lines) if ln.startswith("def Tradition.unitDepth")]
    assert len(starts) == 1, f"expected exactly one `def Tradition.unitDepth`, found {len(starts)}"
    equations: list[tuple[str, str | None, int]] = []
    for ln in lines[starts[0] + 1:]:
        if not ln.lstrip().startswith("|"):
            break
        body = ln.split("--", 1)[0].strip()  # comments follow the value
        m = _EQ_RE.fullmatch(body)
        assert m is not None, f"unparseable unitDepth equation: {ln!r}"
        equations.append((m.group(1), m.group(2), int(m.group(3))))
    assert equations, "no unitDepth equations parsed"
    return equations


def _unit_depth(equations: list[tuple[str, str | None, int]], tradition: str) -> int:
    """First-match-wins evaluation of the parsed equations for ``family/canon``."""
    family, _, canon = tradition.partition("/")
    for fam, c, depth in equations:
        if fam == family and (c is None or c == canon):
            return depth
    raise AssertionError(f"Tradition.unitDepth has no equation for tradition {tradition!r}")


def _shard_entries() -> list[dict]:
    return json.loads((SHARDS / "index.json").read_text(encoding="utf-8"))["shards"]


def _locus_depths(name: str) -> tuple[set[int], int]:
    """Depths and unit count of the committed loci file of one shard."""
    path = SHARDS / f"{name}.loci"
    assert path.exists(), f"missing locus index {path}"
    depths: set[int] = set()
    count = 0
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        locus = line.split("\t", 1)[0]
        parts = locus.split(".")
        assert all(p.isdigit() and int(p) > 0 for p in parts), \
            f"{name}: malformed locus {locus!r}"
        depths.add(len(parts))
        count += 1
    assert count > 0, f"{name}: empty locus index"
    return depths, count


_SHARDS = _shard_entries()


@pytest.mark.parametrize("shard", _SHARDS, ids=lambda s: s["name"])
def test_shard_locus_depth_matches_unit_depth(shard: dict) -> None:
    tradition = shard["tradition"]
    assert "/" in tradition, f"{shard['name']}: tradition {tradition!r} is not family/canon"
    expected = _unit_depth(_parse_unit_depth(), tradition)
    depths, _ = _locus_depths(shard["name"])
    assert len(depths) == 1, \
        f"{shard['name']}: mixed locus depths {sorted(depths)}; expected uniform {expected}"
    (actual,) = depths
    assert actual == expected, \
        f"{shard['name']}: locus depth {actual} != Tradition.unitDepth {expected} for {tradition}"


def test_tradition_records_agree_between_index_and_pins() -> None:
    """index.json and sources.yaml must record the same tradition per shard."""
    spec = yaml.safe_load(SOURCES_YAML.read_text(encoding="utf-8"))
    pinned = {s["name"]: s["tradition"] for s in spec["shards"]}
    indexed = {s["name"]: s["tradition"] for s in _SHARDS}
    assert pinned == indexed