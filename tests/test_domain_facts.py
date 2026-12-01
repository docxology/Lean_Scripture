"""Every domain constant in the manuscript is tied to a Lean declaration or a citation."""

from __future__ import annotations

import re
from pathlib import Path

import yaml

import formalization_map as fm


def _facts(root: Path) -> list[dict]:
    return yaml.safe_load((root / "data/domain_facts.yaml").read_text(encoding="utf-8"))["facts"]


def test_every_fact_has_a_source(root: Path) -> None:
    facts = _facts(root)
    assert len(facts) >= 25
    for f in facts:
        assert f.get("values"), f
        assert ("lean" in f) != ("cite" in f), f


def test_lean_sources_resolve(root: Path) -> None:
    for f in _facts(root):
        if "lean" in f:
            assert fm.locate(root / "lean", f["lean"]) is not None, f["lean"]


def test_cite_keys_exist(root: Path) -> None:
    bib = (root / "docs/manuscript/references.bib").read_text(encoding="utf-8")
    keys = set(re.findall(r"^@\w+\{([^,]+),", bib, re.M))
    for f in _facts(root):
        if "cite" in f:
            assert f["cite"] in keys, f["cite"]
