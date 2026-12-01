"""Figures render from the committed statistics and match the manuscript's references."""

from __future__ import annotations

import json
import re
from pathlib import Path

import figures as fg


def test_label_ink() -> None:
    assert fg.label_ink("#f2a600") == "#0b0b0b"
    assert fg.label_ink("#257de0") == "#ffffff"


def test_module_graph_respects_layers(root: Path) -> None:
    layers, edges = fg.module_graph(root / "lean")
    ev = json.loads((root / "data/evidence.json").read_text(encoding="utf-8"))["measured"]
    assert len(layers) == ev["lean"]["registered_modules"] and edges
    assert all(layers[a] <= layers[b] for a, b in edges)
    assert fg.short("Scripture.Core.Logic.FDE") == "Core·Logic.FDE"


def test_build_all(root: Path, tmp_path: Path) -> None:
    paths = fg.build_all(root, tmp_path)
    assert len(paths) == len(fg.FIGURES) >= 12
    assert all(p.exists() and p.stat().st_size > 10_000 for p in paths)
    registry = json.loads((tmp_path / "figure_registry.json").read_text(encoding="utf-8"))
    assert {p.name for p in paths} == {r["filename"] for r in registry.values()}
    manuscript = "\n".join(p.read_text(encoding="utf-8") for p in (root / "docs/manuscript").glob("*.md"))
    referenced = set(re.findall(r"\{#(fig:[\w-]+)", manuscript))
    assert referenced == set(registry)
    for label, entry in registry.items():
        assert entry["metadata"]["alt_text"] and entry["label"] == label
