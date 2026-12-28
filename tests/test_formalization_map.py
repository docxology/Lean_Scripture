"""Every specification claim maps to an existing declaration; the committed map is current."""

from __future__ import annotations

from pathlib import Path

import formalization_map as fm


def test_no_missing_declarations(root: Path) -> None:
    found, missing = fm.anchors(root / "lean")
    assert missing == []
    assert len(found) == len(fm.CLAIMS)
    for anchor in found:
        line = (root / anchor.path).read_text(encoding="utf-8").splitlines()[anchor.line - 1]
        assert line.strip() and (anchor.name.split(".")[-1] in line or line.lstrip().startswith("@[")), anchor
    assert {a.layer for a in found} == {"L0", "L1", "L2", "L3", "L4"}


def test_committed_map_current(root: Path) -> None:
    found, _ = fm.anchors(root / "lean")
    assert (root / "docs/FORMALIZATION_MAP.md").read_text(encoding="utf-8") == fm.render(found)


def test_locate_unknown(root: Path) -> None:
    assert fm.locate(root / "lean", "Scripture.Nowhere.nothing") is None
