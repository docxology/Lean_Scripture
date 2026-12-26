"""Version-source and distribution mappings for the Lean/script repository layout."""

from __future__ import annotations

import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def test_version_source_matches_pyproject() -> None:
    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    assert data["project"]["version"] == "0.3.0"
    import src

    assert src.__version__ == data["project"]["version"]


def test_profile_declares_non_installable_equivalent_version_source() -> None:
    profile = (ROOT / "compliance_profile.yaml").read_text(encoding="utf-8")
    assert "versioning_equivalent:" in profile
    assert "source: src/__init__.py" in profile
    assert "non-installable-by-design" in profile
    standard = (ROOT / "docs" / "repository-standard.md").read_text(encoding="utf-8")
    assert "Repository-specific equivalent version mapping" in standard
