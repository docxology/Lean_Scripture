"""Version-source and distribution mappings for the Lean/script repository layout."""

from __future__ import annotations

import hashlib
import json
import tomllib
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]


def test_version_source_matches_pyproject() -> None:
    data = tomllib.loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
    import src
    from scripts.check_versioning import is_calver
    from src.manuscript_vars import release_section

    version = data["project"]["version"]
    assert is_calver(version) and src.__version__ == version
    headings = (ROOT / "CHANGELOG.md").read_text(encoding="utf-8").splitlines()
    assert headings.count(f"## [{version}] (planned)") == 1
    assert is_calver("2027.01.02") and is_calver("2028.02.29")
    assert not any(map(is_calver, ("2027.1.2", "2027.02.29", "0.3.0")))
    packages = tomllib.loads((ROOT / "uv.lock").read_text(encoding="utf-8"))["package"]
    assert [p["version"] for p in packages if p["name"] == data["project"]["name"]] == [
        ".".join(str(int(part)) for part in version.split("."))
    ]
    citation = yaml.safe_load((ROOT / "CITATION.cff").read_bytes())
    metadata = json.loads((ROOT / "codemeta.json").read_bytes())
    config = yaml.safe_load((ROOT / "docs/manuscript/config.yaml").read_bytes())
    pub = config["publication"]
    assert citation["version"] == metadata["version"] == version
    assert config["paper"]["version"] == pub["intended_version"] == version
    assert pub["release_status"] == "unreleased"
    assert not {"doi", "identifiers", "date-released"} & citation.keys()
    assert not {"identifier", "datePublished"} & metadata.keys()
    assert not {"doi", "version_doi", "version_record"} & pub.keys()

    archived = (ROOT / "docs/releases/v0.3.0/CITATION.cff").read_bytes()
    assert hashlib.sha256(archived).hexdigest() == "be9c6bae84b3b213df9845bc5c3eb5461327a9132b0a29e2058f18a6891e1d46"
    release = release_section(config)
    record = yaml.safe_load(archived)
    assert release["version"] == record["version"] == "0.3.0"
    assert release["version_doi"] == record["doi"]
    assert release["concept_doi"] == record["identifiers"][1]["value"]
    assert release["version_record"] == "https://zenodo.org/records/25168405"


def test_profile_declares_non_installable_equivalent_version_source() -> None:
    profile = (ROOT / "compliance_profile.yaml").read_text(encoding="utf-8")
    assert "versioning_equivalent:" in profile
    assert "source: src/__init__.py" in profile
    assert "non-installable-by-design" in profile
    standard = (ROOT / "docs" / "repository-standard.md").read_text(encoding="utf-8")
    assert "Repository-specific equivalent version mapping" in standard
