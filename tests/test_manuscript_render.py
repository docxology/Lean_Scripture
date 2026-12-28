"""Interoperability between the deterministic manuscript and the Template pipeline."""
import json
from pathlib import Path

import pytest

from scripts import check_manuscript as book


def test_render_is_complete_and_not_a_second_chapter(root: Path, tmp_path: Path) -> None:
    manifest = book.render(root, tmp_path)
    assert set(manifest["outputs"]) == {"complete.md", "manuscript.html"}
    assert all(c["status"] != "fail" for c in book.check_render(root, tmp_path))
    assert (tmp_path / "complete.md").read_text().count("{#fig:comparisons ") == 1
    assert "](../figures/comparisons.png)" in (tmp_path / "complete.md").read_text()
    target = tmp_path / "render_manifest.json"
    for field in ("sources", "outputs", "config", "bibliography"):
        target.write_text(json.dumps({**manifest, field: {}}))
        assert any(c["status"] == "fail" for c in book.check_render(root, tmp_path))
    target.write_text(json.dumps(manifest))
    (tmp_path / "complete.md").write_text("incomplete")
    assert any(c["status"] == "fail" for c in book.check_render(root, tmp_path))


def test_previous_aggregate_requires_matching_receipt(root: Path, tmp_path: Path) -> None:
    manifest = book.render(root, tmp_path)
    old = tmp_path / "_combined_manuscript.md"
    old.write_text("keep my changes")
    with pytest.raises(ValueError, match="preserve"):
        book.render(root, tmp_path)
    assert old.read_text() == "keep my changes"
    old.write_bytes((tmp_path / "complete.md").read_bytes())
    manifest["outputs"][old.name] = manifest["outputs"].pop("complete.md")
    (tmp_path / "render_manifest.json").write_text(json.dumps(manifest))
    book.render(root, tmp_path)
    assert not old.exists()
    backup, = (tmp_path / "legacy").glob("*.md")
    assert backup.read_bytes() == (tmp_path / "complete.md").read_bytes()
