"""Generated documentation facts: rendering, drift detection and the committed docs."""

from __future__ import annotations

from pathlib import Path

import pytest

from src import doc_facts
from src.doc_facts import FactsError, blocks, render_text, stale_files, values, write

ROOT = Path(__file__).resolve().parent.parent

BLOCK = "<!-- facts\nThe library has {{lean.modules.n}} modules.\n-->\nBODY\n<!-- /facts -->"


def block(body: str) -> str:
    return BLOCK.replace("BODY", body)


def test_render_fills_the_body_from_the_template() -> None:
    text = "intro\n\n" + block("stale text") + "\n\noutro\n"
    out = render_text(text, {"lean.modules.n": "175"})
    assert out == "intro\n\n" + block("The library has 175 modules.") + "\n\noutro\n"
    assert render_text(out, {"lean.modules.n": "175"}) == out
    assert blocks(out) == 1


def test_unknown_variable_is_an_error() -> None:
    with pytest.raises(FactsError, match="lean.nonexistent"):
        render_text("<!-- facts\n{{lean.nonexistent}}\n-->\nx\n<!-- /facts -->", {})


def test_text_outside_blocks_is_untouched() -> None:
    text = "No block here: {{lean.modules.n}} stays literal.\n"
    assert render_text(text, {"lean.modules.n": "175"}) == text
    assert blocks(text) == 0


def test_stale_and_write_round_trip(tmp_path: Path) -> None:
    doc = tmp_path / "README.md"
    doc.write_text(block("The library has 113 modules.") + "\n", encoding="utf-8")
    flat = {"lean.modules.n": "175"}
    assert stale_files(tmp_path, flat) == ["README.md"]
    assert write(tmp_path, flat) == ["README.md"]
    assert "175 modules" in doc.read_text(encoding="utf-8")
    assert stale_files(tmp_path, flat) == []
    assert write(tmp_path, flat) == []


def test_release_identifiers_are_variables() -> None:
    flat = values(ROOT)
    assert flat["release.version"]
    assert flat["toolchain.lean"].startswith("v4.")
    assert {"release.repository", "release.concept_doi", "release.version_doi", "release.version_record"} <= set(flat)


def test_tradition_counts_sum_to_the_library(tmp_path: Path) -> None:
    flat = values(ROOT)
    modules = sum(int(v.replace(",", "")) for k, v in flat.items() if k.startswith("trad.") and k.endswith(".modules"))
    theorems = sum(int(v.replace(",", "")) for k, v in flat.items() if k.startswith("trad.") and k.endswith(".theorems"))
    assert str(modules) == flat["lean.modules.n"].replace(",", "")
    assert theorems <= int(flat["lean.theorems"].replace(",", ""))
    stats = tmp_path / "data" / "stats"
    stats.mkdir(parents=True)
    (stats / "declarations.jsonl").write_text(
        '{"module": "Scripture.Jain.A", "kind": "theorem", "generated": false}\n\n'
        '{"module": "Scripture.Jain.A", "kind": "theorem", "generated": true}\n'
        '{"module": "Scripture.Jain.B", "kind": "def", "generated": false}\n', encoding="utf-8")
    assert doc_facts.tradition_values(tmp_path) == {"trad.Jain.modules": "2", "trad.Jain.theorems": "1"}


def test_committed_docs_are_current() -> None:
    flat = values(ROOT)
    assert stale_files(ROOT, flat) == []
    assert sum(blocks((ROOT / rel).read_text(encoding="utf-8")) for rel in doc_facts.DOC_FILES
               if (ROOT / rel).exists()) > 0


def test_main_check_passes_on_the_committed_tree(capsys: pytest.CaptureFixture[str]) -> None:
    assert doc_facts.main(["--check"]) == 0
    assert "up to date" in capsys.readouterr().out


def test_main_reports_a_drifted_copy(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    """A failing control: one rendered number changed in a copy of the documentation is caught."""
    flat = values(ROOT)
    for rel in doc_facts.DOC_FILES:
        src = ROOT / rel
        if src.exists():
            dst = tmp_path / rel
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text(src.read_text(encoding="utf-8"), encoding="utf-8")
    readme = tmp_path / "README.md"
    text = readme.read_text(encoding="utf-8")
    modules = flat["lean.modules.n"]
    drifted = text.replace(f"{modules} registered modules", f"{int(modules) + 1} registered modules", 1)
    assert drifted != text
    readme.write_text(drifted, encoding="utf-8")
    assert stale_files(tmp_path, flat) == ["README.md"]
