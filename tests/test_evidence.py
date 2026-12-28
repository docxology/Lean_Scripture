"""Measured evidence: parsers, aggregation, and drift of data/evidence.json."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import evidence as ev
from tests.conftest import requires_lake

BUILD = "info: Gate 0 ok: 37 registered modules, x\ninfo: Gates 2–3 ok: 4397 declarations audited; y\n"


def test_lean_stats(root: Path) -> None:
    s = ev.lean_stats(root / "lean")
    from premises import registry_from_lean

    reg = registry_from_lean((root / "lean/Scripture/Audit/Layers.lean").read_text(encoding="utf-8"))
    assert s["registered_modules"] == len(reg.layers) >= 44
    assert sum(r["modules"] for r in s["per_layer"].values()) == s["registered_modules"]
    assert s["theorems"] == sum(r["theorems"] for r in s["per_layer"].values())
    assert s["theorems"] > 200 and s["lean_lines"] > 4000


def test_comments_are_not_declarations(tmp_path: Path) -> None:
    (tmp_path / "Scripture" / "Audit").mkdir(parents=True)
    (tmp_path / "Scripture" / "Audit" / "Layers.lean").write_text("(`Scripture.X, 1)\n", encoding="utf-8")
    (tmp_path / "Scripture" / "X.lean").write_text(
        "/-! module doc\ntheorem in prose\n-/\n/-- doc\nexample in prose -/\ntheorem a : True := trivial\n"
        "-- theorem commented out\nexample : True := trivial\n", encoding="utf-8")
    (tmp_path / "Scripture.lean").write_text("", encoding="utf-8")
    s = ev.lean_stats(tmp_path)
    assert s["theorems"] == 1 and s["examples"] == 1


def test_authored_names(root: Path) -> None:
    path = root / "data/stats/declarations.jsonl"
    names = {json.loads(line)["name"].split(".")[-1] for line in path.read_text().splitlines()}
    assert "congr_simp" not in names
    assert {"eq_nil_of_subset_twoΔ", "eq_distinguished_imp", "eq_of_mem_replicate",
            "eq_ax_or_botL_of_weight_le_one"} <= names


def test_gate_stats() -> None:
    assert ev.gate_stats(BUILD) == {"gate0_registered_modules": 37, "declarations_audited": 4397}
    with pytest.raises(ValueError):
        ev.gate_stats("nothing")


def test_ledger_stats() -> None:
    md = "| `A.t` | `A` | propext, X.ax |\n| `A.u` | `A` | (none) |\n"
    assert ev.ledger_stats(md) == {"layer4_entries": 2, "axiom_usage": {"X.ax": 1, "propext": 1}}


def test_citation_stats() -> None:
    md = "| 1 | a | VERIFIED | x |\n| 2a | b | PARTIAL | y |\n| 2b | c | VERIFIED | z |\n"
    assert ev.citation_stats(md) == {
        "items": 2, "verified_items": 1, "partial_items": 1, "rows": 3, "partial_rows": 1}


def test_render_and_coverage() -> None:
    text = ev.render({"a": 1}, {"tests_passed": 3, "coverage_percent": 99.0})
    payload = json.loads(text)
    assert payload["measured"] == {"a": 1} and payload["python"]["tests_passed"] == 3
    assert "python" not in json.loads(ev.render({"a": 1}))
    assert ev.coverage_percent({"totals": {"percent_covered": 99.6123}}) == 99.6


def test_drift_detects_stale_python() -> None:
    facts = {"a": 1}
    fresh = {"tests_passed": 3, "coverage_percent": 99.0}
    committed = json.loads(ev.render(facts, fresh))
    assert ev.drift(committed, facts, fresh) == []
    stale_tests = dict(committed, python={"tests_passed": 2, "coverage_percent": 99.0})
    assert ev.drift(stale_tests, facts, fresh) == ["python"]
    stale_coverage = dict(committed, python={"tests_passed": 3, "coverage_percent": 98.0})
    assert ev.drift(stale_coverage, facts, fresh) == ["python"]
    assert ev.drift(json.loads(ev.render(facts)), facts, fresh) == ["python"]


def test_collect_static_parts(root: Path) -> None:
    facts = ev.collect(root, BUILD)
    committed = json.loads((root / "data/evidence.json").read_text(encoding="utf-8"))["measured"]
    for key in ("lean", "ledger", "citations", "corpus_units", "bibliography_entries",
                "formalization_map_claims", "shards", "trials"):
        assert facts[key] == committed[key], key
    assert facts["citations"]["items"] == 28


def test_shard_stats(root: Path) -> None:
    sh = ev.shard_stats(root / "data/corpus/shards/index.json")
    assert 0 < sh["distinct_uids"] < sh["total_units"]
    assert sh["total_units"] == sum(v["units"] for v in sh["by_shard"].values())
    assert sh["total_source_units"] == sum(v["source_units"] for v in sh["by_shard"].values())
    assert sh["by_shard"]["quran"]["nfc_changes"] > 0   # recorded, never applied (verbatim shard)


@requires_lake
def test_gate_numbers_current(built: Path) -> None:
    from lake_orchestrator import run_lake

    out = run_lake(["build"], built).output
    committed = json.loads((built / "data/evidence.json").read_text(encoding="utf-8"))["measured"]
    assert ev.gate_stats(out) == committed["gates"]
