"""Gate 4 revision loops: round discovery, convergence, summary, drift, logging."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import gate4_loop as gl

# Mirrors the record shape src/gate4_log.py produces: a top-level verdict plus a
# ``checker`` sub-dict; ``elapsed_s`` (top) and ``commit`` (in checker) are volatile.
CHECKER = {"lean": "4.35.0", "gate": "src/candidate_gate.py",
           "gate_sha256": "0" * 64, "commit": "deadbeef"}


def _rec(round_: int, cid: str, verdict: str, **extra) -> dict:
    rec = {"round": round_, "id": cid, "verdict": verdict, "categories": [], "reasons": [],
           "theorems": [], "axioms": {}, "anchors": [], "checker": dict(CHECKER)}
    rec.update(extra)
    return rec


# --- round discovery --------------------------------------------------------

def test_round_dirs_numeric_order(tmp_path: Path) -> None:
    for n in (2, 10, 1):
        (tmp_path / f"round{n}").mkdir()
    (tmp_path / "round1" / "x.lean").write_text("", encoding="utf-8")
    (tmp_path / "notaround").mkdir()
    assert [d.name for d in gl.round_dirs(tmp_path)] == ["round1", "round2", "round10"]


def test_round_dirs_missing_dir(tmp_path: Path) -> None:
    assert gl.round_dirs(tmp_path / "nope") == []


# --- convergence ------------------------------------------------------------

def test_convergence_revision_accepted() -> None:
    conv = gl.convergence([_rec(1, "a", "rejected"), _rec(2, "a", "accepted")])
    assert conv["all_converged"] is True
    a = conv["per_candidate"]["a"]
    assert a["accepted_at_round"] == 2
    assert a["trajectory"] == ["R1:rejected", "R2:accepted"]
    assert a["converged"] is True


def test_convergence_still_rejected() -> None:
    conv = gl.convergence([_rec(1, "a", "rejected"), _rec(2, "a", "rejected")])
    assert conv["all_converged"] is False
    assert conv["per_candidate"]["a"]["accepted_at_round"] is None
    assert conv["per_candidate"]["a"]["converged"] is False


def test_convergence_empty() -> None:
    assert gl.convergence([])["all_converged"] is False


def test_convergence_orders_interleaved_ids() -> None:
    records = [_rec(2, "b", "accepted"), _rec(1, "a", "rejected"),
               _rec(2, "a", "accepted"), _rec(1, "b", "rejected")]
    conv = gl.convergence(records)
    assert conv["per_candidate"]["a"]["trajectory"] == ["R1:rejected", "R2:accepted"]
    assert conv["per_candidate"]["b"]["trajectory"] == ["R1:rejected", "R2:accepted"]
    assert conv["all_converged"] is True


def test_retraction_and_recovery() -> None:
    rows = [_rec(1, "x", "accepted"), _rec(2, "x", "rejected")]
    assert gl.convergence(rows)["per_candidate"]["x"]["accepted_at_round"] is None
    rows.append(_rec(3, "x", "accepted"))
    assert gl.convergence(rows)["per_candidate"]["x"]["accepted_at_round"] == 3


def test_loop_drift_binds_source_and_round(tmp_path: Path) -> None:
    rec = _rec(1, "x", "accepted", source_sha256="abc")
    assert gl.loop_drift([rec], [dict(rec, elapsed_s=0.5)]) == []
    for change in ({"source_sha256": "def"}, {"checker": {"lean": "other"}}, {"new_field": None}):
        assert gl.loop_drift([rec], [dict(rec, **change)])
    assert gl.loop_drift([rec, rec], [rec])
    assert gl.g4.drift([rec], [rec, rec])
    with pytest.raises(ValueError, match="duplicate"):
        gl.convergence([rec, rec])
    (tmp_path / "round1").mkdir()
    assert len(gl.checked_rounds(tmp_path)) == 1
    (tmp_path / "round3").mkdir()
    with pytest.raises(ValueError, match="round2"):
        gl.checked_rounds(tmp_path)


# --- summary ----------------------------------------------------------------

def test_summarize_loop_round_stats() -> None:
    records = [_rec(1, "a", "rejected"), _rec(1, "b", "accepted"), _rec(2, "a", "accepted")]
    s = gl.summarize_loop(records)
    assert s["schema"] == gl.SCHEMA
    assert s["records"] == 3
    assert s["rounds"] == [
        {"round": 1, "candidates": 2, "accepted": 1, "rejected": 1},
        {"round": 2, "candidates": 1, "accepted": 1, "rejected": 0},
    ]


# --- logging ----------------------------------------------------------------

def test_write_and_read_loop_log(tmp_path: Path) -> None:
    gl.write_loop([_rec(1, "a", "rejected"), _rec(2, "a", "accepted")], tmp_path)
    assert (tmp_path / "log.jsonl").exists()
    read_back = gl.read_loop_log(tmp_path)
    assert [(r["round"], r["id"], r["verdict"]) for r in read_back] == [
        (1, "a", "rejected"), (2, "a", "accepted")]
    summary = json.loads((tmp_path / "summary.json").read_text(encoding="utf-8"))
    assert summary["convergence"]["all_converged"] is True


def test_read_loop_log_missing(tmp_path: Path) -> None:
    assert gl.read_loop_log(tmp_path / "nope") == []


def test_stable_record_tags_round_and_drops_volatile() -> None:
    tagged = gl.stable_record(_rec(1, "a", "rejected", elapsed_s=1.25))
    assert tagged["round"] == 1
    assert "elapsed_s" not in tagged          # top-level timing dropped
    assert "commit" not in tagged["checker"]  # checker commit dropped
    assert tagged["checker"]["lean"] == "4.35.0"


# --- drift ------------------------------------------------------------------

def test_loop_drift_identical() -> None:
    assert gl.loop_drift([_rec(1, "a", "rejected")], [_rec(1, "a", "rejected")]) == []


def test_loop_drift_verdict_change() -> None:
    problems = gl.loop_drift([_rec(1, "a", "rejected")], [_rec(1, "a", "accepted")])
    assert problems and any("verdict drifted" in p for p in problems)


def test_loop_drift_new_and_disappeared() -> None:
    problems = gl.loop_drift([_rec(1, "a", "rejected")], [_rec(1, "b", "accepted")])
    assert any("disappeared" in p for p in problems)
    assert any("new in a fresh run" in p for p in problems)