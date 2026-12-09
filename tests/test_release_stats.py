"""Release statistics: report ordering, schema and drift comparison."""

from __future__ import annotations

from src.release_stats import build_report, is_stale, render


def _measurement(tag: str, **counts: int) -> dict:
    row = {"tag": tag, "date": "2026-12-09", "modules": 113, "theorems": 1400,
           "tests": 200, "figures": 30}
    row.update(counts)
    return row


def test_build_report_sorts_by_semantic_version() -> None:
    report = build_report([
        _measurement("v0.2.10", figures=34),
        _measurement("v0.2.3", figures=31),
        _measurement("v0.2.9", figures=33),
    ])
    assert report["schema"] == 1
    assert [r["tag"] for r in report["releases"]] == ["v0.2.3", "v0.2.9", "v0.2.10"]


def test_build_report_preserves_measurement_fields() -> None:
    measurement = _measurement("v0.2.3", modules=113, theorems=1436, tests=200, figures=31)
    report = build_report([measurement])
    assert report["releases"] == [measurement]
    assert set(report["releases"][0]) == {"tag", "date", "modules", "theorems", "tests", "figures"}


def test_check_comparison_detects_stale_content() -> None:
    measurements = [_measurement("v0.2.4", figures=31), _measurement("v0.2.3", figures=31)]
    report = build_report(measurements)
    committed = render(report)
    assert committed == render(build_report(measurements))
    assert not is_stale(committed, report)
    assert is_stale(None, report)
    assert is_stale(committed + "\n", report)
    measurements[0]["theorems"] += 1
    assert committed != render(build_report(measurements))
    assert is_stale(committed, build_report(measurements))
