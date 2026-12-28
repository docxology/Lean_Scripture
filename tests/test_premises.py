"""Registry sync between Lean and PREMISES.md, and the source-level layer DAG."""

from __future__ import annotations

from pathlib import Path

import premises as pm


def _reg(root: Path) -> pm.Registry:
    return pm.registry_from_lean((root / "lean/Scripture/Audit/Layers.lean").read_text(encoding="utf-8"))


def test_registry_parse(root: Path) -> None:
    reg = _reg(root)
    assert len(reg.layers) >= 44 and "Scripture.Core.Provenance.Menger" in reg.layers
    assert set(reg.layers.values()) == {0, 1, 2, 3, 4}
    assert reg.axioms == ["Scripture.Biblical.Theology.Creation.fiat_creation"]
    assert reg.sorry == []


def test_registry_empty_text() -> None:
    reg = pm.registry_from_lean("")
    assert reg.layers == {} and reg.axioms == [] and reg.sorry == []


def test_premises_md_in_sync(root: Path) -> None:
    rows = pm.registry_from_markdown((root / "docs/PREMISES.md").read_text(encoding="utf-8"))
    assert len(rows) >= 10
    assert pm.sync_problems(_reg(root), rows) == []


def test_sync_problems_detected() -> None:
    reg = pm.Registry({}, ["X.ax"], ["X.goal"])
    rows = [pm.PremiseRow("P-A-1", "Y.ax", "axiom"), pm.PremiseRow("P-A-2", "Y.goal", "open-goal")]
    problems = pm.sync_problems(reg, rows)
    assert len(problems) == 4


def test_dag_clean(root: Path) -> None:
    assert pm.dag_violations(root / "lean", _reg(root)) == []


def test_dag_violations_detected(tmp_path: Path) -> None:
    lean = tmp_path / "lean"
    (lean / "Scripture" / "Audit").mkdir(parents=True)
    (lean / "Scripture" / "Low.lean").write_text("import Scripture.High\n", encoding="utf-8")
    (lean / "Scripture" / "High.lean").write_text("", encoding="utf-8")
    (lean / "Scripture" / "Stray.lean").write_text("", encoding="utf-8")
    (lean / "Scripture" / "Audit" / "X.lean").write_text("", encoding="utf-8")
    reg = pm.Registry({"Scripture.Low": 1, "Scripture.High": 4})
    out = pm.dag_violations(lean, reg)
    assert "unregistered module Scripture.Stray" in out
    assert any("imports higher-layer Scripture.High" in o for o in out)


def test_registry_checks_both_entry_points_and_stale_layers(tmp_path: Path) -> None:
    reg = pm.registry_from_lean("(`Scripture.A, 1), (`Scripture.A, 10), (`Scripture.B, 2)")
    (tmp_path / "Scripture/Audit").mkdir(parents=True)
    (tmp_path / "Scripture.lean").write_text("import Scripture.A\n")
    (tmp_path / "Scripture/Audit/Check.lean").write_text("import Scripture.B\n")
    (tmp_path / "Scripture/A.lean").write_text("")
    assert pm.dag_violations(tmp_path, reg) == [
        "duplicate layer entry Scripture.A", "invalid layer 10 for Scripture.A",
        "Scripture.lean does not import Scripture.B", "Scripture/Audit/Check.lean does not import Scripture.A",
        "registered module has no source file: Scripture.B",
    ]
