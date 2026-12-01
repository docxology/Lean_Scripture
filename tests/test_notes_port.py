"""Premise-explicit port of Benzmüller's Notes dataset (``src/notes_port.py``).

The converter runs on synthetic modules and on the vendored sources; the vendored run must
reproduce the committed Lean modules byte for byte and account for every theorem, axiom and
`oops` statement of the original.
"""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import notes_port as npt
from tests.conftest import requires_lake

ROOT = Path(__file__).resolve().parent.parent
UPSTREAM = ROOT / "data" / "upstream" / "benzmuller2026"
PORT_DIR = ROOT / "lean" / "Scripture" / "Biblical" / "Theology" / "Notes"

BASE = """/-! base -/
attribute [instance] Classical.propDecidable

/-- Counterpart of `oops` after a countermodel. -/
macro "countermodel" : tactic => `(tactic| sorry)
/-- Counterpart of `oops` on an open statement. -/
macro "openproblem" : tactic => `(tactic| sorry)

axiom i : Type                       -- worlds
@[instance] axiom iNonempty : Nonempty i
abbrev σ := i → Prop
/-- Accessibility -/
axiom R : i → i → Prop
@[inherit_doc] infix:60 " 𝗿 " => R
axiom Rrefl : ∀ x, x 𝗿 x
notation:max "⌊" ψ "⌋" => (∀ w, ψ w)
open Lean in
macro "triv" : tactic => `(tactic| trivial)
"""

THEORY = """import Notes.Base
/-- Positive -/
axiom P : σ
axiom A1 : ⌊P⌋
/-- A docstring on its own line,
spanning two lines. -/
theorem T1 : ⌊P⌋ := A1
theorem T2 (w : i) : P w := A1 w
theorem T3 [Nonempty i] : True := trivial
example (w : i) : P w ∧
    True := by countermodel
example : ⌊P⌋ := by openproblem
"""

REPORT = """== Base
== Theory
  T1               A1 P i
  T2               A1 P i
  T3               i iNonempty
"""


def synthetic() -> tuple[dict[str, str], dict[str, dict[str, list[str]]]]:
    return {"Base": BASE, "Theory": THEORY}, npt.parse_report(REPORT)


def test_parse_report_and_imports() -> None:
    sources, report = synthetic()
    assert report["Theory"]["T1"] == ["A1", "P", "i"] and report["Base"] == {}
    assert npt.imports_of(THEORY) == ["Base"]
    assert npt.closure("Theory", sources) == ["Base"]
    assert npt.axioms_of(BASE) == [("i", False), ("iNonempty", True), ("R", False), ("Rrefl", False)]
    assert npt.data_of(BASE) == ["i", "R"]


def test_split_colon() -> None:
    assert npt.split_colon(" (φ : e → σ) (x : e) : ⌊Ess φ x⌋") == (" (φ : e → σ) (x : e) ", " ⌊Ess φ x⌋")
    with pytest.raises(npt.PortError):
        npt.split_colon(" (x : e)")


def test_binders_for() -> None:
    assert npt.binders_for(["A1", "P", "Rsymm", "i", "iNonempty", "eNonempty"]) == \
        ["[Premise_A1]", "[Premise_Rsymm]", "[Nonempty i]", "[Nonempty e]"]


def test_port_base() -> None:
    sources, report = synthetic()
    out = npt.port_module("Base", sources, report)
    assert "namespace Scripture.Biblical.Theology.Notes.Base" in out and out.rstrip().endswith("end Scripture.Biblical.Theology.Notes.Base")
    assert "class D_i where\n  i : Type" in out and "export D_i (i)\nvariable [D_i]" in out
    assert "class D_R where\n  /-- Accessibility -/\n  R : i → i → Prop" in out
    assert "class Premise_Rrefl : Prop where\n  Rrefl : ∀ x, x 𝗿 x\nexport Premise_Rrefl (Rrefl)" in out
    assert "instance binder `[Nonempty i]`" in out
    assert "@[inherit_doc] scoped infix:60" in out and 'scoped notation:max "⌊"' in out
    assert 'scoped macro "triv"' in out
    assert "macro \"countermodel\"" not in out and "Counterpart of `oops`" not in out
    assert "attribute [instance] Classical.propDecidable" not in out
    assert "attribute [local instance] Classical.propDecidable" in out
    assert npt.leftovers({"Base": out}) == {}


def test_port_theory() -> None:
    sources, report = synthetic()
    out = npt.port_module("Theory", sources, report)
    assert out.startswith("import Scripture.Biblical.Theology.Notes.Base\n")
    assert "open Scripture.Biblical.Theology.Notes.Base" in out
    assert "variable [D_i] [D_R]" in out
    assert "class D_P where\n  /-- Positive -/\n  P : σ" in out
    assert "theorem T1 [Premise_A1] : ⌊P⌋ := A1" in out
    assert "theorem T2 [Premise_A1] (w : i) : P w := A1 w" in out
    assert "theorem T3 [Nonempty i] [Nonempty i] : True" in out      # injected + the original's own
    assert "/-- A docstring on its own line,\nspanning two lines. -/\ntheorem T1" in out
    assert "-- Nitpick countermodel in the original (`oops`): statement only, not asserted.\n" \
           "example (w : i) : Prop :=\n  P w ∧\n    True" in out
    assert "-- Left open in the original (`oops`): statement only, not asserted.\nexample : Prop :=\n  ⌊P⌋" in out
    assert npt.leftovers({"Theory": out}) == {}


def test_port_all_requires_report() -> None:
    sources, report = synthetic()
    assert set(npt.port_all(sources, report)) == {"Base", "Theory"}
    del report["Theory"]["T2"]
    with pytest.raises(npt.PortError):
        npt.port_all(sources, report)


def test_strip_comments_and_leftovers() -> None:
    text = "/- outer /- nested sorry -/ still -/\ntheorem t : True := trivial -- sorry here\n"
    assert "sorry" not in npt.strip_comments(text)
    assert npt.leftovers({"m": text}) == {}
    assert npt.leftovers({"m": "theorem t : False := sorry\naxiom x : Nat\n"}) == {"m": ["sorry", "axiom x"]}


def test_inventory_flags_mismatch() -> None:
    sources, report = synthetic()
    ported = npt.port_all(sources, report)
    inv = npt.inventory(sources, ported, report)
    assert inv["Theory"].binder_mismatches == [] and inv["Theory"].statements_only == 2
    assert inv["Theory"].premise_classes == 1 and inv["Theory"].signature_classes == 1
    assert inv["Base"].instance_binders == 1
    broken = dict(ported, Theory=ported["Theory"].replace("theorem T1 [Premise_A1]", "theorem T1"))
    assert npt.inventory(sources, broken, report)["Theory"].binder_mismatches == ["T1"]
    gone = dict(ported, Theory=ported["Theory"].replace("theorem T2", "theorem T2renamed"))
    assert npt.inventory(sources, gone, report)["Theory"].missing == ["T2"]


def test_build_with_leftover_fails(tmp_path: Path) -> None:
    (tmp_path / "Notes").mkdir()
    (tmp_path / "tools" / "lean-check").mkdir(parents=True)
    (tmp_path / "Notes" / "Base.lean").write_text("theorem t : False := sorry\n", encoding="utf-8")
    (tmp_path / "tools" / "axioms-report.txt").write_text("== Base\n  t sorryAx\n", encoding="utf-8")
    with pytest.raises(npt.PortError):
        npt.build(tmp_path)


def test_vendored_port_is_committed_and_complete() -> None:
    ported, summary, adapted = npt.build(UPSTREAM)
    for m, text in ported.items():
        assert (PORT_DIR / f"{m}.lean").read_text(encoding="utf-8") == text, m
    assert summary == (ROOT / "data" / "stats" / "notes_port.json").read_text(encoding="utf-8")
    s = json.loads(summary)
    assert s["modules"] == 30 and s["missing"] == [] and s["binder_mismatches"] == []
    assert s["theorems_original"] == s["theorems_ported"] == s["binder_agreement"]
    assert s["axioms_original"] == (s["axioms_as_signature_classes"] + s["axioms_as_premise_classes"]
                                    + s["axioms_as_instance_binders"])
    assert s["statements_only"] == 45 and len(adapted) == 25
    assert s["parse_agreement_examples"] == sum(text.count("\nexample") for text in adapted.values())
    first = adapted["Check_GoedelVariantHOML1.lean"]
    assert first.startswith("import Scripture.Biblical.Theology.Notes.GoedelVariantHOML1\n")
    assert "[Scripture.Biblical.Theology.Notes.GoedelVariantHOML1.D_P]" in first


@requires_lake
def test_parse_agreement_in_lean(built: Path, tmp_path: Path) -> None:
    from lake_orchestrator import check_file

    _, _, adapted = npt.build(UPSTREAM)
    name = "Check_GoedelVariantHOML1.lean"
    good = tmp_path / name
    good.write_text(adapted[name], encoding="utf-8")
    result = check_file(good, built)
    assert result.ok and not result.output.strip(), result.output[-2000:]
    bad = tmp_path / "Neg.lean"     # negative control: a statement that does not parse the same
    bad.write_text(adapted[name] + "\nexample : (⌊P E⌋) = (⌊¬ᵐ(P E)⌋) := by with_reducible rfl\n", encoding="utf-8")
    assert not check_file(bad, built).ok
