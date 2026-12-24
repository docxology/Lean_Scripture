"""Gate 4: the kernel decides whether a proposed formalization is accepted."""

from __future__ import annotations

from pathlib import Path

import pytest

import candidate_gate as cg
from tests.conftest import requires_lake

FIX = Path(__file__).resolve().parent / "fixtures"


def test_declared_theorems_namespaced() -> None:
    src = "namespace N\n@[simp] theorem a : True := trivial\nprivate theorem b : True := trivial\nend N\n"
    assert cg.declared_theorems(src) == ["N.a", "N.b"]
    assert cg.declared_theorems("theorem c : True := trivial") == ["c"]


def test_declared_theorems_modifiers_and_attributes() -> None:
    src = (
        "@[simp,\n  norm_cast]\n"
        "protected\n"
        "theorem a : True := trivial\n"
        "/- theorem hidden_in_block_comment -/\n"
        "-- theorem hidden_in_line_comment\n"
        "namespace Outer\n"
        "section\n"
        "protected theorem b : True := trivial\n"
        "end\n"
        "namespace Inner\n"
        "@[simp] protected theorem c : True := trivial\n"
        "end Inner\n"
        "end Outer\n"
    )
    assert cg.declared_theorems(src) == ["a", "Outer.b", "Outer.Inner.c"]


def test_declared_theorems_char_literal_and_raw_string() -> None:
    char_src = (
        "theorem good : True := trivial\n"
        "def q1 := '\"'\n"
        "theorem bad : 1 = 2 := sorry\n"
        "def q2 := '\"'\n"
    )
    assert cg.declared_theorems(char_src) == ["good", "bad"]
    escape_src = (
        "theorem x : True := trivial\n"
        "def quote := '\\''\n"
        "def emoji := '\\u{1F600}'\n"
        "theorem y : True := trivial\n"
    )
    assert cg.declared_theorems(escape_src) == ["x", "y"]
    raw_src = (
        "theorem good : True := trivial\n"
        "def s := r\"\\\"\n"
        "theorem bad : 1 = 2 := sorry\n"
        "def t := r\"\\\"\"\n"
    )
    assert cg.declared_theorems(raw_src) == ["good", "bad"]
    hashed_raw_src = (
        "theorem x : True := trivial\n"
        "def s := r#\"a\"b\"#\n"
        "theorem y : True := trivial\n"
    )
    assert cg.declared_theorems(hashed_raw_src) == ["x", "y"]


def test_declared_theorems_identifier_prime_and_guillemets() -> None:
    src = "theorem a' : True := trivial\ntheorem «b c» : True := trivial\n"
    assert cg.declared_theorems(src) == ["a'", "«b c»"]


def test_with_audit() -> None:
    assert cg.with_audit("x", ["N.a"]).endswith("#print axioms N.a\n")


def test_parse_axioms() -> None:
    out = (
        "'N.a' depends on axioms: [propext, sorryAx]\n"
        "'N.b' does not depend on any axioms\n"
        "'_private._stdin.0.Foo.secret' does not depend on any axioms\n"
    )
    assert cg.parse_axioms(out) == {"N.a": ["propext", "sorryAx"], "N.b": [], "Foo.secret": []}


@pytest.mark.parametrize(
    "output, code, thms, accepted, reason",
    [
        ("'N.a' depends on axioms: [propext]", 0, ["N.a"], True, None),
        ("'N.a' depends on axioms: [sorryAx]", 0, ["N.a"], False, "uses sorry"),
        ("'N.a' depends on axioms: [N.x]", 0, ["N.a"], False, "unregistered"),
        ("error: boom", 1, ["N.a"], False, "does not elaborate"),
        # Lean 4.35 format, even when the exit code is 0
        ("C.lean:3:2: error(lean.unknownIdentifier): x\n'N.a' depends on axioms: [propext]", 0, ["N.a"], False,
         "does not elaborate"),
        ("'N.a' depends on axioms: [propext]\n-- terror: not an error marker", 0, ["N.a"], True, None),
        ("", 0, [], False, "no theorem"),
        ("", 0, ["N.a"], False, "no axiom report"),
        ("", 127, ["N.a"], False, "lake not available"),
    ],
)
def test_judge(output: str, code: int, thms: list[str], accepted: bool, reason: str | None) -> None:
    v = cg.judge(output, code, thms, frozenset())
    assert v.accepted is accepted
    if reason:
        assert any(reason in r for r in v.reasons)


def test_judge_allowance() -> None:
    v = cg.judge("'N.a' depends on axioms: [N.x]", 0, ["N.a"], frozenset({"N.x"}))
    assert v.accepted


@requires_lake
@pytest.mark.parametrize(
    "name, accepted",
    [("GoodCandidate", True), ("SorryCandidate", False), ("AxiomCandidate", False),
     ("BrokenCandidate", False), ("ProtectedGoodCandidate", True), ("ProtectedSorryCandidate", False),
     ("PrivateGoodCandidate", True), ("PrivateSorryCandidate", False),
     ("CharLiteralGoodCandidate", True), ("CharLiteralSorryCandidate", False),
     ("RawStringGoodCandidate", True), ("RawStringSorryCandidate", False)],
)
def test_fixtures(built: Path, name: str, accepted: bool) -> None:
    assert cg.check_candidate(FIX / f"{name}.lean", root=built).accepted is accepted


@requires_lake
@pytest.mark.parametrize(
    "name", ["PrivateSorryCandidate", "CharLiteralSorryCandidate", "RawStringSorryCandidate"]
)
def test_sorry_fixtures_report_sorry_not_missing_audit(built: Path, name: str) -> None:
    verdict = cg.check_candidate(FIX / f"{name}.lean", root=built)
    assert not verdict.accepted
    assert any("hidden_gap uses sorry" in reason for reason in verdict.reasons)
    assert not any("no axiom report" in reason for reason in verdict.reasons)
