"""Premise ledger extraction and drift check."""

from __future__ import annotations

from pathlib import Path

import pytest

import axiom_ledger as al
from tests.conftest import requires_lake

SAMPLE = """info: x.lean:1:0: LEDGER-BEGIN
| Theorem | Module | Axioms |
|---|---|---|
| `A.t1` | `A` | propext, Quot.sound |
| `A.t2` | `A` | (none) |
| `B.t3` | `B` | propext, B.premise |
LEDGER-END
"""


def test_extract_and_parse() -> None:
    rows = al.parse_rows(al.extract_block(SAMPLE))
    assert [r.theorem for r in rows] == ["A.t1", "A.t2", "B.t3"]
    assert rows[1].axioms == () and rows[2].nonstandard == ("B.premise",)
    counts = al.summarize(rows)
    assert counts["propext"] == 2 and counts["B.premise"] == 1


def test_render_mentions_nonstandard() -> None:
    md = al.render_markdown(al.parse_rows(al.extract_block(SAMPLE)))
    assert "`B.premise`" in md and "| `A.t2` | `A` | (none) |" in md


def test_render_without_nonstandard() -> None:
    md = al.render_markdown([al.Row("A.t", "A", ("propext",))])
    assert "Non-standard axioms (registered premises or tracked open goals): none" in md


@pytest.mark.parametrize(
    "text",
    ["no markers", "LEDGER-END\nLEDGER-BEGIN\n", "LEDGER-BEGIN\n| Theorem | Module | Axioms |\nLEDGER-END"],
)
def test_malformed(text: str) -> None:
    with pytest.raises(al.LedgerError):
        al.parse_rows(al.extract_block(text))


@requires_lake
def test_committed_ledger_is_current(built: Path) -> None:
    result = al.run_ledger(built)
    assert result.ok, result.output[-2000:]
    rows = al.parse_rows(al.extract_block(result.output))
    nonstd = {a for r in rows for a in r.nonstandard}
    assert nonstd == {"Scripture.Biblical.Theology.Creation.fiat_creation", "sorryAx"}
    sorry_users = [r.theorem for r in rows if "sorryAx" in r.axioms]
    assert sorry_users == ["Scripture.Biblical.Theology.Eschatology.revelation_22_20"]
    committed = (built / "docs" / "AXIOM_LEDGER.md").read_text(encoding="utf-8")
    assert committed == al.render_markdown(rows)
