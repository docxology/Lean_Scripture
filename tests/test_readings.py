"""Independent checks of every exported trial, its source binding and the offline figure."""
from __future__ import annotations

import importlib.util
import itertools
import json
from pathlib import Path

import pytest
from stats import load_domain

ROOT = Path(__file__).resolve().parents[1]
READINGS = load_domain(ROOT / "data/stats/domain.jsonl")["readings"]
SPEC = importlib.util.spec_from_file_location("readings", ROOT / "scripts/readings.py")
atlas = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(atlas)


def all_models(n, rules):
    """Enumerate interpretations independently of Lean's forward-chaining procedure."""
    for v in itertools.product((False, True), repeat=n):
        if all(v[c["head"]] or not all(v[x] for x in c["body"]) for c in rules):
            yield v


@pytest.mark.parametrize("row", READINGS, ids=lambda r: r["id"])
def test_export_matches_truth_tables(row: dict) -> None:
    n = len(row["labels"])
    rules, seeds = row["rules"], row["seeds"]
    models = list(all_models(n, rules))

    def least(vs, required):
        candidates = [v for v in vs if all(v[x] for x in required)]
        assert candidates
        return [all(column) for column in zip(*candidates)]

    assert row["baseline"] == least(models, seeds)
    assert row["baseline"][row["goal"]]
    assert row["omitSeed"] == [least(models, seeds[:i] + seeds[i + 1:]) for i in range(len(seeds))]
    assert row["singleton"] == [least(models, [i]) for i in range(n)]
    assert row["omitRule"] == [
        least(all_models(n, rules[:i] + rules[i + 1:]), seeds) for i in range(len(rules))
    ]


def test_bridge_and_common_object() -> None:
    rows = {r["id"]: r for r in READINGS}
    assert rows["gita"]["omitRule"][5] == [True] * 6 + [False] * 3
    assert rows["yoga"]["omitSeed"][2][-1] is False
    assert rows["yoga"]["omitSeed"][3][-1] is True
    assert rows["reeds"]["omitSeed"] == [[False, False]]


def test_page_matches_export_and_addresses() -> None:
    page = atlas.render(ROOT)
    assert page == (ROOT / "docs/readings.html").read_text(encoding="utf-8")
    data = page.split('<script id="data" type="application/json">')[1].split("</script>")[0]
    for base, item in zip(READINGS, json.loads(data), strict=True):
        assert all(item[key] == value for key, value in base.items())
        assert item["witnesses"] or item["source"].startswith("https://")
        lines = (ROOT / "docs" / item["file"]).read_text().splitlines()
        assert item["proof"].rsplit(".", 1)[1] in lines[item["line"] - 1]
    with pytest.raises(ValueError, match="unresolved locus"):
        atlas.witness(ROOT, "nidana", "6.1.2", "4aa415210bff5901")


def test_nidana_selection_is_addressable() -> None:
    lines = (ROOT / "data/corpus/shards/nidana.loci").read_text().splitlines()
    assert {line.split("\t")[2].split(":")[0] for line in lines} == {
        "SN 12.1", "SN 12.2", "SN 12.15", "SN 12.20", "SN 12.23", "SN 12.67"
    }
    assert len({line.split("\t")[0] for line in lines}) == len(lines)
    reeds = atlas.witness(ROOT, "nidana", "6.6.7", "4aa415210bff5901")["text"]
    assert "nāmarūpapaccayā viññāṇaṁ" in reeds and "viññāṇapaccayā nāmarūpaṁ" in reeds
