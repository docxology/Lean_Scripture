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

@pytest.mark.parametrize("row", READINGS, ids=lambda r: r["id"])
def test_all_premise_combinations(row: dict) -> None:
    """Check every seed subset and rule pair independently of the exported algorithms."""
    n, goal, seeds, rules = len(row["labels"]), row["goal"], row["seeds"], row["rules"]
    valuations = list(all_models(n, rules))
    pool = frozenset(seeds)
    choices = {frozenset(s) for k in range(len(seeds) + 1) for s in itertools.combinations(seeds, k)}

    def least(models, facts):
        allowed = [v for v in models if all(v[i] for i in facts)]
        assert allowed
        return [all(col) for col in zip(*allowed)]

    profiles = {frozenset(p["facts"]): p["model"] for p in row["profiles"]}
    assert len(profiles) == len(row["profiles"]) == 2 ** len(seeds)
    assert profiles == {s: least(valuations, s) for s in choices}
    wins = {s for s in choices if profiles[s][goal]}
    losing_removals = {pool - s for s in choices - wins}
    for key, sets in (("supports", wins), ("cuts", losing_removals)):
        minimal = {s for s in sets if not any(t < s for t in sets)}
        assert len(minimal) == len(row[key])
        assert minimal == {frozenset(xs) for xs in row[key]}
    assert all((s in losing_removals) == all(s.intersection(t) for t in row["supports"])
               for s in choices)
    pairs = {tuple(p["indices"]): p["model"] for p in row["pairs"]}
    assert len(pairs) == len(row["pairs"])
    assert pairs.keys() == set(itertools.combinations(range(len(rules)), 2))
    for key, actual in pairs.items():
        retained = [c for i, c in enumerate(rules) if i not in key]
        assert actual == least(all_models(n, retained), seeds)


@pytest.mark.parametrize("row", READINGS, ids=lambda r: r["id"])
def test_shortest_proof_depth(row: dict) -> None:
    # Relax rule heights to a fixed point, allowing several updates per pass.
    # This is independent of Lean's simultaneous rounds.
    n = len(row["labels"])
    depth = [0 if i in row["seeds"] else float("inf") for i in range(n)]
    while True:
        old = depth.copy()
        for rule in reversed(row["rules"]):
            head = rule["head"]
            depth[head] = min(depth[head], 1 + max((depth[b] for b in rule["body"]), default=0))
        if depth == old:
            break
    assert row["stages"] == [[d <= k for d in depth] for k in range(n+1)]
    assert row["stages"][-1] == row["baseline"]


def test_reading_differences() -> None:
    by_id = {r["id"]: r for r in READINGS}
    for name in ("local", "shared"):
        row = by_id[name]
        assert row["singleton"][2][row["goal"]] == (name == "local")
    assert by_id["local"]["baseline"] == by_id["shared"]["baseline"]
    assert sorted(map(len, by_id["ritual"]["cuts"])) == [1, 4]
    assert sorted(map(len, by_id["euclid"]["supports"])) == [2, 3, 3, 4]
    assert by_id["primary"]["rules"] == by_id["fallback"]["rules"]
    assert by_id["fallback"]["singleton"][4][-1] is False
    assert all(len(s) == 2 for s in by_id["witnesses"]["cuts"])


def test_editorial_fields_cannot_replace_lean_results() -> None:
    good = {"title": "Example", "note": "Gloss", "proof": "A.b", "focus": 0,
            "source": "https://example.org"}
    atlas.editorial(READINGS[0], good)
    for bad in ({"rules": []}, {"goal": 0}, {"focus": False}, {"focus": -1},
                {"source": "file:///example"}, {"note": ""}):
        with pytest.raises(ValueError):
            atlas.editorial(READINGS[0], good | bad)
    with pytest.raises(ValueError, match="duplicate"):
        atlas.yaml.load("row: A\nrow: B\n", Loader=atlas.UniqueLoader)
    with pytest.raises(ValueError, match="witness key"):
        atlas.witness(ROOT, "../other", "1", "0000000000000000")


def test_compiled_theorem_identity() -> None:
    decls = {d["name"]: d for d in atlas.load_declarations(ROOT / "data/stats/declarations.jsonl")}
    name = "Christian.Romans.hope_by_steps"
    ref = atlas.proof_link(ROOT, decls, name)
    assert ref["file"].endswith("Christian/Romans.lean")
    with pytest.raises(ValueError, match="unresolved theorem"):
        atlas.proof_link(ROOT, decls, "Christian.Romans.Missing.hope_by_steps")
    with pytest.raises(ValueError, match="unresolved theorem"):
        atlas.proof_link(ROOT, decls, "Christian.Romans.endurance")
    page = (ROOT / "docs/readings.html").read_text()
    assert 'Related theorem' in page and 'Countermodel theorem' in page
