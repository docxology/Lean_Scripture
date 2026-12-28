"""Independent model and source checks for paired readings."""
from copy import deepcopy
from pathlib import Path

import pytest
from comparison import comparisons
from stats import load_domain
from tests.test_readings import all_models

DOMAIN = load_domain(Path(__file__).resolve().parents[1] / "data/stats/domain.jsonl")
ROWS = {row["id"]: row for row in DOMAIN["readings"]}


@pytest.mark.parametrize("item", comparisons(DOMAIN), ids=lambda c: c["left"])
def test_both_orders_against_models(item: dict) -> None:
    a, b = ROWS[item["left"]], ROWS[item["right"]]
    for x, y, direction in ((a, b, "forward"), (b, a, "backward")):
        # Model containment checks even inputs that the subset picker cannot express.
        mx, my = [set(all_models(len(r["labels"]), r["rules"])) for r in (x, y)]
        assert item[direction]["all"] == (my <= mx)
        goal = x["goal"]
        differs = set()
        for mask in range(1 << len(x["seeds"])):
            facts = frozenset(s for i, s in enumerate(x["seeds"]) if mask & (1 << i))
            yes, other = (all(v[goal] for v in vs if all(v[f] for f in facts)) for vs in (mx, my))
            if yes and not other:
                differs.add(facts)
        assert len(differs) == item["counts"]["leftOnly" if x is a else "rightOnly"]
        assert {frozenset(xs) for xs in item[direction]["only"]} == {
            s for s in differs if all(not t < s for t in differs)
        }


@pytest.mark.parametrize("problem", [
    "goal", "labels", "seeds", "repeat", "unknown", "profile", "missing",
    "duplicate", "type", "model", "witness", "direction", "identical",
])
def test_reject_inconsistent_exports(problem: str) -> None:
    d = deepcopy(DOMAIN)
    row = next(r for r in d["readings"] if r["id"] == "local")
    pair = d["comparisons"][0]
    if problem in ("goal", "labels", "seeds"):
        row[problem] = None
    elif problem == "repeat":
        d["comparisons"].append(pair)
    elif problem == "unknown":
        pair["left"] = "missing"
    elif problem == "profile":
        row["profiles"].append(row["profiles"][0])
    elif problem == "missing":
        row["profiles"].pop()
    elif problem == "duplicate":
        d["readings"].append(row)
    elif problem == "type":
        row["profiles"][0]["model"][0] = 0
    elif problem == "model":
        row["profiles"][0]["model"].pop()
    elif problem == "witness":
        pair["forward"]["only"] = []
    elif problem == "direction":
        pair["forward"]["all"] = True
    else:
        pair["left"] = pair["right"]
    with pytest.raises(ValueError):
        comparisons(d)


def test_duplicate_sections(tmp_path: Path) -> None:
    path = tmp_path / "bad.jsonl"
    path.write_text('{"section":"x","data":[]}\n' * 2)
    with pytest.raises(ValueError, match="duplicate"):
        load_domain(path)
