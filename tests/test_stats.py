"""Statistics over the formalization: parsers, estimators, aggregates, drift."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import stats as st
from tests.conftest import requires_lake


def test_block_and_parsers() -> None:
    out = 'info: x: STATS-BEGIN\n{"a": 1}\n\nSTATS-END\nEXPORT-BEGIN\n{"b": 2}\nEXPORT-END\n'
    assert st.parse_declarations(out) == [{"a": 1}]
    assert st.parse_export(out) == {"b": 2}
    with pytest.raises(st.StatsError):
        st.block("nothing", "STATS-BEGIN", "STATS-END")
    with pytest.raises(st.StatsError):
        st.parse_export("EXPORT-BEGIN\n{}\n{}\nEXPORT-END")


@pytest.mark.parametrize("axioms, profile", [
    (["Quot.sound"], "Quot.sound with or without propext"),
    ([], "no axioms"), (["propext"], "propext only"), (["propext", "Quot.sound"], "Quot.sound with or without propext"),
    (["Classical.choice", "propext"], "uses Classical.choice"), (["X.premise", "propext"], "registered premise"),
    (["sorryAx", "X.premise"], "tracked sorry")])
def test_axiom_profile(axioms: list[str], profile: str) -> None:
    assert st.axiom_profile(axioms) == profile


def test_quantiles() -> None:
    assert st.quantiles([]) == {"n": 0}
    q = st.quantiles([4, 1, 3, 2])
    assert (q["min"], q["median"], q["max"], q["q1"], q["q3"]) == (1, 2.5, 4, 1.75, 3.25)


def test_ranks_and_spearman() -> None:
    assert st.ranks([10, 20, 20, 30]) == [1.0, 2.5, 2.5, 4.0]
    assert st.spearman([1, 2, 3], [10, 20, 30]) == pytest.approx(1.0)
    assert st.spearman([1, 2, 3], [3, 2, 1]) == pytest.approx(-1.0)
    assert st.spearman([1, 1, 1], [1, 2, 3]) == 0.0
    with pytest.raises(st.StatsError):
        st.spearman([1], [1])


def _committed(root: Path) -> tuple[list[dict], dict, dict]:
    d = root / "data" / "stats"
    return (st.load_declarations(d / "declarations.jsonl"), st.load_domain(d / "domain.jsonl"),
            json.loads((d / "summary.json").read_text(encoding="utf-8")))


def test_summary_consistent_with_evidence(root: Path) -> None:
    decls, domain, summary = _committed(root)
    ev = json.loads((root / "data/evidence.json").read_text(encoding="utf-8"))["measured"]
    s = summary["declarations"]
    assert s["declarations"] == ev["gates"]["declarations_audited"]
    assert s["authored_theorems"] == ev["lean"]["theorems"]
    assert sum(s["axiom_profile"].values()) == s["authored_theorems"]
    assert sum(v["theorems"] for v in s["by_layer"].values()) == s["authored_theorems"]
    assert all(d["layer"] in range(5) and not d["generated"] for d in decls)


def test_domain_summary_matches_theorems(root: Path) -> None:
    _, domain, summary = _committed(root)
    dom = summary["domain"]
    assert dom["psalms"]["aligned"] == 144 and dom["psalms"]["refused"] == [9, 10, 114, 115, 116, 147]
    assert dom["yijing"]["fixed_points"] == [0, 63] and dom["yijing"]["reversal_symmetric"] == 8
    assert sum(dom["sandhi"]["by_sutra"].values()) == 144
    # rank-certified frameworks always have exactly one stable extension (acyclic_unique_stable)
    assert dom["af_census"]["stable_counts"]["acyclic"] == {"1": dom["af_census"]["acyclic"]}
    # census_three: CF2 is never empty and contains every stable extension
    census = dom["af_census"]
    assert census["no_cf2"] == 0 and census["frameworks"] == 512
    assert sum(sum(v.values()) for v in census["cf2_counts"].values()) == 512
    assert census["cf2_counts"]["acyclic"] == {"1": census["acyclic"]}
    # exact Menger certificates (Menger.intentionsCert, Menger.azizCert)
    assert dom["menger"]["intentions"]["corroboration"] == len(dom["menger"]["intentions"]["cut"]) == 1
    assert dom["menger"]["aziz"]["corroboration"] == len(dom["menger"]["aziz"]["cut"]) == 2
    # the verified OSHB parser covers every distinct code of the committed shard
    cov = dom["oshb_coverage"]
    assert cov["codes_roundtrip"] == cov["codes"] == cov["hebrew_codes"] + cov["aramaic_codes"]
    assert cov["tokens_roundtrip"] == cov["tokens"]
    assert cov["stems_attested"] == sum(cov["stems_attested_by_lang"].values()) <= 27 + 26
    assert cov["verb_tokens"] == sum(r["tokens"] for r in cov["stem_tokens"]) < cov["tokens"]
    # Syllogistic.census and Hetucakra.wheel_counts
    syl = dom["syllogistic"]
    assert syl["forms"] == 256 and syl["valid_import"] == 24 and syl["valid_no_import"] == 15
    assert syl["import_dependent"] == syl["valid_import"] - syl["valid_no_import"]
    assert dom["hetucakra"] == {"valid": 2, "contradictory": 2, "inconclusive": 5}
    # Computus.gregorian_range and Calendar.lo_adu / keviyot over the exported years
    assert dom["easter"]["earliest"] == "22 March" and dom["easter"]["latest"] == "25 April"
    heb = dom["hebrew_years"]
    assert heb["weekdays"] == ["Monday", "Tuesday", "Thursday", "Saturday"]
    assert heb["lengths"] == [353, 354, 355, 383, 384, 385] and heb["year_types"] == 14
    assert st._easter_summary([]) == {} and st._hebrew_summary([]) == {}
    # Faraid.sum_eq_den: every named case distributes the estate exactly
    assert all(sum(c["parts"].values()) == c["den"] for c in dom["faraid"].values())
    assert dom["logic_profile"]["valid_per_logic"]["CL"] == dom["logic_profile"]["laws"]
    assert dom["syadvada"]["non_compositional_classes"] > 0


def test_render_roundtrip(root: Path, tmp_path: Path) -> None:
    decls, domain, _ = _committed(root)
    files = st.render_outputs(decls + [{**decls[0], "generated": True, "name": "X.gen"}], domain)
    for name, text in files.items():
        (tmp_path / name).write_text(text, encoding="utf-8")
    assert st.load_domain(tmp_path / "domain.jsonl") == domain
    assert st.load_declarations(tmp_path / "declarations.jsonl") == decls
    summary = json.loads(files["summary.json"])
    assert summary["declarations"]["generated"] == 1


@requires_lake
def test_committed_stats_current(built: Path) -> None:
    stats_run, export_run = st.run_reports(built)
    assert stats_run.ok and export_run.ok
    files = st.render_outputs(st.parse_declarations(stats_run.output), st.parse_export(export_run.output))
    for name, text in files.items():
        assert (built / "data/stats" / name).read_text(encoding="utf-8") == text, name
