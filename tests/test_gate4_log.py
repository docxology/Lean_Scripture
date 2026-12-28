"""Gate 4 in practice: the logged proposal–verification run over data/gate4/candidates."""

from __future__ import annotations

import importlib.util
import json
import shutil
from pathlib import Path

import pytest

import gate4_log as g4
from premises import Registry, registry_from_lean
from tests.conftest import ROOT, requires_lake

OUT = ROOT / "data" / "gate4"
CANDS = OUT / "candidates"
SHARDS = ROOT / "data" / "corpus" / "shards"
HEADER = (
    "/- gate4\nid: {id}\ntradition: t\ndebate: d\nclaimed_layer: 3\nproposer: p\n"
    "expected: {expected}\nanchors: []\n-/\nnamespace X\ntheorem a : True := trivial\nend X\n"
)


# --- headers ---------------------------------------------------------------

def test_load_candidate_ok(tmp_path: Path) -> None:
    f = tmp_path / "A.lean"
    f.write_text(HEADER.format(id="a", expected="accepted"), encoding="utf-8")
    c = g4.load_candidate(f)
    assert c.ident == "a" and c.meta["claimed_layer"] == 3


@pytest.mark.parametrize(
    "text, msg",
    [
        ("namespace X\nend X\n", "missing '/- gate4' header"),
        ("/- gate4\nid: a\n-/\n", "header lacks"),
        (HEADER.format(id="a", expected="maybe"), "expected must be"),
    ],
)
def test_load_candidate_errors(tmp_path: Path, text: str, msg: str) -> None:
    f = tmp_path / "A.lean"
    f.write_text(text, encoding="utf-8")
    with pytest.raises(g4.CandidateError, match=msg):
        g4.load_candidate(f)


def test_load_candidate_without_expectation(tmp_path: Path) -> None:
    f = tmp_path / "A.lean"
    f.write_text(HEADER.format(id="a", expected="none"), encoding="utf-8")
    assert g4.load_candidate(f).meta["expected"] == "none"


def test_llm_set_is_well_formed_and_unregistered() -> None:
    cands = g4.load_candidates(OUT / "llm" / "candidates")
    assert len(cands) >= 10
    assert {c.meta["expected"] for c in cands} == {"none"}
    assert all("single-shot" in c.meta["proposer"] for c in cands)
    summary = json.loads((OUT / "llm" / "summary.json").read_text(encoding="utf-8"))
    assert summary["with_expectation"] == 0 and summary["matches_expected"] == 0
    assert sum(summary["verdicts"].values()) == summary["candidates"] == len(cands)


def test_duplicate_ids(tmp_path: Path) -> None:
    for name in ("A", "B"):
        (tmp_path / f"{name}.lean").write_text(HEADER.format(id="same", expected="accepted"), encoding="utf-8")
    with pytest.raises(g4.CandidateError, match="duplicate"):
        g4.load_candidates(tmp_path)


def test_shipped_candidates_are_well_formed() -> None:
    cands = g4.load_candidates(CANDS)
    assert len(cands) >= 10
    assert {c.meta["expected"] for c in cands} == {"accepted", "rejected"}
    assert all(c.meta["proposer"] == "hand-written for this log" for c in cands)


# --- citation integrity ----------------------------------------------------

def test_skeleton_ignores_points_and_punctuation() -> None:
    assert g4.skeleton("בְּמוֹעֲדֽוֹ׃") == g4.skeleton("במועדו")
    assert g4.skeleton("“Sabbe dhammā anattā”ti,") == "sabbe dhamma anatta ti"
    assert g4.skeleton("ἐγὼ  καὶ") == "εγω και"


def test_corpus_lookup() -> None:
    corpus = g4.Corpus(SHARDS)
    uid, text = corpus.lookup("oshb", "Num.12.14")
    assert "שִׁבְעַ" in text and uid > 0
    assert corpus.lookup("oshb", "Num.99.99") is None
    assert corpus.lookup("no-such-shard", "x") is None


@pytest.mark.parametrize("quote", ["…", " \t", "\u0301", "\u200d", None, 123])
def test_anchor_requires_nonempty_normalized_text(quote) -> None:
    anchor = {"shard": "quran", "ref": "Q 2:256", "quote": quote}
    assert g4.verify_anchor(anchor, g4.Corpus(SHARDS))["verified"] is False


def test_verify_anchor() -> None:
    corpus = g4.Corpus(SHARDS)
    good = g4.verify_anchor({"shard": "quran", "ref": "Q 2:256", "quote": "لَا إِكْرَاهَ فِي الدِّينِ"}, corpus)
    assert good["verified"] is True and len(good["uid"]) == 16
    assert g4.verify_anchor({"shard": "quran", "ref": "Q 2:255", "quote": "لَا إِكْرَاهَ فِي الدِّينِ"},
                            corpus)["verified"] is False
    missing = g4.verify_anchor({"shard": "quran", "ref": "Q 999:1", "quote": "x"}, corpus)
    assert missing["verified"] is False and missing["uid"] is None
    outside = g4.verify_anchor({"ref": "Nyāyasūtra 1.1.32", "note": "n"}, corpus)
    assert outside == {"ref": "Nyāyasūtra 1.1.32", "verified": None, "note": "n"}


# --- layer discipline, allowance ------------------------------------------

def test_layer_problems() -> None:
    reg = Registry(layers={"Scripture.A": 1, "Scripture.B": 4}, axioms=["Scripture.B.ax"])
    src = "import Scripture.A\nimport Scripture.B\nimport Scripture.C\nimport Std\n"
    probs = g4.layer_problems(src, 1, reg)
    assert probs == ["imports Scripture.B (L4) above the claimed layer L1",
                     "imports unregistered module Scripture.C"]
    assert g4.layer_problems("import Scripture.B\n", 4, reg) == []
    assert g4.allowance(4, reg) == frozenset({"Scripture.B.ax"})
    assert g4.allowance(3, reg) == frozenset()


def test_registered_premise_is_layer_four_only() -> None:
    reg = registry_from_lean((ROOT / "lean" / "Scripture" / "Audit" / "Layers.lean").read_text(encoding="utf-8"))
    assert "Scripture.Biblical.Theology.Creation.fiat_creation" in g4.allowance(4, reg)
    assert not g4.allowance(3, reg)


# --- diagnostics and categories -------------------------------------------

OUTPUT = (
    "/tmp/x/Candidate.lean:3:4: error: Type mismatch\n  a\nhas type\n  String\n"
    "/tmp/x/Candidate.lean:9:2: warning: unused\n"
    "/tmp/x/Candidate.lean:12:8: error(lean.unknownIdentifier): Unknown identifier `s`\n"
    "'X.a' does not depend on any axioms\n"
)


def test_elaboration_errors() -> None:
    assert g4.elaboration_errors(OUTPUT) == [
        "3:4: Type mismatch a has type String",
        "12:8: Unknown identifier `s`",
    ]


def test_authored_sorry() -> None:
    assert g4.authored_sorry("theorem a : False := by\n  sorry\n")
    assert not g4.authored_sorry("/- sorry -/\n-- sorry\ntheorem a : True := trivial\n")


@pytest.mark.parametrize(
    "reasons, axioms, errors, layer, anchors, source, expected",
    [
        (["X.a uses sorry"], {"X.a": ["sorryAx"]}, [], [], [], "by sorry", ["sorry"]),
        (["candidate does not elaborate", "X.a uses sorry"], {"X.a": ["sorryAx"]},
         ["1:1: Tactic `decide` proved that the proposition p is false"], [], [], "by decide", ["false-claim"]),
        (["candidate does not elaborate"], {}, ["1:1: unknown tactic"], [], [], "", ["elaboration-error"]),
        (["X.a depends on unregistered axioms ['X.ax', 'X.a._native.native_decide.ax_1_1']"],
         {"X.a": ["X.ax", "X.a._native.native_decide.ax_1_1"]}, [], [], [], "",
         ["compiler-trust", "unregistered-axiom"]),
        (["candidate declares no theorem"], {}, [], [], [], "", ["no-theorem"]),
        (["no axiom report for X.a"], {}, [], [], [], "", ["kernel-other"]),
        ([], {}, [], ["imports Scripture.B (L4) above the claimed layer L1"],
         [{"verified": False}, {"verified": None}], "", ["citation", "layer-climb"]),
    ],
)
def test_categories(reasons, axioms, errors, layer, anchors, source, expected) -> None:
    assert g4.categories(reasons, axioms, errors, layer, anchors, source) == expected


# --- aggregation and drift -------------------------------------------------

def record(ident: str, verdict: str, cats: list[str], premises: list[str] | None = None) -> dict:
    return {
        "id": ident, "tradition": "t", "claimed_layer": 3, "verdict": verdict, "matches_expected": True,
        "kernel_accepted": verdict == "accepted", "categories": cats,
        "registered_premises_used": premises or [], "anchors": [{"verified": True}, {"verified": None}],
        "checker": {"lean": "4.35.0", "gate_sha256": "abc", "commit": "c1"}, "elapsed_s": 0.5,
    }


def test_summarize_write_read_drift(tmp_path: Path) -> None:
    recs = [record("a", "accepted", [], ["P"]), record("b", "rejected", ["sorry", "citation"])]
    s = g4.summarize(recs)
    assert s["verdicts"] == {"accepted": 1, "rejected": 1}
    assert s["rejection_categories"] == {"citation": 1, "sorry": 1}
    assert s["accepted_with_registered_premises"] == ["a"]
    assert s["anchors"] == {"verified": 2, "failed": 0, "outside_corpora": 2}
    assert s["by_claimed_layer"] == {"3": {"accepted": 1, "rejected": 1}}
    assert "elapsed_s" not in json.dumps(s) and "commit" not in s
    assert g4.summarize([])["lean"] == "unknown"

    g4.write(recs, tmp_path)
    assert g4.read_log(tmp_path) == recs
    assert g4.read_log(tmp_path / "nowhere") == []

    timing_only = [dict(r, elapsed_s=9.9, checker=dict(r["checker"], commit="c2")) for r in recs]
    assert g4.drift(recs, timing_only) == []
    changed = [recs[0], dict(recs[1], verdict="accepted"), record("c", "accepted", [])]
    assert g4.drift(recs[:1] + [recs[1], record("z", "rejected", [])], changed) == [
        "missing from stored log: c", "stale in stored log: z", "b: verdict differ"]


def test_git_commit_and_lean_version_outside_a_repo(tmp_path: Path) -> None:
    assert g4.git_commit(tmp_path) == "unknown"
    assert g4.lean_version(tmp_path) == "unknown"


# --- the real run (kernel) --------------------------------------------------

@pytest.fixture(scope="module")
def fresh() -> list[dict]:
    if shutil.which("lake") is None:
        pytest.skip("Lake not on PATH")
    if not (ROOT / "lean" / ".lake" / "build" / "lib" / "lean" / "Scripture").exists():
        pytest.skip("Lean package not built (run lake build)")
    return g4.run_all(CANDS, ROOT)


@requires_lake
def test_every_candidate_behaves_as_designed(fresh: list[dict]) -> None:
    assert all(r["matches_expected"] for r in fresh), [r["id"] for r in fresh if not r["matches_expected"]]
    by_id = {r["id"]: r for r in fresh}
    assert by_id["creation-distinct"]["registered_premises_used"] == [
        "Scripture.Biblical.Theology.Creation.fiat_creation"]
    assert by_id["padartha-layer-climb"]["kernel_accepted"] is True
    assert by_id["la-ikraha-miscited"]["categories"] == ["citation"]
    assert by_id["xiantian-native-decide"]["categories"] == ["compiler-trust"]
    assert fresh[0]["checker"]["lean"] != "unknown"


@requires_lake
def test_committed_log_is_current(fresh: list[dict]) -> None:
    assert g4.drift(g4.read_log(OUT), fresh) == []
    expected = json.dumps(g4.summarize(fresh), ensure_ascii=False, indent=2, sort_keys=True) + "\n"
    assert (OUT / "summary.json").read_text(encoding="utf-8") == expected


def test_script_usage() -> None:
    spec = importlib.util.spec_from_file_location("gate4_script", ROOT / "scripts" / "gate4_log.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    assert mod.main(["--bogus"]) == 2
