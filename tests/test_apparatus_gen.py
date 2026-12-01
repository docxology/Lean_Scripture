"""SBLGNT apparatus: parser conventions, NT-wide statistics, generated Lean module.

Real data only: the committed ``data/corpus/shards/sblgnt_apparatus.jsonl`` and
verbatim apparatus lines in ``tests/fixtures/sblgnt_app_excerpt.txt``.
"""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

import apparatus_gen as ag
import corpus_shards as cs

ROOT = Path(__file__).resolve().parent.parent
EXCERPT = ROOT / "tests" / "fixtures" / "sblgnt_app_excerpt.txt"
PINNED_APP = ROOT / ".cache" / "upstream" / "pinned" / "sblgnt" / "data" / "sblgntapp" / "text"
CATHOLIC = ["Jas", "1Pet", "2Pet", "1John", "2John", "3John", "Jude"]


@pytest.fixture(scope="module")
def units() -> list[dict]:
    return ag.load()


@pytest.fixture(scope="module")
def excerpt_units(tmp_path_factory) -> list[dict]:
    """Parse the verbatim excerpt laid out as an apparatus directory."""
    d = tmp_path_factory.mktemp("sblgntapp")
    books: dict[str, list[str]] = {b: [] for b in cs.NT}
    current = None
    for line in EXCERPT.read_text(encoding="utf-8").splitlines():
        if line.startswith("### "):
            current = line[4:]
            continue
        books[current].append(line)
    for b, lines in books.items():
        (d / f"{b}.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return cs.parse_sblgnt_apparatus(d)


def _at(us: list[dict], book: str, ch: int, vs: int, ix: int) -> dict:
    return next(u for u in us if (u["book"], u["chapter"], u["verse"], u["index"]) == (book, ch, vs, ix))


# --- parser -----------------------------------------------------------------

def test_greek_question_mark_is_not_a_reading_separator(excerpt_units):
    u = _at(excerpt_units, "Matt", 11, 9, 0)
    assert u["lemma"] == "; προφήτην ἰδεῖν" and u["lemma_editions"] == ["WH"]
    assert u["variants"] == [{"reading": "ἰδεῖν; προφήτην", "editions": ["Treg", "NA28", "RP"],
                              "witnesses": [], "flags": []}]


def test_wh_double_brackets_and_verse_range(excerpt_units):
    u = _at(excerpt_units, "Matt", 16, 2, 0)
    assert u["span"] == "16:2–3" and u["lemma"].startswith("Ὀψίας")
    assert u["variants"][0]["editions"] == ["WH"] and u["variants"][0]["flags"] == ["wh_double_brackets"]
    v = _at(excerpt_units, "Matt", 16, 2, 1)
    assert v["lemma_editions"] == ["Treg", "NA28", "WH"] and v["lemma_flags"] == ["wh_double_brackets"]


def test_other_sigla_are_not_reading_text(excerpt_units):
    holmes = _at(excerpt_units, "John", 1, 27, 2)
    assert holmes["lemma"] == "οὐκ εἰμὶ" and holmes["lemma_editions"] == []
    assert holmes["lemma_witnesses"] == ["Holmes", "WHmarg"]
    greeven = _at(excerpt_units, "Mark", 9, 38, 2)
    assert greeven["variants"][2]["witnesses"] == ["Greeven"]
    assert not greeven["variants"][2]["reading"].endswith("Greeven")


def test_trailing_period_and_conjecture(excerpt_units):
    mark = _at(excerpt_units, "Mark", 16, 8, 1)
    assert mark["variants"][1] == {"reading": "+ Intermediate ending and 9–20", "editions": ["NIV"],
                                   "witnesses": [], "flags": []}
    pet = _at(excerpt_units, "2Pet", 3, 10, 3)
    assert pet["lemma_witnesses"] == ["NA27"]
    assert pet["variants"][1] == {"reading": "οὐχ εὑρεθήσεται", "editions": ["NA28"],
                                  "witnesses": [], "flags": ["conjecture"]}


def test_colon_siglum_keeps_long_addition_whole(excerpt_units):
    u = _at(excerpt_units, "John", 7, 52, 1)
    assert [v["editions"] for v in u["variants"]] == [["RP"], ["RP"]]
    assert u["variants"][1]["reading"].startswith("+ 7:53–8:11: 53 καὶ ἐπορεύθη")
    assert len(u["variants"]) == 2


def test_running_index_within_verse(excerpt_units):
    assert [u["index"] for u in excerpt_units if (u["book"], u["chapter"], u["verse"]) == ("John", 1, 27)] == [0, 1, 2]


@pytest.mark.skipif(not PINNED_APP.exists(), reason="pinned upstream not fetched (scripts/corpora.py fetch)")
def test_committed_jsonl_matches_parser():
    parsed = cs.parse_sblgnt_apparatus(PINNED_APP)
    assert parsed == ag.load()


# --- conventions and statistics ----------------------------------------------

def test_conventions_hold_over_whole_apparatus(units):
    c = ag.conventions(units)
    assert len(units) == 6934
    assert c["core_missing"] == []
    assert c["core_multiple"] == ["John 7:52#1 RP"]
    assert c["implicit"]["NIV"]["cited_units"] == 235 and c["implicit"]["NIV"]["with_na28"] == 0
    assert c["implicit"]["NA27"]["cited_units"] == 34 and c["implicit"]["NA27"]["with_na28"] == 0
    assert set(c["implicit"]["NA27"]["books"]) <= set(CATHOLIC)
    assert c["editor_only_units"] == 45


def test_resolution_rule(units):
    jude = _at(units, "Jude", 1, 5, 0)
    assert ag.cited(jude, "NIV") == 1 and ag.resolved(jude, "NA27") == 3
    plain = _at(units, "John", 1, 15, 0)
    assert ag.cited(plain, "NIV") is None and ag.resolved(plain, "NIV") == ag.resolved(plain, "NA28") == 0
    with pytest.raises(ValueError, match="WH not cited"):
        ag.resolved({"book": "X", "chapter": 1, "verse": 1, "index": 0, "lemma": "a",
                     "lemma_editions": ["NA28"], "variants": []}, "WH")


def test_book_and_pairwise_stats(units):
    books = ag.book_stats(units)
    assert list(books) == ag.NT and sum(b["units"] for b in books.values()) == len(units)
    assert sum(b["niv_cited"] for b in books.values()) == 235
    eds = ["SBLGNT", *ag.EDITIONS]
    m = ag.pairwise(units, eds)
    for a in eds:
        assert m[a][a] == len(units)
        for b in eds:
            assert m[a][b] == m[b][a]
    for e in ag.EDITIONS:
        assert m["SBLGNT"][e] == sum(b["agree"][e] for b in books.values())
    # NIV departs from NA28 exactly where it is cited.
    assert m["NIV"]["NA28"] == len(units) - 235


def test_stats_document(units):
    s = ag.stats(units)
    assert s["schema"] == "lean-scripture-apparatus-v1"
    assert s["source"]["commit"] == "d7f35adca9ec410e1d1499c63b4dd989d76c8d4d"
    assert s["units"] == 6934 and s["john"]["units"] == s["books"]["John"]["units"]
    assert s["agree_with_sblgnt"]["NA28"] > s["agree_with_sblgnt"]["WH"] > s["agree_with_sblgnt"]["Treg"]
    assert s["agree_with_sblgnt"]["RP"] < s["units"] // 5
    assert s["book_order"] == ag.NT
    assert s["alone"]["RP"] > sum(v for k, v in s["alone"].items() if k != "RP")
    assert json.loads(json.dumps(s)) == s


def test_john_facts_and_lean_module(units):
    j = ag.john_facts(units)
    text = ag.lean_module(units)
    assert text.count("\n  ⟨") == j["units"] == 773
    assert f"theorem agree_rp : agreeCount VU.rp = {j['agree']['RP']} := by decide +kernel" in text
    assert f"pairCount VU.na28 VU.rp = {j['pairs'][('NA28', 'RP')]}" in text
    assert j["pa_lemma"] == "ἐγείρεται" and j["pa_first"] == "ἐγηγέρται" and j["pa_variants"] == 2
    assert "sorry" not in text and "axiom" not in text
    assert ag._lean_str('a"b\\c') == '"a\\"b\\\\c"'
    assert ag.core_alone(_at(units, "John", 1, 16, 0), "RP")


# --- outputs ------------------------------------------------------------------

def test_committed_outputs_up_to_date():
    assert ag.main(["--check"]) == 0


def test_write_then_check_roundtrip(tmp_path, capsys):
    lean, st = tmp_path / "A.lean", tmp_path / "s" / "apparatus.json"
    assert ag.main(["--check"], lean, st) == 1
    assert ag.main([], lean, st) == 0
    assert ag.main(["--check"], lean, st) == 0
    st.write_text("{}", encoding="utf-8")
    assert ag.main(["--check"], lean, st) == 1
    out = capsys.readouterr().out
    assert "drift:" in out and str(st) in out


@pytest.mark.skipif(shutil.which("lake") is None, reason="lake not on PATH")
def test_generated_module_elaborates():
    r = subprocess.run(["lake", "env", "lean", "Scripture/Biblical/Generated/ApparatusJohn.lean"],
                       cwd=ROOT / "lean", capture_output=True, text=True, timeout=600, check=False)
    assert r.returncode == 0, r.stdout + r.stderr
