"""Manuscript variables: generated from data/, resolved everywhere, no stray measured literals."""

from __future__ import annotations

import subprocess
import sys
from pathlib import Path

import pytest
import yaml

import manuscript_vars as mv

ROOT = Path(__file__).resolve().parent.parent


@pytest.fixture(scope="module")
def tree() -> dict:
    return mv.build(ROOT)


@pytest.fixture(scope="module")
def flat(tree: dict) -> dict[str, str]:
    return mv.flatten(tree)


def test_committed_yaml_is_current(tree: dict) -> None:
    committed = (ROOT / mv.TARGET).read_text(encoding="utf-8")
    assert committed == mv.render(tree), "run scripts/manuscript_vars.py"
    assert yaml.safe_load(committed)["schema"] == mv.SCHEMA
    assert mv.render(mv.build(ROOT)) == committed  # deterministic


def test_every_placeholder_resolves(flat: dict[str, str]) -> None:
    assert mv.placeholders is mv.manuscript_variable_keys
    text = "{{ lean.files }} / {{lean.modules.n}} / {{lean.files}}"
    assert mv.manuscript_variable_keys(text) == ["lean.files", "lean.modules.n", "lean.files"]
    files = mv.manuscript_files(ROOT)
    assert {p.name for p in files} >= {"00_abstract.md", "08_statistics_and_visualization.md", "S02_citation_audit.md"}
    used = set()
    for path in files:
        keys = mv.placeholders(path.read_text(encoding="utf-8"))
        used.update(keys)
        assert not [k for k in keys if k not in flat], path.name
    assert len(used) > 100


def test_no_bare_measured_literals(flat: dict[str, str]) -> None:
    constants = frozenset(mv.domain_constants(ROOT))
    for path in mv.manuscript_files(ROOT):
        assert mv.stray_literals(path.read_text(encoding="utf-8"), flat, constants=constants) == [], path.name


def test_values_trace_to_data(tree: dict) -> None:
    import json

    ev = json.loads((ROOT / "data/evidence.json").read_text(encoding="utf-8"))["measured"]
    assert tree["lean"]["modules"]["n"] == mv.num(ev["lean"]["registered_modules"])
    assert tree["lean"]["declarations_raw"] == str(ev["gates"]["declarations_audited"])
    index = json.loads((ROOT / "data/corpus/shards/index.json").read_text(encoding="utf-8"))
    assert tree["shards"]["units"] == mv.num(index["total_units"])
    assert tree["shards"]["table"].count("\n") == len(index["shards"]) + 2
    assert tree["sutras"]["total"]["n"] == mv.num(
        mv.sutras_count(ROOT / "lean/Scripture/Vedic/Tripadi2.lean") + len(
            json.loads((ROOT / "data/stats/summary.json").read_text())["domain"]["sandhi"]["by_sutra"]))


def test_substitution_matches_template_semantics(flat: dict[str, str]) -> None:
    text = "audited {{lean.declarations}} of {{ lean.modules.n }}; {{unknown.key}} stays"
    out = mv.substitute(text, flat)
    assert flat["lean.declarations"] in out and flat["lean.modules.n"] in out and "{{unknown.key}}" in out
    assert mv.flatten({"a": {"b": 1, "c": {"d": "x"}}, "e": 2.5}) == {"a.b": "1", "a.c.d": "x", "e": "2.5"}


def test_number_helpers() -> None:
    assert [mv.words(n) for n in (0, 7, 13, 20, 42, 77, 99)] == [
        "zero", "seven", "thirteen", "twenty", "forty-two", "seventy-seven", "ninety-nine"]
    assert mv.words(100) == "100" and mv.words(-1) == "-1"
    assert mv.cap("seventy-seven") == "Seventy-seven" and mv.cap("") == ""
    assert mv.num(48392) == "48,392" and mv.num(198.5) == "198.5" and mv.num(99.0) == "99"
    assert mv.pct(25.8) == "25.8%" and mv.pct(92, 1) == "92.0%"
    assert mv.counted(8) == {"n": "8", "words": "eight", "Words": "Eight"}


def test_sutras_count_requires_theorem(tmp_path: Path) -> None:
    good = tmp_path / "A.lean"
    good.write_text("theorem sutras_count : sutras.length = 22 := rfl\n", encoding="utf-8")
    assert mv.sutras_count(good) == 22
    bad = tmp_path / "B.lean"
    bad.write_text("def sutras := []\n", encoding="utf-8")
    with pytest.raises(ValueError):
        mv.sutras_count(bad)


def test_syadvada_mixed_and_domain_rows(tmp_path: Path) -> None:
    rows = [{"p": "asti-nasti", "q": "asti-avaktavya", "conj": "x"},
            {"p": "asti-nasti", "q": "asti-avaktavya", "conj": "y"},
            {"p": "asti-nasti", "q": "nasti-avaktavya", "conj": "x"},
            {"p": "asti", "q": "asti-nasti", "conj": "x"},
            {"p": "asti", "q": "asti-nasti", "conj": "z"}]
    assert mv.syadvada_mixed(rows) == (2, 1)
    assert mv.syadvada_mixed([]) == (0, 0)
    f = tmp_path / "domain.jsonl"
    f.write_text('{"section": "a", "data": [1]}\n\n{"section": "b", "data": [2]}\n', encoding="utf-8")
    assert mv.domain_rows(f, "b") == [2]
    with pytest.raises(KeyError):
        mv.domain_rows(f, "c")


def test_shards_table_and_menger_without_corpus() -> None:
    index = {"shards": [{"name": "x", "tradition": "t/u", "units": 3, "source_units": 4,
                         "duplicate_texts": 1, "nfc_changes": 0}], "total_units": 3, "distinct_uids": 3}
    table = mv.shards_table(index, {"shards": [{"name": "x", "title": "Title X"}]})
    assert "| `x` | Title X | `t/u` | 4 | 3 |" in table and "**4**" in table
    assert "| `x` | x |" in mv.shards_table(index, {})
    sec = mv.shards_section(index, {}, None)
    assert sec["traditions"]["n"] == "1" and sec["source_units"] == "4"
    cert = {"name": "c", "kind": "narrator", "in_lean": True, "chains": 3, "vertices": 5, "corroboration": 2}
    m = {"certificates": [cert], "largest_in_lean": "c", "distribution": {"narrator": {"2": 1}},
         "in_lean": 1, "narrator_bundles": 1, "narrator_chains_total": 3, "narrator_corroboration_total": 2,
         "skipped_adjacent": {}}
    out = mv.menger_section(m)
    assert out["corpus"] == {} and out["largest"]["corroboration"] == "2" and out["hadith_bundles"]["n"] == "0"


def test_stray_literal_lint_is_precise() -> None:
    flat = {"a": "8,767", "b": "77", "c": "92.0%", "d": "4"}
    text = "\n".join([
        "Audited 8,767 declarations across 77 modules.",          # 2 hits
        "Gen 1:1, sūtra 8.4.1, Q 2:256, Psalm 77, Gate 4 and 1970.",  # references only
        "`8,767` in code, $77$ in math, {{a}} placeholder, [x](f-77.png).",
        "Share 92.0% and 4 small integers are tolerated below the floor.",  # 1 hit (percent)
        "```", "8,767 inside a fence", "```",
        "$$ 77 $$",
        "A registered constant 4,000 is a reference.",
    ])
    hits = mv.stray_literals(text, flat, constants=frozenset({"4000"}))
    assert hits == [(1, "8,767"), (1, "77"), (4, "92.0%")]


def test_domain_constants_include_registered_values() -> None:
    constants = mv.domain_constants(ROOT)
    assert {"144", "150", "1970"} <= constants


def test_inject_writes_resolved_tree(tmp_path: Path, flat: dict[str, str]) -> None:
    out, count = mv.inject(ROOT, tmp_path / "manuscript")
    assert out == tmp_path / "manuscript" and count > 100
    written = {p.name for p in out.iterdir()}
    assert {"00_abstract.md", "config.yaml", "references.bib", "manuscript_vars.yaml"} <= written
    assert not written & mv.EXCLUDED
    for md in out.glob("*.md"):
        text = md.read_text(encoding="utf-8")
        assert not [k for k in mv.placeholders(text) if k in flat], md.name
        assert "](../../output/" not in text
    stale = out / "stale.md"
    stale.write_text("old", encoding="utf-8")
    mv.inject(ROOT, out)
    assert not stale.exists()


def test_script_check_and_usage() -> None:
    script = ROOT / "scripts" / "manuscript_vars.py"
    ok = subprocess.run([sys.executable, str(script), "--check"], capture_output=True, text=True, check=False)
    assert ok.returncode == 0, ok.stdout + ok.stderr
    usage = subprocess.run([sys.executable, str(script), "--bogus"], capture_output=True, text=True, check=False)
    assert usage.returncode == 2


def test_formalisms_numbered_and_ledger_current() -> None:
    decl = mv.formalisms(ROOT)
    kinds = {d["kind"] for d in decl}
    assert {"theorem", "proposition", "definition", "corollary", "example", "axiom", "claim"} <= kinds
    assert len({d["id"] for d in decl}) == len(decl) >= 80
    assert mv.formalism_problems(ROOT) == []
    assert (ROOT / mv.LEDGER_TARGET).read_text(encoding="utf-8") == mv.render_ledger(ROOT)
    ledger = yaml.safe_load(mv.render_ledger(ROOT))
    assert {c["claim_id"] for c in ledger["claims"]} == {d["id"] for d in decl}
    assert all(c["kind"] == "citation" and c["value"] == c["claim_id"] for c in ledger["claims"])
    verify = next(d for d in decl if d["id"] == "thm:verify-sound")
    assert "Blob.verify_sound" in verify["lean"] and verify["kind"] == "theorem"


def test_formalism_problems_detect_duplicates_and_dangling(tmp_path: Path) -> None:
    md = tmp_path / "docs" / "manuscript"
    md.mkdir(parents=True)
    (md / "01_a.md").write_text(
        '::: {.theorem #thm:a title="A"}\nBody `x`.\n:::\n\n::: {.lemma #lem:b}\nB.\n:::\n\nSee [@thm:a] and [@thm:zz]; Theorem [@thm:a] doubles.\n',
        encoding="utf-8")
    (md / "02_b.md").write_text('::: {.theorem #thm:a title="Again"}\nC.\n:::\n', encoding="utf-8")
    decl = mv.formalisms(tmp_path)
    assert [d["id"] for d in decl] == ["thm:a", "lem:b", "thm:a"]
    assert decl[0]["lean"] == ["x"] and decl[1]["title"] == ""
    problems = mv.formalism_problems(tmp_path)
    assert "duplicate formalism label thm:a" in problems
    assert any("undeclared thm:zz" in p for p in problems)
    assert any("kind word before reference [@thm:a]" in p for p in problems)
    assert "lem:b: lemma" not in mv.render_ledger(tmp_path)
    assert "docs/manuscript/01_a.md: lemma" in mv.render_ledger(tmp_path)
