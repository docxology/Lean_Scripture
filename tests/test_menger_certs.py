"""Menger certificates: max-flow on hand graphs with known answers, the loaders, the
Lean rendering, and the committed outputs against a rebuild from the pinned dataset."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import menger_certs as mc

ROOT = Path(__file__).resolve().parent.parent
needs_pinned = pytest.mark.skipif(not mc.SOURCE_CSV.exists(),
                                  reason="pinned isnād dataset not fetched (scripts/menger_certs.py fetch)")

S, T = 1, 99


def test_bottleneck_caps_corroboration_at_one() -> None:
    # five chains all pass through narrator 4 (the hadith of intentions shape)
    edges = mc.edges_of([(S, 2, 3, 4, x, T) for x in (5, 6, 7, 8, 9)])
    paths, cut, _reach = mc.max_disjoint(edges, S, T)
    assert len(paths) == 1 and cut in ([2], [3], [4])
    assert mc.separates(edges, cut, S, T) and not mc.separates(edges, [], S, T)


def test_aziz_diamond_with_cross_edge() -> None:
    edges = [(S, 2), (2, T), (S, 3), (3, T), (2, 3)]
    paths, cut, _reach = mc.max_disjoint(edges, S, T)
    assert paths == [[S, 2, T], [S, 3, T]] and cut == [2, 3]


def test_augmenting_path_needs_cancellation() -> None:
    # BFS first routes s→2→4→t; the second path must reroute 2 through 5
    edges = [(S, 2), (S, 3), (2, 4), (2, 5), (3, 4), (4, T), (5, T)]
    paths, cut, _reach = mc.max_disjoint(edges, S, T)
    assert len(paths) == 2 == len(cut)
    interiors = [set(p[1:-1]) for p in paths]
    assert not interiors[0] & interiors[1]
    assert all((a, b) in edges for p in paths for a, b in zip(p, p[1:]))
    assert mc.separates(edges, cut, S, T)


def test_adjacent_and_unreachable() -> None:
    with pytest.raises(mc.IsnadError, match="adjacent"):
        mc.max_disjoint([(S, T), (S, 2), (2, T)], S, T)
    assert mc.max_disjoint([(S, 2), (3, T)], S, T) == ([], [], [S, 2])


def test_parsing_and_refs() -> None:
    assert mc.normalize_ref("https://sunnah.com/bukhari/25") == "bukhari:25"
    assert mc.normalize_ref(" https://sunnah.com/muslim:332a ") == "muslim:332a"
    assert mc.parse_isnad("1, 59, 53,  10511 ") == (1, 59, 53, 10511)
    with pytest.raises(mc.IsnadError, match="short"):
        mc.parse_isnad("1")
    with pytest.raises(mc.IsnadError, match="repeated"):
        mc.parse_isnad("1, 2, 1")


def test_load_muhaddithat_format(tmp_path: Path) -> None:
    f = tmp_path / "hadiths.csv"
    f.write_text('﻿id,URL,isnad,notes\n1,https://sunnah.com/bukhari:427,"1, 56, 53, 10511, 11065",\n'
                 '2,https://sunnah.com/bukhari:427,"1, 59, 53, 10511, 11065 ",note\n', encoding="utf-8")
    chains = mc.load_muhaddithat(f)
    assert [c.row for c in chains] == ["1", "2"] and {c.ref for c in chains} == {"bukhari:427"}
    certs = mc.hadith_bundles(chains)
    assert len(certs) == 1 and certs[0].k == 1 and certs[0].cut == [53]   # both routes meet at 53
    assert certs[0].vertices[0] == mc.PROPHET and certs[0].vertices[-1] == mc.COLLECTOR


def test_chains_from_records_multi_isnadset_layout() -> None:
    recs = [{"h": 7, "s": 2, "p": 2, "n": 30}, {"h": 7, "s": 2, "p": 1, "n": 1},
            {"h": 7, "s": 1, "p": 1, "n": 1}, {"h": 7, "s": 1, "p": 2, "n": 20}]
    chains = mc.chains_from_records(recs, "h", "s", "p", "n")
    assert [c.narrators for c in chains] == [(1, 20), (1, 30)] and chains[0].row == "7/1"


def _toy() -> list[mc.Chain]:
    rows = [(1, 53, 10, 20), (1, 54, 10, 20), (1, 55, 11, 20), (1, 53, 12), (1, 20)]
    return [mc.Chain(str(i), f"x:{i % 2}", r) for i, r in enumerate(rows)]


def test_bundles_and_skips() -> None:
    certs, skipped = mc.all_certs(_toy())
    by = {c.name: c for c in certs}
    assert skipped == {20: "heard directly from the Prophet in some chain (adjacent to the source)"}
    assert by["narrator_10"].k == 2 and by["narrator_10"].cut == [53, 54]
    corpus = by["corpus"]   # routes 1→20→0 and 1→53→12→0; every other route meets 20
    assert corpus.kind == "corpus" and corpus.k == 2
    assert mc.separates(corpus.edges, corpus.cut, mc.PROPHET, mc.COLLECTOR)
    assert {c.kind for c in certs} == {"hadith", "narrator", "corpus"}
    assert [mc.grade(k) for k in (0, 1, 2, 3)] == ["unconnected", "gharib", "aziz", "mashhur"]


def test_lean_rendering_and_held_graphs() -> None:
    long_chain = tuple([1, *range(100, 140), 900])
    chains = [*_toy(), mc.Chain("L", "long", long_chain), mc.Chain("M", "long", (1, 53, 900))]
    certs, skipped = mc.all_certs(chains)
    text = mc.lean_module(certs, skipped)
    assert "import Scripture.Core.Provenance.Menger" in text
    assert "kernel-certified separately, in `Scripture.Islamic.Generated.CorpusFlow`" in text  # > MAX_LEAN_VERTICES
    assert "theorem corroboration_numbers" in text and "_exact (fam : List Chain)" in text
    n10 = next(c for c in certs if c.name == "narrator_10")
    block = mc.lean_cert(n10)
    assert f"def narrator_10 : ExactCert {len(n10.vertices)} narrator_10_E 0 {len(n10.vertices) - 1}" in block
    st = mc.stats(certs, skipped, "abc")
    held = [c.name for c in certs if len(c.vertices) > mc.MAX_LEAN_VERTICES]
    assert held == ["hadith_long", "narrator_900", "corpus"]
    assert st["in_lean"] == len(certs) - len(held) and st["source"]["sha256_seen"] == "abc"
    assert st["narrator_chains_total"] >= st["narrator_corroboration_total"]
    assert set(st["distribution"]) == {"corpus", "hadith", "narrator"}


def test_main_missing_and_mismatch(tmp_path: Path) -> None:
    assert mc.main([], source=tmp_path / "none.csv") == 2
    f = tmp_path / "h.csv"
    f.write_text("id,URL,isnad,notes\n1,https://sunnah.com/a:1,\"1, 2, 3\",\n", encoding="utf-8")
    assert mc.main([], source=f) == 1


@needs_pinned
def test_rebuild_matches_committed(tmp_path: Path) -> None:
    lean, stats = tmp_path / "IsnadCerts.lean", tmp_path / "menger.json"
    assert mc.main([], lean_out=lean, stats_out=stats) == 0
    assert lean.read_text(encoding="utf-8") == mc.LEAN_OUT.read_text(encoding="utf-8")
    assert stats.read_text(encoding="utf-8") == mc.STATS_OUT.read_text(encoding="utf-8")
    assert mc.main(["--check"], lean_out=lean, stats_out=stats) == 0
    stats.write_text("{}", encoding="utf-8")
    assert mc.main(["--check"], lean_out=lean, stats_out=stats) == 1


def test_committed_stats_consistent() -> None:
    st = json.loads(mc.STATS_OUT.read_text(encoding="utf-8"))
    rows = st["certificates"]
    assert st["source"]["commit"] == mc.PIN["commit"]
    assert sum(r["in_lean"] for r in rows) == st["in_lean"]
    lean = mc.LEAN_OUT.read_text(encoding="utf-8")
    for r in rows:
        assert (f"def {r['name']} : ExactCert" in lean) == r["in_lean"]
        assert len(r["cut"]) == r["corroboration"] <= r["chains"]
