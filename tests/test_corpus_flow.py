"""Corpus flow decomposition: the witness set, known-answer toy graphs, refusal of
tampered decompositions, the Lean rendering, and the committed outputs against a
rebuild from the pinned dataset."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

import corpus_flow as cf
import menger_certs as mc

needs_pinned = pytest.mark.skipif(not mc.SOURCE_CSV.exists(),
                                  reason="pinned isnād dataset not fetched (scripts/menger_certs.py fetch)")

S = mc.PROPHET          # the corpus certificate always appends the virtual collector 0


def test_reachable_without_cut() -> None:
    edges = [(S, 2), (2, mc.COLLECTOR), (S, 3), (3, mc.COLLECTOR), (2, 3)]
    assert cf.reachable_without_cut(edges, [2, 3], S, mc.COLLECTOR) == [S]
    assert cf.reachable_without_cut(edges, [], S, mc.COLLECTOR) == sorted([S, 2, 3, mc.COLLECTOR])


def _toy_cert() -> mc.Cert:
    # two disjoint routes to the virtual collector 0
    chains = [mc.Chain("0", "a", (S, 2, 5)), mc.Chain("1", "b", (S, 3, 6))]
    return cf.certificate(chains)


def test_bottleneck_corpus_decomposition() -> None:
    # five chains all pass through narrator 4 (the hadith of intentions shape)
    chains = [mc.Chain(str(i), "x", (S, 2, 3, 4, x, 99)) for i, x in enumerate((5, 6, 7, 8, 9))]
    cert = cf.certificate(chains)
    report = cf.verify(cert)
    assert cert.k == 1
    assert report["reachset"] == [S]          # the cut blocks the only route after the source
    assert mc.separates(cert.edges, cert.cut, S, mc.COLLECTOR)


def test_two_strand_corpus_saturates_the_cut() -> None:
    cert = _toy_cert()
    report = cf.verify(cert)
    assert cert.k == 2 and len(cert.cut) == 2
    assert sorted(report["cut_hits"]) == sorted(cert.cut)
    assert S in report["reachset"] and mc.COLLECTOR not in report["reachset"]


def test_verify_rejects_tampered_decomposition() -> None:
    cert = _toy_cert()
    short = mc.Cert(cert.name, cert.kind, cert.label, cert.chains, cert.edges,
                    cert.source, cert.target, cert.paths, cert.cut[:1], cert.seen)
    with pytest.raises(cf.DecompositionError, match="disagree"):
        cf.verify(short)
    dup = [list(p) for p in cert.paths]
    dup[1] = list(dup[0])                     # both routes now share every interior vertex
    overlap = mc.Cert(cert.name, cert.kind, cert.label, cert.chains, cert.edges,
                      cert.source, cert.target, dup, cert.cut, cert.seen)
    with pytest.raises(cf.DecompositionError, match="interior"):
        cf.verify(overlap)


def test_lean_rendering_and_stats() -> None:
    cert = _toy_cert()
    report = cf.verify(cert)
    text = cf.lean_module(cert, report["reachset"], "abc")
    assert "import Scripture.Core.Provenance.Menger" in text
    assert "theorem corpus_exact" in text and "theorem corroboration" in text
    assert "def corpusCert : ExactCert" in text
    assert "theorem iter_in" in text and "theorem checked" in text
    st = cf.stats(cert, report["reachset"], report["cut_hits"], "abc")
    assert st["corroboration"] == 2 and st["source"]["sha256_seen"] == "abc"
    assert st["decomposition"]["reachset"] == report["reachset"]
    assert st["graph"]["vertices"] == len(cert.vertices)


def test_main_missing_and_mismatch(tmp_path: Path) -> None:
    assert cf.main([], source=tmp_path / "none.csv") == 2
    f = tmp_path / "h.csv"
    f.write_text("id,URL,isnad,notes\n1,https://sunnah.com/a:1,\"1, 2, 3\",\n", encoding="utf-8")
    assert cf.main([], source=f) == 1


@needs_pinned
def test_rebuild_matches_committed(tmp_path: Path) -> None:
    lean, stats = tmp_path / "CorpusFlow.lean", tmp_path / "corpus_flow.json"
    assert cf.main([], lean_out=lean, stats_out=stats) == 0
    assert lean.read_text(encoding="utf-8") == cf.LEAN_OUT.read_text(encoding="utf-8")
    assert stats.read_text(encoding="utf-8") == cf.STATS_OUT.read_text(encoding="utf-8")
    assert cf.main(["--check"], lean_out=lean, stats_out=stats) == 0
    stats.write_text("{}", encoding="utf-8")
    assert cf.main(["--check"], lean_out=lean, stats_out=stats) == 1


def test_committed_stats_consistent() -> None:
    st = json.loads(cf.STATS_OUT.read_text(encoding="utf-8"))
    assert st["source"]["commit"] == mc.PIN["commit"]
    d = st["decomposition"]
    assert st["corroboration"] == len(d["paths"]) == len(d["cut"]) == len(d["cut_hits"])
    assert sorted(d["cut_hits"]) == sorted(d["cut"])
    assert d["reachset_size"] == len(d["reachset"]) and mc.COLLECTOR not in d["reachset"]
    assert st["kernel_certificate"]["module"] == "Scripture.Islamic.Generated.CorpusFlow"
    assert "theorem corpus_exact" in cf.LEAN_OUT.read_text(encoding="utf-8")


def test_agrees_with_menger_corpus_certificate() -> None:
    st = json.loads(cf.STATS_OUT.read_text(encoding="utf-8"))
    mj = json.loads(mc.STATS_OUT.read_text(encoding="utf-8"))
    corpus = next(r for r in mj["certificates"] if r["kind"] == "corpus")
    assert st["corroboration"] == corpus["corroboration"]
    assert st["decomposition"]["cut"] == corpus["cut"]
    assert st["graph"] == {"chains": corpus["chains"], "vertices": corpus["vertices"],
                           "edges": corpus["edges"]}