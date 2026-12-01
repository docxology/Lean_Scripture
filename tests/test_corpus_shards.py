"""Sharded corpora: parsers on upstream-format fixtures, blob packing, and the
committed shards against a rebuild from the pinned upstream cache (when fetched)."""

from __future__ import annotations

import hashlib
import json
import unicodedata
from pathlib import Path

import pytest

import corpus_shards as cs
from corpus_ingest import unpack_blob

ROOT = Path(__file__).resolve().parent.parent
PINNED = ROOT / ".cache" / "upstream" / "pinned"
SHARDS = ROOT / "data" / "corpus" / "shards"
needs_pinned = pytest.mark.skipif(not (PINNED / "oshb").exists(),
                                  reason="pinned upstreams not fetched (scripts/corpora.py fetch)")

GEN = """<osis><div><chapter osisID="Gen.1">
<verse osisID="Gen.1.1"><w lemma="b/7225" morph="HR/Ncfsa">בְּ/רֵאשִׁ֖ית</w> <w lemma="1254 a" morph="HVqp3ms">בָּרָ֣א</w><seg type="x-sof-pasuq">׃</seg></verse>
<verse osisID="Gen.1.2"><w morph="HC/Td/Ncbsa">וְ/הָ/אָ֗רֶץ</w><seg type="x-maqqef">־</seg><w morph="HTd/Ncmsa">הָ/אָרֶץ</w></verse>
</chapter></div></osis>"""


def make_oshb(tmp: Path) -> Path:
    wlc = tmp / "wlc"
    wlc.mkdir()
    for book in cs.OSIS_OT:
        body = GEN if book == "Gen" else f'<osis><verse osisID="{book}.1.1"><w morph="HNcmsa">דבר</w></verse></osis>'
        (wlc / f"{book}.xml").write_text(body, encoding="utf-8")
    return wlc


def test_parse_oshb_fixture(tmp_path: Path) -> None:
    units, codes = cs.parse_oshb(make_oshb(tmp_path))
    assert len(units) == len(cs.OSIS_OT) + 1
    gen1, gen2 = units[0], units[1]
    assert gen1.path == (1, 1, 1) and gen1.ref == "Gen.1.1"
    assert gen1.text == "בְּרֵאשִׁ֖ית בָּרָ֣א׃"           # morpheme slash removed, sof pasuq attached
    assert gen2.text == "וְהָאָ֗רֶץ־ הָאָרֶץ"             # maqqef attached to the preceding word
    assert codes["HNcmsa"] == len(cs.OSIS_OT) - 1
    assert list(codes) == sorted(codes)


def test_parse_sblgnt_fixture(tmp_path: Path) -> None:
    for book in cs.NT:
        name = {"1Cor": "1 Cor"}.get(book, book)
        (tmp_path / f"{book}.txt").write_text(f"{name} 1:1\tλόγος ἀρχῇ\nheader line\n", encoding="utf-8")
    units = cs.parse_sblgnt(tmp_path)
    assert len(units) == len(cs.NT)
    assert units[0].path == (40, 1, 1) and units[0].text == "λόγος ἀρχῇ"
    assert units[cs.NT.index("1Cor")].ref == "1Cor 1:1"


def test_parse_dhp_fixture(tmp_path: Path) -> None:
    (tmp_path / "dhp1-20_root-pli-ms.json").write_text(json.dumps(
        {"dhp1:0.1": "Yamakavagga", "dhp1:2": "manoseṭṭhā manomayā;", "dhp1:1": "Manopubbaṅgamā dhammā,",
         "dhp2:1": "Manopubbaṅgamā dhammā,"}), encoding="utf-8")
    units = cs.parse_dhp(tmp_path)
    assert [u.ref for u in units] == ["Dhp 1", "Dhp 2"]
    assert units[0].text == "Manopubbaṅgamā dhammā, manoseṭṭhā manomayā;"   # header dropped, ordered


def test_parse_mishnah_fixture(tmp_path: Path) -> None:
    f = tmp_path / "merged.json"
    f.write_text(json.dumps({"text": [["<b>מאימתי</b> קורין", ""], ["היה קורא"]]}), encoding="utf-8")
    units = cs.parse_mishnah(f, 1, "Mishnah Berakhot")
    assert [(u.path, u.ref) for u in units] == [((1, 1, 1), "Mishnah Berakhot 1:1"),
                                                ((1, 2, 1), "Mishnah Berakhot 2:1")]
    assert units[0].text == "מאימתי קורין"


def test_parse_tanzil_fixture(tmp_path: Path) -> None:
    f = tmp_path / "simple.json"
    f.write_text(json.dumps({"2": [{"verse": 1, "text": "الم"}], "1": [{"verse": 1, "text": "بسم الله"}]}),
                 encoding="utf-8")
    units = cs.parse_tanzil(f)
    assert [u.ref for u in units] == ["Q 1:1", "Q 2:1"]


RV_TEI = """<TEI xmlns="http://www.tei-c.org/ns/1.0"><text><body><div type="maṇḍala" n="1">
<div type="sūkta" n="001">
<lg xml:id="RV_1.001.01"><l n="1.001.01a">a<orig>̱</orig>gnim ī<orig>̍</orig>ḻe |</l>
<l n="1.001.01c">hotā<orig>̍</orig>raṁ  ratna<orig>̱</orig>dhātamam ||</l></lg>
<lg xml:id="RV_1.001.02"><l>agniḥ <hi>pūrvebhir</hi> ||</l></lg>
<lg><l>an untagged group is skipped</l></lg>
</div></div></body></text></TEI>"""


def test_parse_gretil_rv_fixture(tmp_path: Path) -> None:
    f = tmp_path / "rv.xml"
    f.write_text(RV_TEI, encoding="utf-8")
    units = cs.parse_gretil_rv(f)
    assert [(u.path, u.ref) for u in units] == [((1, 1, 1), "RV 1.1.1"), ((1, 1, 2), "RV 1.1.2")]
    assert units[0].text == "agnim īḻe | hotāraṁ ratnadhātamam ||"   # accents in <orig> dropped, spaces collapsed
    assert units[1].text == "agniḥ pūrvebhir ||"                       # other inline markup keeps its text


def test_parse_chinese_poetry_fixture(tmp_path: Path) -> None:
    f = tmp_path / "lunyu.json"
    f.write_text(json.dumps([{"chapter": "学而篇", "paragraphs": ["子曰：“学而时习之”", " "]},
                             {"chapter": "为政篇", "paragraphs": ["子曰：“为政以德”"]}], ensure_ascii=False),
                 encoding="utf-8")
    units = cs.parse_chinese_poetry(f, "Lunyu")
    assert [(u.path, u.ref) for u in units] == [((1, 1), "Lunyu 1.1"), ((2, 1), "Lunyu 2.1")]
    assert units[1].text == "子曰：“为政以德”"


def test_records_dedup_and_normalization() -> None:
    decomposed = unicodedata.normalize("NFD", "é")
    units = [cs.Unit((1,), "a", decomposed), cs.Unit((2,), "b", "é"), cs.Unit((3,), "c", "x")]
    recs, changes = cs.records(units, "t", verbatim=False)
    assert changes == 1 and len(recs) == 2                  # NFC makes a and b identical: one address
    assert [r.uid for r in recs] == sorted(r.uid for r in recs)
    vrecs, vchanges = cs.records(units, "t", verbatim=True)
    assert vchanges == 1 and len(vrecs) == 3                # verbatim keeps the decomposed text distinct
    assert any(r.text == decomposed for r in vrecs)


def test_build_shard_roundtrip(tmp_path: Path) -> None:
    units = [cs.Unit((1, 1), "r1", "alpha"), cs.Unit((1, 2), "r2", "beta"), cs.Unit((1, 3), "r3", "alpha")]
    res = cs.build_shard("demo", "test/demo", units, tmp_path, extra={"k": 1})
    blob = (tmp_path / "demo.bin").read_bytes()
    assert res.units == 2 and res.extra == {"source_units": 3, "duplicate_texts": 1, "k": 1}
    assert res.blob_sha256 == hashlib.sha256(blob).hexdigest() == cs.file_sha256(tmp_path / "demo.bin")
    assert sorted(t for _, t in unpack_blob(blob)) == ["alpha", "beta"]
    manifest = (tmp_path / "demo.manifest").read_text(encoding="utf-8").splitlines()
    assert manifest[1] == f"{res.blob_sha256}  demo.bin"
    loci = (tmp_path / "demo.loci").read_text(encoding="utf-8").splitlines()
    assert len(loci) == 3 and loci[0].split("\t")[1] == loci[2].split("\t")[1]   # repeats share an address


def test_committed_index_consistent() -> None:
    index = json.loads((SHARDS / "index.json").read_text(encoding="utf-8"))
    assert index["total_units"] == sum(s["units"] for s in index["shards"])
    for s in index["shards"]:
        blob = (SHARDS / f"{s['name']}.bin").read_bytes()
        assert hashlib.sha256(blob).hexdigest() == s["blob_sha256"]
        assert len(unpack_blob(blob)) == s["units"] == s["source_units"] - s["duplicate_texts"]
        assert len((SHARDS / f"{s['name']}.loci").read_text(encoding="utf-8").splitlines()) == s["source_units"]


@needs_pinned
def test_rebuild_matches_committed(tmp_path: Path) -> None:
    import importlib.util

    spec = importlib.util.spec_from_file_location("corpora", ROOT / "scripts" / "corpora.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    index = mod.build(tmp_path)
    for f in sorted(tmp_path.iterdir()):
        assert f.read_bytes() == (SHARDS / f.name).read_bytes(), f.name
    assert index["shards"][0]["morph_codes"] == len(
        (SHARDS / "oshb_morph_codes.tsv").read_text(encoding="utf-8").splitlines())
    assert mod.expand_braces("a/{x,y}.txt") == ["a/x.txt", "a/y.txt"]
