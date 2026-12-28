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
LOCK = json.loads((ROOT / "data/upstream/sources.lock.json").read_text())
needs_pinned = pytest.mark.skipif(not all((PINNED / key).is_file() for key in LOCK),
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


def test_parse_chinese_poetry_single_chapter_and_shijing(tmp_path: Path) -> None:
    f = tmp_path / "daxue.json"
    f.write_text(json.dumps({"chapter": "大學", "paragraphs": ["大學之道，在明明德", "所謂誠其意者"]},
                            ensure_ascii=False), encoding="utf-8")
    assert [(u.path, u.ref) for u in cs.parse_chinese_poetry(f, "Daxue")] == [((1, 1), "Daxue 1.1"),
                                                                             ((1, 2), "Daxue 1.2")]
    g = tmp_path / "shijing.json"
    g.write_text(json.dumps([{"title": "关雎", "chapter": "国风", "section": "周南",
                              "content": ["关关雎鸠，在河之洲。", "参差荇菜，左右流之。"]},
                             {"title": "葛覃", "chapter": "国风", "section": "周南", "content": ["葛之覃兮", " "]}],
                            ensure_ascii=False), encoding="utf-8")
    units = cs.parse_shijing(g)
    assert [(u.path, u.ref) for u in units] == [((1, 1), "Shijing 1.1"), ((1, 2), "Shijing 1.2"),
                                                ((2, 1), "Shijing 2.1")]


def test_parse_pali_book_fixture(tmp_path: Path) -> None:
    d = tmp_path / "snp" / "vagga1"
    d.mkdir(parents=True)
    (d / "snp1.2_root-pli-ms.json").write_text(json.dumps(
        {"snp1.2:0.1": "Dhaniyasutta", "snp1.2:1.1": "Pakkodano duddhakhīrohamasmi,", "snp1.2:1.2": "anutīre mahiyā"}),
        encoding="utf-8")
    (d / "snp1.10_root-pli-ms.json").write_text(json.dumps({"snp1.10:1.1": "dasama", "snp1.10:2.1": " "}),
                                                 encoding="utf-8")
    (d / "snp1.1_root-pli-ms.json").write_text(json.dumps(
        {"snp1.1:2.1": "dutiya", "snp1.1:1.2": "Visaṭaṁ sappavisaṁva osadhehi;",
         "snp1.1:1.1": "Yo uppatitaṁ vineti kodhaṁ,"}), encoding="utf-8")
    units = cs.parse_pali_book(tmp_path / "snp", "snp", "Snp", 5)
    assert [(u.path, u.ref) for u in units] == [((5, 1, 1), "Snp 1.1:1"), ((5, 1, 2), "Snp 1.1:2"),
                                                ((5, 2, 1), "Snp 1.2:1"), ((5, 3, 1), "Snp 1.10:1")]
    assert units[0].text == "Yo uppatitaṁ vineti kodhaṁ, Visaṭaṁ sappavisaṁva osadhehi;"   # line order, header dropped


MARKED_TEI = """<TEI xmlns="http://www.tei-c.org/ns/1.0"><text><body><div>
<p>a title paragraph is ignored</p>
<lg><l>na svato nāpi parato /</l>
<l>utpannā jātu vidyante bhāvāḥ // MMK_1.1 //</l></lg>
<l>yogaś cittavṛttinirodhaḥ || MMK_1.2 ||</l>
<lg><l>uśan<orig>́</orig> ha vai /</l><l>tasya ha // MMK_2,1.3 //</l></lg>
<l>a trailing line without a marker is not a unit</l>
</div></body></text></TEI>"""


def test_parse_gretil_marked_fixture(tmp_path: Path) -> None:
    f = tmp_path / "mmk.xml"
    f.write_text(MARKED_TEI, encoding="utf-8")
    units = cs.parse_gretil_marked(f, "MMK", "MMK")
    assert [(u.path, u.ref) for u in units] == [((1, 1), "MMK 1.1"), ((1, 2), "MMK 1.2"), ((2, 1, 3), "MMK 2.1.3")]
    assert units[0].text == "na svato nāpi parato utpannā jātu vidyante bhāvāḥ"   # daṇḍas and marker removed
    assert units[2].text == "uśan ha vai tasya ha"                                # <orig> dropped


def test_parse_lds_and_scrollmapper_fixtures(tmp_path: Path) -> None:
    f = tmp_path / "bom.json"
    f.write_text(json.dumps({"books": [{"book": "1 Nephi", "chapters": [{"chapter": 1, "verses": [
        {"reference": "1 Nephi 1:1", "text": "I, Nephi, ", "verse": 1},
        {"reference": "1 Nephi 1:2", "text": " ", "verse": 2}]}]}]}), encoding="utf-8")
    assert [(u.path, u.ref, u.text) for u in cs.parse_lds(f)] == [((1, 1, 1), "1 Nephi 1:1", "I, Nephi,")]
    g = tmp_path / "vg.json"
    g.write_text(json.dumps({"translation": "VulgClementine", "books": [
        {"name": "Genesis", "chapters": [{"chapter": 1, "verses": [{"verse": 1, "text": "In principio"}]}]},
        {"name": "Exodus", "chapters": [{"chapter": 2, "verses": [{"verse": 3, "text": "Haec"}]}]}]}),
        encoding="utf-8")
    assert [(u.path, u.ref) for u in cs.parse_scrollmapper(g, "Vg")] == [((1, 1, 1), "Vg Genesis 1:1"),
                                                                         ((2, 2, 3), "Vg Exodus 2:3")]


def test_parse_shabados_bani_fixture(tmp_path: Path) -> None:
    (tmp_path / "collections" / "banis").mkdir(parents=True)
    (tmp_path / "collections" / "banis" / "JAPJ.toml").write_text(
        '[name]\nLatn = "Jap Ji Sahib"\n\n[[sections]]\nlines = [ "0NVY", "RBP6" ]\n', encoding="utf-8")
    assert cs.shabados_line_path("0NVY") == "collections/lines/0/0N/0NVY.toml"
    records = {"0NVY": ("ੴ ਸਤਿ ਨਾਮੁ", 1, 1), "RBP6": ("॥ ਜਪੁ ॥", 1, 1)}
    for line_id, (data, page, line) in records.items():
        path = tmp_path / cs.shabados_line_path(line_id)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f'[[content]]\nasset = "X"\ntype = "translation"\ndata = "t"\n\n'
                        f'[[content]]\nasset = "SSA2"\ntype = "primary"\ndata = " {data} "\npage = {page}\n'
                        f'line = {line}\n', encoding="utf-8")
    units = cs.parse_shabados_bani(tmp_path, "JAPJ", "SGGS")
    assert [(u.path, u.ref, u.text) for u in units] == [((1, 1, 1), "SGGS 1:1.1", "ੴ ਸਤਿ ਨਾਮੁ"),
                                                        ((1, 1, 2), "SGGS 1:1.2", "॥ ਜਪੁ ॥")]   # tuks of one line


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
    oshb = next(s for s in index["shards"] if s["name"] == "oshb")
    assert oshb["morph_codes"] == len(
        (SHARDS / "oshb_morph_codes.tsv").read_text(encoding="utf-8").splitlines())
    assert mod.expand_braces("a/{x,y}.txt") == ["a/x.txt", "a/y.txt"]


@needs_pinned
def test_selected_roots_are_locked(tmp_path: Path) -> None:
    import importlib.util
    import shutil

    spec = importlib.util.spec_from_file_location("corpora", ROOT / "scripts" / "corpora.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    base = tmp_path / "nidana"
    shutil.copytree(PINNED / "nidana", base)
    original = mod.nidana_units(base)
    (base / "sn12.3_root-pli-ms.json").write_text('{"sn12.3:1.1":"extra"}')
    assert mod.nidana_units(base) == original
    next(base.rglob("sn12.67_root-pli-ms.json")).write_bytes(b"{}")
    with pytest.raises(ValueError, match="mismatched nidana pin"):
        mod.nidana_units(base)
    assert mod.fetch("unknown-shard") == 1

def test_no_ambiguous_witnesses(tmp_path: Path) -> None:
    first = cs.Unit((1,), "A", "alpha")
    for invalid in [cs.Unit((1,), "B", "beta"), cs.Unit((2,), "A", "beta"),
                    cs.Unit((2,), "B", ""), cs.Unit((False,), "C", "gamma")]:
        with pytest.raises(ValueError):
            cs.build_shard("bad", "demo", [first, invalid], tmp_path)
    a = cs.build_shard("a", "demo", [first], tmp_path)
    b = cs.build_shard("b", "demo", [first, cs.Unit((2,), "B", "beta")], tmp_path)
    assert cs.distinct_addresses(tmp_path, [a, b]) == 2


def test_distinct_global_addresses() -> None:
    index = json.loads((SHARDS / "index.json").read_text())
    uids = []
    for shard in index["shards"]:
        keys = {line.split("\t")[1] for line in (SHARDS / (shard["name"] + ".loci")).read_text().splitlines()}
        assert len(keys) == shard["units"]
        uids.extend(keys)
    assert len(set(uids)) == index["distinct_uids"] < index["total_units"]


@needs_pinned
def test_elements_sections_and_critical_marks(tmp_path: Path) -> None:
    path = PINNED / "elements/papers/mathematics/euclid-elements-i/text.md"
    units = cs.parse_elements(path)
    assert [sum(u.path[0] == s for u in units) for s in (1,2,3)] == [23,5,9]
    assert units[-1].text.endswith("]") and units[-6].text.startswith("[")
    assert units[-9].text.startswith("Τὰ τῷ")
    original = path.read_text()
    for changed in (original.replace("α΄.", "β΄.", 1), original.replace("## Ὅροι.", "## Wrong"),
                    original.rsplit("[θ΄.", 1)[0]):
        bad = tmp_path / "bad.md"
        bad.write_text(changed)
        with pytest.raises(ValueError):
            cs.parse_elements(bad)


def test_johns_boundaries(tmp_path: Path) -> None:
    # Structural fixtures. Check the real numbered text separately below.
    path = tmp_path / "johns.txt"
    parts = [f"section {n}.  word\nwrap" + ("\nNOTE.--Here five columns..." if n == 65 else "")
             for n in [*range(1, 66), *range(100, 283)]]
    text = "intro\n" + "\n".join(parts) + "\n* * * * *\nepilogue"
    path.write_text(text)
    units = cs.parse_hammurabi(path)
    assert len(units) == 248 and all(u.text == "word wrap" for u in units)
    for token in ("section 1.", "section 194.", "NOTE.--Here five columns", "* * * * *"):
        path.write_text(text.replace(token, "absent"))
        with pytest.raises(ValueError):
            cs.parse_hammurabi(path)


def test_johns_real_text_and_lacuna() -> None:
    rows = (SHARDS / "hammurabi.loci").read_text().splitlines()
    assert [int(r.split("\t")[0]) for r in rows] == [*range(1, 66), *range(100, 283)]
    texts = dict(unpack_blob((SHARDS / "hammurabi.bin").read_bytes()))

    def section(n):
        row, = [line for line in rows if line.endswith(f"Johns §{n}")]
        return texts[int(row.split("\t")[1], 16)]

    assert "NOTE" not in section(65)
    assert section(100).startswith(". . .")
    assert "mina" in section(198) and "half his price" in section(199)
    assert "judgements of righteousness" not in section(282)
