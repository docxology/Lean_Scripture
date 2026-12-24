"""MIDS certificates: chain reconstruction from synthetic workbooks, per-hadith bundles,
the Lean rendering, and the committed outputs against a rebuild from the pinned dataset.

No `built` fixture: the Lean check builds only the L2 subtree the module imports and
elaborates the single generated file (`lake env lean`)."""

from __future__ import annotations

import json
import zipfile
from pathlib import Path

import pytest

import menger_certs as mc
import mis_certs as mis
from tests.conftest import requires_lake

ROOT = Path(__file__).resolve().parent.parent
needs_pinned = pytest.mark.skipif(
    not all((mis.PINNED / name).exists() for name in mis.SHEETS.values()),
    reason="pinned MIDS workbooks not fetched (scripts/mis_certs.py fetch)")


# ------------------------------------------------------------- synthetic workbook writer

def write_xlsx(path: Path, rows: list[list[str]]) -> None:
    """A minimal single-sheet xlsx: row 0 = header; text as shared strings, numbers as
    numeric cells, the header's second column forced through inline strings."""
    shared: list[str] = []

    def shared_index(text: str) -> int:
        if text not in shared:
            shared.append(text)
        return shared.index(text)

    def cell_xml(col: str, row: int, text: str, kind: str) -> str:
        ref = f"{col}{row}"
        if text == "":
            return ""
        if kind == "shared":
            return f'<c r="{ref}" t="s"><v>{shared_index(text)}</v></c>'
        if kind == "inline":
            return f'<c r="{ref}" t="inlineStr"><is><t>{text}</t></is></c>'
        return f'<c r="{ref}"><v>{text}</v></c>'

    body = []
    for r, row in enumerate(rows, start=1):
        cells = []
        for c, text in enumerate(row):
            col = chr(ord("A") + c)
            kind = "shared" if c == 0 else ("inline" if c == 1 and r == 1 else
                                           ("num" if text.isdigit() else "shared"))
            cells.append(cell_xml(col, r, text, kind))
        body.append(f'<row r="{r}">{"".join(cells)}</row>')
    sheet = (f'<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
             f'<worksheet xmlns="{mis._SS[1:-1]}"><sheetData>{"".join(body)}</sheetData></worksheet>')
    with zipfile.ZipFile(path, "w") as zf:
        zf.writestr("xl/workbook.xml",
                    '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                    '<workbook xmlns="%s" xmlns:r="http://schemas.openxmlformats.org/'
                    'officeDocument/2006/relationships"><sheets>'
                    '<sheet name="Sheet1" sheetId="1" r:id="rId1"/></sheets></workbook>'
                    % mis._SS[1:-1])
        zf.writestr("xl/_rels/workbook.xml.rels",
                    '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                    '<Relationships xmlns="%s">'
                    '<Relationship Id="rId1" Type="http://schemas.openxmlformats.org/'
                    'officeDocument/2006/relationships/worksheet" Target="worksheets/sheet1.xml"/>'
                    '</Relationships>' % mis._REL[1:-1])
        zf.writestr("xl/worksheets/sheet1.xml", sheet)
        zf.writestr("xl/sharedStrings.xml",
                    '<?xml version="1.0" encoding="UTF-8" standalone="yes"?>'
                    f'<sst xmlns="{mis._SS[1:-1]}">{"".join(f"<si><t>{t}</t></si>" for t in shared)}</sst>')


# ------------------------------------------------------------- the mini dataset

CONTENT_HEADER = ["BookNo", "HadithNo", "ChapterNo", "UnitNo", "SanadCount",
                  "SanadWithNarratorsCount"]
NARRATOR_HEADER = ["Label", "NarratorID_Mapped"]
EDGE_HEADER = ["BookNo", "HadithNo", "ChapterNo", "UnitNo", "SanadNo",
               "sourceNarratorID", "targetNarratorID"]


def mini_sheets(content_rows=None, narrator_rows=None, edge_rows=None):
    """A two-hadith mini dataset: hadith 1 has two sanads meeting at 4, hadith 2 has
    one chain; narrator NM_01 exercises the non-numeric id mapping."""
    content = [CONTENT_HEADER,
               ["2", "1", "1", "1", "2", "1=3,2=3"],
               ["2", "2", "1", "1", "1", "1=2"]]
    narrators = [NARRATOR_HEADER] + [[f"narrator {i}", i] for i in ("2", "3", "4", "5", "NM_01")]
    edges = [EDGE_HEADER,
             ["2", "1", "1", "1", "1", "2", "3"],
             ["2", "1", "1", "1", "1", "3", "4"],
             ["2", "1", "1", "1", "2", "2", "NM_01"],
             ["2", "1", "1", "1", "2", "NM_01", "4"],
             ["2", "2", "1", "1", "1", "3", "4"]]
    return {"content": content_rows if content_rows is not None else content,
            "narrators": narrator_rows if narrator_rows is not None else narrators,
            "edges": edge_rows if edge_rows is not None else edges}


def mini_dir(tmp_path: Path, **overrides) -> Path:
    dest = tmp_path / "pinned"
    dest.mkdir(parents=True, exist_ok=True)
    sheets = mini_sheets(**overrides)
    for key, rows in sheets.items():
        write_xlsx(dest / mis.SHEETS[key], rows)
    return dest


# ------------------------------------------------------------- loader

def test_narrator_map() -> None:
    assert mis.narrator_map({"2", "3", "NM_01"}) == {"2": 2, "3": 3, "NM_01": mis.NONNUM_BASE}
    assert mis.narrator_map({"10845_1", "NM_02"}) == {"10845_1": mis.NONNUM_BASE,
                                                      "NM_02": mis.NONNUM_BASE + 1}


def test_load_mini_dataset(tmp_path: Path) -> None:
    data = mis.load(mini_dir(tmp_path))
    assert (data.hadiths, data.narrators, data.edges, len(data.chains)) == (2, 5, 5, 3)
    by_ref: dict[str, list[mc.Chain]] = {}
    for c in data.chains:
        by_ref.setdefault(c.ref, []).append(c)
    assert sorted(by_ref) == ["muslim:2:1", "muslim:2:2"]
    assert [c.narrators for c in by_ref["muslim:2:1"]] == [(2, 3, 4), (2, mis.NONNUM_BASE, 4)]
    assert by_ref["muslim:2:2"][0].narrators == (3, 4)
    assert by_ref["muslim:2:1"][0].row == "2:1:1:1:1"


def test_load_rejects_non_simple_path(tmp_path: Path) -> None:
    edges = mini_sheets(edge_rows=[EDGE_HEADER,
                                   ["2", "1", "1", "1", "1", "2", "3"],
                                   ["2", "1", "1", "1", "1", "2", "4"],   # second edge from 2
                                   ["2", "1", "1", "1", "2", "2", "NM_01"],
                                   ["2", "1", "1", "1", "2", "NM_01", "4"],
                                   ["2", "2", "1", "1", "1", "3", "4"]])
    with pytest.raises(mis.MisError, match="not a simple path"):
        mis.load(mini_dir(tmp_path, edge_rows=edges["edges"]))


def test_load_rejects_cycle_plus_path(tmp_path: Path) -> None:
    # one source, one sink and degrees at most 1 — but the group also holds a disjoint
    # cycle, so the walk never consumes all edges
    edges = mini_sheets(edge_rows=[EDGE_HEADER,
                                   ["2", "1", "1", "1", "1", "2", "3"],
                                   ["2", "1", "1", "1", "1", "3", "2"],
                                   ["2", "1", "1", "1", "1", "NM_01", "4"],
                                   ["2", "1", "1", "1", "1", "4", "5"]])
    with pytest.raises(mis.MisError, match="does not walk"):
        mis.load(mini_dir(tmp_path, edge_rows=edges["edges"]))


def test_load_rejects_unknown_narrator(tmp_path: Path) -> None:
    edges = mini_sheets(edge_rows=[EDGE_HEADER,
                                   ["2", "1", "1", "1", "1", "2", "3"],
                                   ["2", "1", "1", "1", "1", "3", "4"],
                                   ["2", "1", "1", "1", "2", "2", "NM_01"],
                                   ["2", "1", "1", "1", "2", "NM_01", "4"],
                                   ["2", "2", "1", "1", "1", "3", "99"]])   # 99 not a narrator
    with pytest.raises(mis.MisError, match="unknown narrator"):
        mis.load(mini_dir(tmp_path, edge_rows=edges["edges"]))


def test_load_rejects_bad_counts(tmp_path: Path) -> None:
    content = mini_sheets(content_rows=[CONTENT_HEADER,
                                        ["2", "1", "1", "1", "3", "1=3,2=3"],   # claims 3 sanads
                                        ["2", "2", "1", "1", "1", "1=2"]])
    with pytest.raises(mis.MisError, match="SanadCount disagrees"):
        mis.load(mini_dir(tmp_path, content_rows=content["content"]))
    content = mini_sheets(content_rows=[CONTENT_HEADER,
                                        ["2", "1", "1", "1", "2", "1=4,2=3"],   # wrong per-sanad count
                                        ["2", "2", "1", "1", "1", "1=2"]])
    with pytest.raises(mis.MisError, match="SanadWithNarratorsCount disagrees"):
        mis.load(mini_dir(tmp_path, content_rows=content["content"]))


def test_load_rejects_hadith_set_mismatch(tmp_path: Path) -> None:
    content = mini_sheets(content_rows=[CONTENT_HEADER,
                                        ["2", "1", "1", "1", "2", "1=3,2=3"],
                                        ["2", "2", "1", "1", "1", "1=2"],
                                        ["2", "3", "1", "1", "1", "1=2"]])   # no edges for hadith 3
    with pytest.raises(mis.MisError, match="disagree on the hadith set"):
        mis.load(mini_dir(tmp_path, content_rows=content["content"]))


def test_load_rejects_missing_sheet_and_columns(tmp_path: Path) -> None:
    with pytest.raises(mis.MisError, match="missing"):
        mis.load(tmp_path / "nowhere")
    sheets = mini_sheets()
    sheets["content"] = [["BookNo", "HadithNo"], ["2", "1"]]   # no SanadCount column
    with pytest.raises(mis.MisError, match="missing columns"):
        mis.load(mini_dir(tmp_path, content_rows=sheets["content"]))


# ------------------------------------------------------------- certificates

def test_toy_hadith_bundle() -> None:
    chains = [mc.Chain("a", "x:1", (2, 3, 4)), mc.Chain("b", "x:1", (2, 5, 4)),
              mc.Chain("c", "x:2", (2, 3))]
    certs = mis.hadith_bundles(chains)
    assert [c.label for c in certs] == ["x:1"]        # x:2 has a single chain
    c = certs[0]
    assert c.name == "hadith_x_1" and c.kind == "hadith" and c.source == mis.ORIGIN
    assert c.target == mc.COLLECTOR and c.chains == 2
    assert c.k == 1 and len(c.cut) == 1               # both sanads meet at 2 and 4
    assert mc.separates(c.edges, c.cut, mis.ORIGIN, mc.COLLECTOR)
    assert c.vertices[0] == mis.ORIGIN and c.vertices[-1] == mc.COLLECTOR


def test_disjoint_bundles_get_two() -> None:
    chains = [mc.Chain("a", "x:1", (2, 3, 4)), mc.Chain("b", "x:1", (5, 6, 7))]
    c = mis.hadith_bundles(chains)[0]
    assert c.k == 2 and len(c.cut) == 2 and mc.grade(c.k) == "aziz"


def test_vertex_cap_and_subset_bound() -> None:
    chains = [mc.Chain("a", "x:1", tuple(range(2, 42))),
              mc.Chain("b", "x:1", tuple(range(100, 140)))]
    certs = mis.hadith_bundles(chains)
    assert len(certs[0].vertices) == 82               # over the 30-vertex kernel cap
    shown, held = mis.select_shown(certs, None)
    assert shown == [] and [c.name for c in held] == ["hadith_x_1"]

    chains = [mc.Chain(str(i), f"x:{i}", (2, 3, 4)) for i in range(3)]
    for ref in ("x:0", "x:1", "x:2"):                 # three certifiable bundles
        chains.append(mc.Chain(ref + "-2", ref, (2, 5, 4)))
    certs = mis.hadith_bundles(chains)
    assert len(certs) == 3
    shown, held = mis.select_shown(certs, 2)
    assert [c.label for c in shown] == ["x:0", "x:1"] and [c.label for c in held] == ["x:2"]


# ------------------------------------------------------------- rendering and stats

def _toy_data() -> mis.MisData:
    chains = [mc.Chain("a", "x:1", (2, 3, 4)), mc.Chain("b", "x:1", (2, 5, 4)),
              mc.Chain("c", "x:2", (7, 8))]
    return mis.MisData(chains, 2, 5, 5)


def test_lean_rendering_and_held_graphs() -> None:
    data = _toy_data()
    certs = mis.hadith_bundles(data.chains)
    long_chains = [mc.Chain("L1", "x:3", tuple(range(2, 42))),
                   mc.Chain("L2", "x:3", tuple(range(100, 140)))]
    certs += mis.hadith_bundles(long_chains)
    shown, held = mis.select_shown(certs, None)
    text = mis.lean_module(data, certs, shown, held, None)
    assert "import Scripture.Core.Provenance.Menger" in text
    assert "namespace Scripture.Islamic.Generated.IsnadMIS" in text
    assert "not certified here: 1 bundles exceed the kernel budget" in text
    assert "theorem corroboration_numbers" in text and "_exact (fam : List Chain)" in text
    c = shown[0]
    block = mis.lean_cert(c)
    assert f"def {c.name} : ExactCert {len(c.vertices)} {c.name}_E 0 {len(c.vertices) - 1}" in block
    assert "virtual origin" in block and "virtual collector" in block


def test_subset_bound_in_rendering() -> None:
    data = _toy_data()
    certs = mis.hadith_bundles(data.chains) + mis.hadith_bundles(
        [mc.Chain("d", "x:4", (2, 3, 4)), mc.Chain("e", "x:4", (2, 5, 4))])
    shown, held = mis.select_shown(certs, 1)
    text = mis.lean_module(data, certs, shown, held, 1)
    assert "the first 1 of them in reference order" in text
    assert "not certified here: 1 further bundles lie beyond the kernel-checked subset" in text


def test_stats_shape() -> None:
    data = _toy_data()
    certs = mis.hadith_bundles(data.chains)
    shown, held = mis.select_shown(certs, None)
    st = mis.stats(data, certs, shown, held, None, {"f.xlsx": "abc"})
    assert st["schema"] == "lean-scripture-mis-v1"
    assert st["dataset"] == {"hadiths": 2, "narrators": 5, "edges": 5, "chains": 3,
                             "multi_chain_hadiths": 1, "single_chain_hadiths": 1}
    assert st["distribution"] == {"hadith": {"1": 1}}
    assert st["in_lean"] == 1 and st["lean_subset_bound"] is None
    assert st["skipped_vertex_cap"] == 0 and st["skipped_subset_bound"] == 0
    assert st["source"]["files"] == {"f.xlsx": "abc"} and st["source"]["doi"] == mis.PIN["doi"]


def test_skip_reasons_in_stats() -> None:
    data = mis.MisData([mc.Chain("a", "x:1", tuple(range(2, 42))),
                        mc.Chain("b", "x:1", tuple(range(100, 140))),
                        mc.Chain("c", "x:2", (2, 3, 4)), mc.Chain("d", "x:2", (2, 5, 4))],
                       2, 80, 82)
    certs = mis.hadith_bundles(data.chains)
    shown, held = mis.select_shown(certs, None)
    st = mis.stats(data, certs, shown, held, None, {})
    by_name = {r["name"]: r for r in st["certificates"]}
    assert by_name["hadith_x_1"]["skip"] == "over the kernel vertex cap"
    assert by_name["hadith_x_1"]["in_lean"] is False
    assert by_name["hadith_x_2"]["in_lean"] is True and by_name["hadith_x_2"]["skip"] is None
    assert st["skipped_vertex_cap"] == 1 and st["in_lean"] == 1


# ------------------------------------------------------------- main and committed outputs

def test_fetch_workbooks_downloads_and_verifies(tmp_path: Path, monkeypatch) -> None:
    pinned = tmp_path / "pinned"
    meta_dir = tmp_path / "meta"
    meta_dir.mkdir()
    payloads: dict[str, bytes] = {}
    for key, name in mis.SHEETS.items():
        blob = tmp_path / f"source-{key}.xlsx"
        blob.write_bytes(f"workbook-{key}".encode())
        payloads[name] = blob.read_bytes()
        meta = meta_dir / f"{key}.json"
        meta.write_text(json.dumps({"status": "OK", "url": blob.as_uri()}), encoding="utf-8")
        monkeypatch.setitem(mis.FILE_API, name, meta.as_uri())
        monkeypatch.setitem(mis.FILE_SHA256, name, mc.file_sha256(blob))
    assert mis.fetch_workbooks(pinned) == 0
    for name, data in payloads.items():
        assert (pinned / name).read_bytes() == data


def test_fetch_workbooks_rejects_bad_checksum(tmp_path: Path, monkeypatch) -> None:
    pinned = tmp_path / "pinned"
    blob = tmp_path / "tampered.xlsx"
    blob.write_bytes(b"tampered")
    meta = tmp_path / "meta.json"
    meta.write_text(json.dumps({"status": "OK", "url": blob.as_uri()}), encoding="utf-8")
    for name in mis.SHEETS.values():
        monkeypatch.setitem(mis.FILE_API, name, meta.as_uri())
        monkeypatch.setitem(mis.FILE_SHA256, name, "0" * 64)
    assert mis.fetch_workbooks(pinned) == 1


def test_main_missing_and_mismatch(tmp_path: Path) -> None:
    assert mis.main([], pinned=tmp_path / "none") == 2
    pinned = tmp_path / "pinned"
    pinned.mkdir()
    for name in mis.SHEETS.values():
        (pinned / name).write_bytes(b"not the workbook")
    assert mis.main([], pinned=pinned) == 1


@needs_pinned
def test_rebuild_matches_committed(tmp_path: Path) -> None:
    lean, stats = tmp_path / "IsnadMIS.lean", tmp_path / "mis.json"
    assert mis.main([], lean_out=lean, stats_out=stats) == 0
    assert lean.read_text(encoding="utf-8") == mis.LEAN_OUT.read_text(encoding="utf-8")
    assert stats.read_text(encoding="utf-8") == mis.STATS_OUT.read_text(encoding="utf-8")
    assert mis.main(["--check"], lean_out=lean, stats_out=stats) == 0
    stats.write_text("{}", encoding="utf-8")
    assert mis.main(["--check"], lean_out=lean, stats_out=stats) == 1


def test_committed_dataset_counts() -> None:
    st = json.loads(mis.STATS_OUT.read_text(encoding="utf-8"))
    ds = st["dataset"]
    assert (ds["hadiths"], ds["narrators"], ds["edges"]) == (7748, 2092, 63642)
    assert (ds["chains"], ds["multi_chain_hadiths"], ds["single_chain_hadiths"]) == (14155, 3586, 4162)
    assert st["source"]["sha256"] == mis.PIN["sha256"]


def test_committed_stats_consistent() -> None:
    st = json.loads(mis.STATS_OUT.read_text(encoding="utf-8"))
    rows = st["certificates"]
    assert st["source"]["doi"] == mis.PIN["doi"]
    assert sum(r["in_lean"] for r in rows) == st["in_lean"]
    assert st["in_lean"] + st["skipped_vertex_cap"] + st["skipped_subset_bound"] == len(rows)
    lean = mis.LEAN_OUT.read_text(encoding="utf-8")
    for r in rows:
        assert (f"def {r['name']} : ExactCert" in lean) == r["in_lean"]
        assert len(r["cut"]) == r["corroboration"] <= r["chains"]


@requires_lake
def test_lean_module_elaborates() -> None:
    from lake_orchestrator import check_file, run_lake
    olean = ROOT / "lean" / ".lake" / "build" / "lib" / "lean" / "Scripture" / \
        "Core" / "Provenance" / "Menger.olean"
    if not olean.exists():   # build just the imported L2 subtree, not the whole package
        dep = run_lake(["build", "Scripture.Core.Provenance.Menger"])
        assert dep.ok, dep.output[-2000:]
    result = check_file(mis.LEAN_OUT, timeout=1800)
    assert result.ok, result.output[-4000:]