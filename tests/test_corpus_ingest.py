"""Gate 1: deterministic, byte-identical Layer-0 ingestion."""

from __future__ import annotations

import hashlib
import json
import unicodedata
from pathlib import Path

import pytest

import corpus_ingest as ci

SNAPSHOT = Path(__file__).resolve().parent.parent / "data" / "upstream" / "sample_corpus.json"


def test_normalize_is_nfc() -> None:
    decomposed = "é"
    assert ci.normalize(decomposed) == unicodedata.normalize("NFC", decomposed) == "é"


def test_digest_and_uid_agree() -> None:
    text = "In the beginning God created the heaven and the earth."
    d = ci.digest(text)
    assert d == hashlib.sha256(text.encode()).hexdigest()
    assert ci.uid64(text) == int(d[:16], 16)


def test_digest_normalizes_first() -> None:
    assert ci.digest("é") == ci.digest("é")


def test_build_records_sorted_and_complete() -> None:
    records = ci.build_records(ci.load_snapshot(SNAPSHOT))
    assert len(records) == 18
    uids = [r.uid for r in records]
    assert uids == sorted(uids) and len(set(uids)) == len(uids)


def _snap(units: list[dict]) -> dict:
    return {"snapshot": "t", "units": units}


def _unit(**kw: object) -> dict:
    base = {"tradition": "chinese/yijing", "path": [1], "text": "乾", "ref": "x"}
    base.update(kw)
    return base


@pytest.mark.parametrize(
    "unit, message",
    [
        (_unit(tradition="martian/canon"), "unknown tradition"),
        (_unit(path=[]), "malformed unit path"),
        (_unit(path=[0]), "malformed unit path"),
        (_unit(path=[1.1]), "malformed unit path"),
        (_unit(path=[True]), "malformed unit path"),
        (_unit(path="123"), "malformed unit path"),
        (_unit(text=""), "empty text"),
    ],
)
def test_build_records_rejects(unit: dict, message: str) -> None:
    with pytest.raises(ci.IngestError, match=message):
        ci.build_records(_snap([unit]))


def test_conflicting_locus_rejected() -> None:
    with pytest.raises(ci.IngestError, match="duplicate locus"):
        ci.build_records(_snap([_unit(), _unit(text="坤")]))


def test_uid_collision_rejected() -> None:
    with pytest.raises(ci.IngestError, match="collision"):
        ci.build_records(_snap([_unit(ref="a"), _unit(ref="b", path=[2])]))


def test_load_snapshot_validates(tmp_path: Path) -> None:
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"units": []}), encoding="utf-8")
    with pytest.raises(ci.IngestError):
        ci.load_snapshot(bad)


def test_pack_unpack_roundtrip() -> None:
    records = ci.build_records(ci.load_snapshot(SNAPSHOT))
    blob = ci.pack_blob(records)
    assert ci.unpack_blob(blob) == [(r.uid, r.text) for r in records]


@pytest.mark.parametrize("blob", [b"SCR", b"XXXX\x00\x01\x00\x00\x00\x00", b"SCRB\x00\x02\x00\x00\x00\x00"])
def test_unpack_rejects_bad_headers(blob: bytes) -> None:
    with pytest.raises(ci.IngestError):
        ci.unpack_blob(blob)


def test_manifest_and_stub_rendering() -> None:
    records = ci.build_records(ci.load_snapshot(SNAPSHOT))
    blob = ci.pack_blob(records)
    manifest = ci.render_manifest("snap", records, blob)
    assert manifest.splitlines()[1].endswith("sample.bin")
    assert len(manifest.splitlines()) == 2 + len(records)
    stub = ci.render_lean_stub("snap", records, blob)
    assert "theorem uids_nodup" in stub and f"entries.length = {len(records)}" in stub
    assert ci._lean_str('a"b\\c') == '"a\\"b\\\\c"'


def test_ingest_is_deterministic(tmp_path: Path) -> None:
    a = ci.ingest(SNAPSHOT, tmp_path / "a", tmp_path / "a" / "Sample.lean")
    b = ci.ingest(SNAPSHOT, tmp_path / "b", tmp_path / "b" / "Sample.lean")
    for x, y in [(a.blob_path, b.blob_path), (a.manifest_path, b.manifest_path), (a.stub_path, b.stub_path)]:
        assert x.read_bytes() == y.read_bytes()
    assert a.count == 18 and a.blob_sha256 == b.blob_sha256


def test_committed_outputs_match_regeneration(root: Path, tmp_path: Path) -> None:
    """Gate 1 proper: the committed blob, manifest and Lean stub are reproducible."""
    res = ci.ingest(SNAPSHOT, tmp_path, tmp_path / "Sample.lean")
    assert res.blob_path.read_bytes() == (root / "data/corpus/sample.bin").read_bytes()
    assert res.manifest_path.read_bytes() == (root / "data/corpus/MANIFEST.sha256").read_bytes()
    stub = root / "lean/Scripture/Core/Corpus/Generated/Sample.lean"
    assert res.stub_path.read_bytes() == stub.read_bytes()
