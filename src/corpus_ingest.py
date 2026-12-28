"""Deterministic Layer-0 corpus ingestion (CI Gate 1).

Reads a pinned upstream snapshot (JSON), normalizes every unit to Unicode NFC,
assigns a SHA-256 content digest and a 64-bit uid (first eight digest bytes,
big-endian), packs the texts into the ``SCRB`` binary blob read by
``lean/Scripture/Core/Corpus/Blob.lean``, and emits

* ``<out>/sample.bin``          — packed corpus,
* ``<out>/MANIFEST.sha256``     — blob digest plus one line per unit,
* ``<lean stub>``               — kernel-checked metadata module.

Running the ingester twice on the same snapshot must produce byte-identical
outputs; ``tests/test_corpus_ingest.py`` enforces this.
"""

from __future__ import annotations

import hashlib
import json
import struct
import unicodedata
from dataclasses import dataclass
from pathlib import Path

MAGIC = b"SCRB"
VERSION = 1
HEADER = struct.Struct(">4sHI")
INDEX_ROW = struct.Struct(">QII")

#: Lean constructor spelling for every ``family/variant`` tradition key.
TRADITIONS: dict[str, str] = {
    "biblical/protestant66": ".biblical .protestant66",
    "biblical/catholic73": ".biblical .catholic73",
    "biblical/orthodox81": ".biblical .orthodox81",
    "biblical/tanakh": ".biblical .tanakh",
    "talmudic/bavli": ".talmudic .bavli",
    "talmudic/yerushalmi": ".talmudic .yerushalmi",
    "talmudic/mishnah": ".talmudic .mishnah",
    "quranic/hafs": ".quranic .hafs",
    "quranic/warsh": ".quranic .warsh",
    "hadith/bukhari": ".hadith .bukhari",
    "hadith/muslim": ".hadith .muslim",
    "vedic/rig": ".vedic .rig",
    "buddhist/paliTipitaka": ".buddhist .paliTipitaka",
    "jain/svetambara": ".jain .svetambara",
    "jain/digambara": ".jain .digambara",
    "chinese/mozi": ".chinese .mozi",
    "chinese/yijing": ".chinese .yijing",
    "chinese/lunyu": ".chinese .lunyu",
    "chinese/daodejing": ".chinese .daodejing",
    "oral/ifa": ".oral .ifa",
    "greek/elements": ".greek .elements",
    "mesopotamian/hammurabi": ".mesopotamian .hammurabi",
    "avestan/yasna": ".avestan .yasna",
}


class IngestError(ValueError):
    """Raised when a snapshot violates the corpus contract."""


@dataclass(frozen=True)
class Record:
    """One normalized corpus unit."""

    tradition: str
    path: tuple[int, ...]
    ref: str
    text: str
    digest: str
    uid: int

    @property
    def payload(self) -> bytes:
        return self.text.encode("utf-8")


def normalize(text: str) -> str:
    """Unicode NFC normalization (the canonical form hashed and stored)."""
    return unicodedata.normalize("NFC", text)


def digest(text: str) -> str:
    """Hex SHA-256 of the NFC-normalized UTF-8 text."""
    return hashlib.sha256(normalize(text).encode("utf-8")).hexdigest()


def uid64(text: str) -> int:
    """First eight digest bytes as a big-endian unsigned integer."""
    return int(digest(text)[:16], 16)


def load_snapshot(path: Path) -> dict:
    """Load and minimally validate a snapshot file."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if "snapshot" not in data or "units" not in data:
        raise IngestError("snapshot must contain 'snapshot' and 'units'")
    return data


def build_records(snapshot: dict) -> list[Record]:
    """Normalize, hash and sort units by uid; reject unknown traditions,
    empty texts, malformed paths and uid collisions."""
    records: list[Record] = []
    loci = set()
    for unit in snapshot["units"]:
        tradition = unit["tradition"]
        if tradition not in TRADITIONS:
            raise IngestError(f"unknown tradition {tradition!r}")
        path = unit.get("path")
        if not isinstance(path, list) or not path or any(type(x) is not int or x <= 0 for x in path):
            raise IngestError(f"malformed unit path {path!r} for {unit.get('ref')!r}")
        path = tuple(path)
        if (tradition, path) in loci:
            raise IngestError(f"duplicate locus {tradition} {path!r}")
        loci.add((tradition, path))
        text = normalize(unit["text"])
        if not text:
            raise IngestError(f"empty text for {unit.get('ref')!r}")
        records.append(Record(tradition, path, unit.get("ref", ""), text, digest(text), uid64(text)))
    records.sort(key=lambda r: r.uid)
    for a, b in zip(records, records[1:]):
        if a.uid == b.uid:
            raise IngestError(f"uid collision between {a.ref!r} and {b.ref!r}")
    return records


def pack_blob(records: list[Record]) -> bytes:
    """Serialize records into the ``SCRB`` format (index sorted by uid)."""
    header = HEADER.pack(MAGIC, VERSION, len(records))
    offset = HEADER.size + INDEX_ROW.size * len(records)
    index = bytearray()
    payload = bytearray()
    for r in records:
        data = r.payload
        index += INDEX_ROW.pack(r.uid, offset + len(payload), len(data))
        payload += data
    return header + bytes(index) + bytes(payload)


def unpack_blob(blob: bytes) -> list[tuple[int, str]]:
    """Inverse of :func:`pack_blob`; check extents, order and exact stored bytes, including non-NFC texts."""
    if len(blob) < HEADER.size:
        raise IngestError("blob too short")
    magic, version, count = HEADER.unpack_from(blob, 0)
    if magic != MAGIC or version != VERSION:
        raise IngestError("bad blob header")
    cursor = HEADER.size + count * INDEX_ROW.size
    if cursor > len(blob):
        raise IngestError("truncated blob index")
    out: list[tuple[int, str]] = []
    for i in range(count):
        uid, off, length = INDEX_ROW.unpack_from(blob, HEADER.size + INDEX_ROW.size * i)
        if off != cursor or length == 0 or length > len(blob) - off:
            raise IngestError(f"invalid payload extent at row {i}")
        if out and uid <= out[-1][0]:
            raise IngestError(f"unordered or duplicate address at row {i}")
        payload = blob[off : off + length]
        if int.from_bytes(hashlib.sha256(payload).digest()[:8], "big") != uid:
            raise IngestError(f"payload address mismatch at row {i}")
        try:
            out.append((uid, payload.decode("utf-8")))
        except UnicodeDecodeError as exc:
            raise IngestError(f"invalid UTF-8 at row {i}") from exc
        cursor += length
    if cursor != len(blob):
        raise IngestError("trailing blob data")
    return out


def render_manifest(snapshot_id: str, records: list[Record], blob: bytes) -> str:
    """``MANIFEST.sha256``: blob digest then ``digest uid tradition path ref``."""
    lines = [
        f"# snapshot {snapshot_id}",
        f"{hashlib.sha256(blob).hexdigest()}  sample.bin",
    ]
    for r in records:
        path = ".".join(str(x) for x in r.path)
        lines.append(f"{r.digest}  {r.uid:016x}  {r.tradition}  {path}  {r.ref}")
    return "\n".join(lines) + "\n"


def _lean_str(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


def render_lean_stub(snapshot_id: str, records: list[Record], blob: bytes) -> str:
    """Generated metadata module with kernel-checked invariants."""
    rows = []
    for r in records:
        path = ", ".join(str(x) for x in r.path)
        rows.append(
            f"  {{ tradition := {TRADITIONS[r.tradition]}, path := [{path}], "
            f"uid := 0x{r.uid:016x}, digest := {_lean_str(r.digest)}, bytes := {len(r.payload)} }}"
        )
    body = ",\n".join(rows)
    n = len(records)
    return f"""import Scripture.Core.Corpus.Blob

/-!
# Generated corpus metadata — `{snapshot_id}`

AUTO-GENERATED by `scripts/ingest.py` from `data/upstream/sample_corpus.json`.
Do not edit by hand: CI Gate 1 regenerates this file and fails on any diff.
Unit texts live in `data/corpus/sample.bin`; only metadata is elaborated here.

Layer: **L0**.
-/

namespace Scripture.Core.Corpus.Generated.Sample

open Scripture.Core.Corpus Scripture.Core.Corpus.Blob

/-- Snapshot identifier. -/
def snapshot : String := {_lean_str(snapshot_id)}

/-- SHA-256 of `data/corpus/sample.bin`. -/
def blobSha256 : String := {_lean_str(hashlib.sha256(blob).hexdigest())}

/-- Metadata rows, sorted by uid. -/
def entries : List Entry := [
{body}]

/-- Cardinality is fixed by the kernel. -/
theorem entries_length : entries.length = {n} := by rfl

/-- Content ids are strictly increasing… -/
theorem uids_strictly_sorted : strictlySorted (entries.map (·.uid)) = true := by rfl

/-- …hence pairwise distinct: no two units share a content address. -/
theorem uids_nodup : (entries.map (·.uid)).Nodup :=
  strictlySorted_nodup uids_strictly_sorted

/-- Every row denotes a well-formed locus of its own tradition. -/
theorem all_wellFormed : entries.all (fun e => decide e.locus.WellFormed) = true := by decide

end Scripture.Core.Corpus.Generated.Sample
"""


@dataclass(frozen=True)
class IngestResult:
    blob_path: Path
    manifest_path: Path
    stub_path: Path
    count: int
    blob_sha256: str


def ingest(snapshot_path: Path, out_dir: Path, stub_path: Path) -> IngestResult:
    """Run the full Layer-0 ingestion and write all three outputs."""
    snapshot = load_snapshot(snapshot_path)
    records = build_records(snapshot)
    blob = pack_blob(records)
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    blob_path = out_dir / "sample.bin"
    manifest_path = out_dir / "MANIFEST.sha256"
    blob_path.write_bytes(blob)
    manifest_path.write_text(render_manifest(snapshot["snapshot"], records, blob), encoding="utf-8")
    stub_path = Path(stub_path)
    stub_path.parent.mkdir(parents=True, exist_ok=True)
    stub_path.write_text(render_lean_stub(snapshot["snapshot"], records, blob), encoding="utf-8")
    return IngestResult(
        blob_path, manifest_path, stub_path, len(records), hashlib.sha256(blob).hexdigest()
    )
