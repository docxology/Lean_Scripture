"""Sharded Layer-0 corpora built from pinned upstream snapshots.

Each shard is one upstream text tradition, parsed from files fetched at a pinned
commit (or, for object storage, pinned by SHA-256), normalized exactly as the
sample corpus is, and packed into its own ``SCRB`` blob:

| shard | upstream | license |
|---|---|---|
| ``oshb`` | openscriptures/morphhb (WLC + OSHB morphology) | WLC public domain; OSHB CC BY 4.0 |
| ``sblgnt`` | LogosBible/SBLGNT (text) | CC BY 4.0 |
| ``nidana`` | suttacentral/bilara-data (SN 12 selection) | public-domain dedication (SuttaCentral) |
| ``dhp`` | suttacentral/bilara-data (Mahāsaṅgīti root, Dhammapada) | public-domain dedication (SuttaCentral) |
| ``mishnah_berakhot`` | Sefaria export bucket (Torat Emet 357) | as published by Sefaria |
| ``quran`` | risan/quran-json mirror of Tanzil *simple* | CC BY 3.0, verbatim only |
| ``rigveda`` | sanskrit-texts/gretil-corpus (GRETIL TEI, Aufrecht / van Nooten–Holland) | CC BY-NC-SA 4.0 |
| ``mishnah_kiddushin`` | Sefaria export bucket (Torat Emet 357) | as published by Sefaria |
| ``lunyu`` | chinese-poetry/chinese-poetry (论语) | MIT |

The Tanzil license forbids changing the text, so the Qur'an shard is stored
verbatim; ``build_shard`` records whether NFC normalization would have altered
any verse (it reports the count, and for verbatim shards never applies it).

Big shards are not elaborated into Lean.  Their invariants — strict uid order
(hence no collisions) and SHA-256 agreement of every payload with its index —
are checked by ``Scripture.Core.Corpus.Blob.verify``, whose soundness
(``verify_sound``) is a kernel theorem, executed by ``scripture-lookup verify``.
"""

from __future__ import annotations

import hashlib
import json
import re
import unicodedata
from dataclasses import dataclass, field
from pathlib import Path

from corpus_ingest import Record, digest, pack_blob, unpack_blob

OSIS_OT = ["Gen", "Exod", "Lev", "Num", "Deut", "Josh", "Judg", "Ruth", "1Sam", "2Sam", "1Kgs", "2Kgs",
           "1Chr", "2Chr", "Ezra", "Neh", "Esth", "Job", "Ps", "Prov", "Eccl", "Song", "Isa", "Jer", "Lam",
           "Ezek", "Dan", "Hos", "Joel", "Amos", "Obad", "Jonah", "Mic", "Nah", "Hab", "Zeph", "Hag", "Zech",
           "Mal"]
NT = ["Matt", "Mark", "Luke", "John", "Acts", "Rom", "1Cor", "2Cor", "Gal", "Eph", "Phil", "Col", "1Thess",
      "2Thess", "1Tim", "2Tim", "Titus", "Phlm", "Heb", "Jas", "1Pet", "2Pet", "1John", "2John", "3John",
      "Jude", "Rev"]

W_RE = re.compile(r'<w [^>]*?morph="([^"]+)"[^>]*>([^<]*)</w>|<seg type="([^"]+)">([^<]*)</seg>')
VERSE_RE = re.compile(r'<verse osisID="([^"]+)">(.*?)</verse>', re.S)


@dataclass
class Unit:
    path: tuple[int, ...]
    ref: str
    text: str


@dataclass
class ShardResult:
    name: str
    tradition: str
    units: int
    blob_sha256: str
    nfc_changes: int
    extra: dict = field(default_factory=dict)


def file_sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# ------------------------------------------------------------------ parsers

def parse_oshb(wlc: Path) -> tuple[list[Unit], dict[str, int]]:
    """WLC verses (words joined by spaces, morpheme slashes removed) and the
    morphology-code inventory with token counts."""
    units, codes = [], {}
    for b, book in enumerate(OSIS_OT, start=1):
        text = (wlc / f"{book}.xml").read_text(encoding="utf-8")
        for osis, body in VERSE_RE.findall(text):
            _, ch, vs = osis.split(".")
            parts: list[str] = []
            for morph, word, seg_type, seg in W_RE.findall(body):
                if morph:
                    codes[morph] = codes.get(morph, 0) + 1
                    parts.append(word.replace("/", ""))
                elif seg_type == "x-maqqef" and parts:
                    parts[-1] += seg
                elif seg_type == "x-sof-pasuq" and parts:
                    parts[-1] += seg
            units.append(Unit((b, int(ch), int(vs)), osis, " ".join(parts)))
    return units, dict(sorted(codes.items()))


def parse_sblgnt(text_dir: Path) -> list[Unit]:
    units = []
    line_re = re.compile(r"^(\S+(?: \S+)?) (\d+):(\d+)\t(.*)$")
    for b, book in enumerate(NT, start=40):
        for line in (text_dir / f"{book}.txt").read_text(encoding="utf-8").splitlines():
            m = line_re.match(line)
            if m:
                units.append(Unit((b, int(m.group(2)), int(m.group(3))), f"{book} {m.group(2)}:{m.group(3)}",
                                  m.group(4).strip()))
    return units


EDITIONS = ["WH", "Treg", "NIV", "NA28", "RP"]
# Other sigla printed in the SBLGNT apparatus: NA27 (cited only where it departs
# from NA28, i.e. the ECM changes in the Catholic Letters), the editor's own
# reading (Holmes), marginal/appendix readings, the Textus Receptus, and
# Greeven (cited once, Mark 9:38).
OTHER_SIGLA = ["NA27", "Holmes", "WHmarg", "WHapp", "Tregmarg", "TR", "Greeven"]
WH_BRACKETS = "\u27e6WH\u27e7"  # ⟦WH⟧: WH prints the reading inside double brackets
_VERSE_PREFIX = re.compile(r"^\s*((?:\d+:)?\d+(?:\u2013\d+)?)\s+")


def _siglum(tok: str) -> str | None:
    bare = tok.rstrip(".;:")
    if bare == WH_BRACKETS:
        return "WH"
    return bare if bare in EDITIONS or bare in OTHER_SIGLA else None


def _reading(tokens: list[str]) -> dict:
    """One reading: text, comparison editions, other sigla, and flags
    (``wh_double_brackets`` for ⟦WH⟧, ``conjecture`` for an ``em`` mark)."""
    words: list[str] = []
    eds: list[str] = []
    wits: list[str] = []
    flags: list[str] = []
    for t in tokens:
        s = _siglum(t)
        if s is None:
            if t == "em":
                flags.append("conjecture")
            else:
                words.append(t)
            continue
        (eds if s in EDITIONS else wits).append(s)
        if t.startswith("\u27e6"):
            flags.append("wh_double_brackets")
        if t.endswith(":") and words:  # "RP: <text>" introduces that edition's text
            words[-1] += ":"
    return {"reading": " ".join(words), "editions": eds, "witnesses": wits, "flags": flags}


def _variant_groups(tokens: list[str]) -> list[list[str]]:
    """Split the right-hand side at ``;`` that terminates a siglum — never at a
    Greek question mark (U+037E normalizes to ``;``) inside a reading."""
    groups: list[list[str]] = []
    cur: list[str] = []
    for t in tokens:
        cur.append(t)
        if t.endswith(";") and _siglum(t) is not None:
            groups.append(cur)
            cur = []
    if cur:
        groups.append(cur)
    return groups


def parse_sblgnt_apparatus(app_dir: Path) -> list[dict]:
    """Variation units of the SBLGNT apparatus.

    Each unit has its locus, a running ``index`` within the verse, the SBLGNT
    lemma with the editions that agree with it, and the variant readings with
    their editions.  Conventions (checked over the whole apparatus by
    ``tests/test_apparatus_gen.py``): WH, Treg, NA28 and RP are cited in every
    unit; NIV and NA27 are cited only where they depart from NA28."""
    units = []
    head_re = re.compile(r"^(\S+(?: \S+)?) (\d+):(\d+)$")
    for book in NT:
        lines = (app_dir / f"{book}.txt").read_text(encoding="utf-8").splitlines()
        locus = None
        k = 0
        for line in lines:
            m = head_re.match(line.strip())
            if m:
                locus = (book, int(m.group(2)), int(m.group(3)))
                k = 0
                continue
            if not locus or "]" not in line:
                continue
            body = line.strip()
            span = None
            pm = _VERSE_PREFIX.match(body)
            if pm:
                span, body = pm.group(1), body[pm.end():]
            body = body.lstrip("\u2022").strip()
            lemma_part, variants_part = body.split("]", 1)
            lemma = _reading(lemma_part.split())
            variants = [r for r in (_reading(g) for g in _variant_groups(variants_part.split()))
                        if r["reading"] or r["editions"] or r["witnesses"]]
            units.append({"book": book, "chapter": locus[1], "verse": locus[2], "index": k, "span": span,
                          "lemma": lemma["reading"], "lemma_editions": lemma["editions"],
                          "lemma_witnesses": lemma["witnesses"], "lemma_flags": lemma["flags"],
                          "variants": variants})
            k += 1
    return units


def parse_dhp(dhp_dir: Path) -> list[Unit]:
    """Dhammapada verses: segments ``dhpN:k`` with k >= 1 joined (headers ``:0.x`` dropped)."""
    verses: dict[int, list[tuple[int, str]]] = {}
    for f in sorted(dhp_dir.glob("dhp*_root-pli-ms.json")):
        for key, txt in json.loads(f.read_text(encoding="utf-8")).items():
            m = re.match(r"dhp(\d+):(\d+)$", key)
            if m:
                verses.setdefault(int(m.group(1)), []).append((int(m.group(2)), txt.strip()))
    return [Unit((5, 2, n), f"Dhp {n}", " ".join(t for _, t in sorted(segs)))
            for n, segs in sorted(verses.items())]


def parse_mishnah(path: Path, tractate_index: int, title: str) -> list[Unit]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    units = []
    for c, chapter in enumerate(data["text"], start=1):
        for m, txt in enumerate(chapter, start=1):
            if txt.strip():
                units.append(Unit((tractate_index, c, m), f"{title} {c}:{m}", re.sub(r"<[^>]+>", "", txt).strip()))
    return units


TEI = "{http://www.tei-c.org/ns/1.0}"
RV_ID = re.compile(r"RV_(\d+)\.(\d+)\.(\d+)$")


def _plain(elem) -> str:
    """Text of a TEI element without its ``<orig>`` content (GRETIL's plain-text rule)."""
    parts = [elem.text or ""]
    for child in elem:
        if child.tag != TEI + "orig":
            parts.append(_plain(child))
        parts.append(child.tail or "")
    return "".join(parts)


def parse_gretil_rv(path: Path) -> list[Unit]:
    """Ṛgveda from GRETIL TEI: one unit per ṛc (``<lg xml:id="RV_m.sss.rr">``), its
    pādas joined by a space; accent marks, which GRETIL keeps in ``<orig>``, dropped."""
    import xml.etree.ElementTree as ET  # noqa: PLC0415  (stdlib; local to keep import time low)

    root = ET.parse(path).getroot()  # noqa: S314  (pinned, checksum-locked upstream file)
    units = []
    for lg in root.iter(TEI + "lg"):
        m = RV_ID.match(lg.get("{http://www.w3.org/XML/1998/namespace}id") or "")
        if not m:
            continue
        lines = [" ".join(_plain(l).split()) for l in lg.iter(TEI + "l")]
        md, su, rc = (int(g) for g in m.groups())
        units.append(Unit((md, su, rc), f"RV {md}.{su}.{rc}", " ".join(x for x in lines if x)))
    return units


def parse_chinese_poetry(path: Path, title: str) -> list[Unit]:
    """A ``chinese-poetry`` classic: a list of chapters with ``paragraphs`` (or a single
    such chapter object); one unit per paragraph, addressed (chapter, paragraph)."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if isinstance(data, dict):
        data = [data]
    return [Unit((c, k), f"{title} {c}.{k}", para.strip())
            for c, chapter in enumerate(data, start=1)
            for k, para in enumerate(chapter["paragraphs"], start=1) if para.strip()]


def parse_shijing(path: Path) -> list[Unit]:
    """The Shijing (``chinese-poetry``): 305 poems, one unit per stanza, addressed
    (poem, stanza) in the file's canonical order."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    return [Unit((i, k), f"Shijing {i}.{k}", stanza.strip())
            for i, poem in enumerate(data, start=1)
            for k, stanza in enumerate(poem["content"], start=1) if stanza.strip()]


def _num_key(num: str) -> tuple[int, ...]:
    return tuple(int(x) for x in num.split("."))


def parse_pali_book(book_dir: Path, prefix: str, label: str, code: int) -> list[Unit]:
    """A book or selection from bilara-data (Mahāsaṅgīti root): segments
    ``<prefix><sutta>:<section>.<line>``; one unit per (sutta, section >= 1), its lines
    joined; the ``:0.x`` headers are dropped.  Path: (book code, sutta ordinal, section)."""
    return parse_pali_files(sorted(Path(book_dir).rglob(f"{prefix}*_root-pli-ms.json")), prefix, label, code)


def parse_pali_files(files: list[Path], prefix: str, label: str, code: int) -> list[Unit]:
    """Parse a specified set of Bilara roots using the shared section convention."""
    seg_re = re.compile(rf"^{re.escape(prefix)}([\d.]+):(\d+)\.(\d+)$")
    sections: dict[tuple[str, int], list[tuple[int, str]]] = {}
    for f in files:
        for key, txt in json.loads(f.read_text(encoding="utf-8")).items():
            m = seg_re.match(key)
            if m and int(m.group(2)) >= 1 and txt.strip():
                sections.setdefault((m.group(1), int(m.group(2))), []).append((int(m.group(3)), txt.strip()))
    suttas = sorted({num for num, _ in sections}, key=_num_key)
    ordinal = {num: i for i, num in enumerate(suttas, start=1)}
    return [Unit((code, ordinal[num], sec), f"{label} {num}:{sec}", " ".join(t for _, t in sorted(lines)))
            for (num, sec), lines in sorted(sections.items(), key=lambda kv: (_num_key(kv[0][0]), kv[0][1]))]


DANDA_TAIL = re.compile(r"[\s/|]+$")


def parse_gretil_marked(path: Path, siglum: str, label: str) -> list[Unit]:
    """A GRETIL TEI text whose verses (or sūtras) close with an inline marker such as
    ``// MMK_1.1 //`` or ``|| YS_1.1 ||``: the ``<l>`` lines since the previous marker form
    one unit, addressed by the marker's numbers; ``<orig>`` content is dropped, as in
    GRETIL's plain text, and trailing daṇḍas are removed from each line."""
    import xml.etree.ElementTree as ET  # noqa: PLC0415  (stdlib; local to keep import time low)

    marker = re.compile(rf"(?:/{{1,2}}|\|{{1,2}})\s*{re.escape(siglum)}_([\d.,]+)\s*(?:/{{1,2}}|\|{{1,2}})?\s*$")
    root = ET.parse(path).getroot()  # noqa: S314  (pinned, checksum-locked upstream file)
    units, pending = [], []
    for line in root.iter(TEI + "l"):
        text = " ".join(_plain(line).split())
        m = marker.search(text)
        body = DANDA_TAIL.sub("", text[: m.start()] if m else text)
        if body:
            pending.append(body)
        if m:
            num = m.group(1).replace(",", ".")
            units.append(Unit(_num_key(num), f"{label} {num}", " ".join(pending)))
            pending = []
    return units


def parse_lds(path: Path) -> list[Unit]:
    """A ``bcbooks/scriptures-json`` volume (books → chapters → verses carrying their own
    reference): one unit per verse, addressed (book, chapter, verse)."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    return [Unit((b, ch["chapter"], v["verse"]), v["reference"], v["text"].strip())
            for b, book in enumerate(data["books"], start=1)
            for ch in book["chapters"] for v in ch["verses"] if v["text"].strip()]


def parse_scrollmapper(path: Path, label: str) -> list[Unit]:
    """A ``scrollmapper/bible_databases`` JSON translation: one unit per verse, addressed
    (book, chapter, verse); the reference uses the file's (English) book names."""
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    return [Unit((b, ch["chapter"], v["verse"]), f"{label} {book['name']} {ch['chapter']}:{v['verse']}",
                 v["text"].strip())
            for b, book in enumerate(data["books"], start=1)
            for ch in book["chapters"] for v in ch["verses"] if v["text"].strip()]


def _toml(path: Path) -> dict:
    import tomllib  # noqa: PLC0415

    return tomllib.loads(Path(path).read_text(encoding="utf-8"))


def shabados_line_path(line_id: str) -> str:
    """Repository path of a Shabad OS line record (``collections/lines/0/0N/0NVY.toml``)."""
    return f"collections/lines/{line_id[0]}/{line_id[:2]}/{line_id}.toml"


def shabados_bani_lines(bani_toml: Path) -> list[str]:
    """Line ids of a Shabad OS bani, in order."""
    return [line for section in _toml(bani_toml)["sections"] for line in section["lines"]]


def parse_shabados_bani(root: Path, bani: str, label: str) -> list[Unit]:
    """A Shabad OS bani: one unit per database line (a tuk), its first ``primary`` content
    (Gurmukhi, with the database's vishram marks); addressed (ang, printed line, k), where
    k numbers the tuks that share a printed line of the Guru Granth Sahib."""
    units, seen = [], {}
    for line_id in shabados_bani_lines(Path(root) / "collections" / "banis" / f"{bani}.toml"):
        rec = _toml(Path(root) / shabados_line_path(line_id))
        primary = next(c for c in rec["content"] if c.get("type") == "primary")
        page, line = primary["page"], primary["line"]
        k = seen[(page, line)] = seen.get((page, line), 0) + 1
        units.append(Unit((page, line, k), f"{label} {page}:{line}.{k}", primary["data"].strip()))
    return units


def parse_tanzil(path: Path) -> list[Unit]:
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    units = []
    for sura in sorted(data, key=int):
        for v in data[sura]:
            units.append(Unit((int(sura), v["verse"]), f"Q {sura}:{v['verse']}", v["text"]))
    return units


# ------------------------------------------------------------------ shards

def parse_hammurabi(path: Path) -> list[Unit]:
    """Johns (1903). Keep the lacuna between 65 and 100 and the partial section 100."""
    text = path.read_text(encoding="ascii")
    _, start, body = text.partition("\nsection 1. ")
    body, end, _ = body.partition("\n* * * * *\n")
    if not start or not end:
        raise ValueError("missing Hammurabi boundary")
    body = start.lstrip() + body
    parts = re.split(r"^section (\d+)\. +", body, flags=re.M)
    numbers = [int(x) for x in parts[1::2]]
    if parts[0] or numbers != [*range(1, 66), *range(100, 283)]:
        raise ValueError("unexpected Hammurabi numbering")
    units = []
    for number, paragraph in zip(numbers, parts[2::2], strict=True):
        if number == 65:
            paragraph, marker, _ = paragraph.partition("\nNOTE.--Here five columns")
            if not marker:
                raise ValueError("missing notice of erasure")
        line = " ".join(paragraph.split())
        if not line or "NOTE.--" in line:
            raise ValueError("empty or contaminated Hammurabi section")
        units.append(Unit((number,), f"Johns §{number}", line))
    return units


def parse_elements(path: Path) -> list[Unit]:
    """Book I opening, Heiberg order. Preserve editorial brackets across lines."""
    headings = ("## Ὅροι.", "## Αἰτήματα.", "## Κοιναὶ ἔννοιαι.")
    labels = ("Definition", "Postulate", "Common Notion")
    numerals = "α β γ δ ε ϛ ζ η θ ι ια ιβ ιγ ιδ ιε ιϛ ιζ ιη ιθ κ κα κβ κγ".split()
    units, counts = [], []
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        if line.startswith("## "):
            if len(counts) >= len(headings) or line != headings[len(counts)]:
                raise ValueError("unexpected Elements section")
            counts.append(0)
            continue
        tag, _, body = line.partition(". ")
        if (not counts or not body or counts[-1] >= len(numerals)
                or tag.removeprefix("[") != numerals[counts[-1]] + "΄"):
            raise ValueError("unexpected Elements numeral or text")
        counts[-1] += 1
        units.append(Unit((len(counts), counts[-1]),
                          f"Euclid I, {labels[len(counts)-1]} {counts[-1]}",
                          ("[" if tag.startswith("[") else "") + body))
    if counts != [23, 5, 9]:
        raise ValueError("incomplete Elements opening")
    return units


def distinct_addresses(directory: Path, shards: list[ShardResult]) -> int:
    """Count the union. A shared UID must denote byte-identical text."""
    seen = {}
    for shard in shards:
        rows = unpack_blob((directory / f"{shard.name}.bin").read_bytes())
        if len(rows) != shard.units:
            raise ValueError(f"unit count mismatch in {shard.name}")
        for key, text in rows:
            if seen.setdefault(key, text) != text:
                raise ValueError(f"inconsistent cross-shard address {key:016x}")
    return len(seen)


def records(units: list[Unit], tradition: str, verbatim: bool) -> tuple[list[Record], int]:
    """Hash and sort; NFC unless ``verbatim`` (then only count would-be changes)."""
    out, changes, seen = [], 0, {}
    paths, refs = set(), set()
    for u in units:
        if not u.path or u.path in paths or any(type(i) is not int or i < 1 for i in u.path):
            raise ValueError(f"invalid or repeated shard locus {u.path}")
        if not u.ref or u.ref in refs or any(c in u.ref for c in "\r\n\t") or not u.text:
            raise ValueError(f"invalid or repeated reference or empty text at {u.path}")
        paths.add(u.path)
        refs.add(u.ref)
        nfc = unicodedata.normalize("NFC", u.text)
        changes += nfc != u.text
        text = u.text if verbatim else nfc
        d = hashlib.sha256(text.encode("utf-8")).hexdigest() if verbatim else digest(text)
        uid = int(d[:16], 16)
        if uid in seen:  # identical texts (repeated verses) share an address: keep the first
            if seen[uid] != text:
                raise ValueError(f"different payloads for address {uid:016x}")
            continue
        seen[uid] = text
        out.append(Record(tradition, u.path, u.ref, text, d, uid))
    out.sort(key=lambda r: r.uid)
    return out, changes


def build_shard(name: str, tradition: str, units: list[Unit], out_dir: Path, verbatim: bool = False,
                extra: dict | None = None) -> ShardResult:
    recs, changes = records(units, tradition, verbatim)
    blob = pack_blob(recs)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / f"{name}.bin").write_bytes(blob)
    # per-unit digests are recomputed from the blob by `scripture-lookup verify`; the manifest pins the blob
    lines = [f"# shard {name} ({tradition}); {len(recs)} distinct units from {len(units)} source units",
             f"{hashlib.sha256(blob).hexdigest()}  {name}.bin"]
    (out_dir / f"{name}.manifest").write_text("\n".join(lines) + "\n", encoding="utf-8")
    # every source locus, including repeats of an identical text, resolves to a content address
    uid_of = {}
    for u in units:
        t = u.text if verbatim else unicodedata.normalize("NFC", u.text)
        uid_of[u.ref] = (u.path, int((hashlib.sha256(t.encode("utf-8")).hexdigest())[:16], 16))
    (out_dir / f"{name}.loci").write_text(
        "".join(f"{'.'.join(map(str, p))}\t{uid:016x}\t{ref}\n" for ref, (p, uid) in uid_of.items()),
        encoding="utf-8")
    return ShardResult(name, tradition, len(recs), hashlib.sha256(blob).hexdigest(), changes,
                       {"source_units": len(units), "duplicate_texts": len(units) - len(recs), **(extra or {})})
