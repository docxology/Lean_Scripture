"""Per-hadith Menger certificates for the Multi-IsnadSet (MIDS) dataset.

MIDS (Farooqi et al., *Data in Brief* 54:110439, 2024; Mendeley Data
doi:10.17632/gzprcr93zn.2, version 2) documents Sahih Muslim (Book 2) as a graph:
7,748 hadiths, 2,092 narrators and 63,642 transmission edges. The edges sheet has
one row per edge of every sanad (chain), keyed by (BookNo, HadithNo, ChapterNo,
UnitNo, SanadNo); chains are reconstructed by grouping those rows and walking each
group into a simple path (the dataset's own SanadCount and SanadWithNarratorsCount
columns confirm the reconstruction).

This module certifies each hadith that carries at least two sanads: the bundle is
the union of its chains plus a virtual collector fed by every chain's last
narrator. The MIDS graph contains no Prophet node (narrator ids start at 2), so
the bundles are certified between a **virtual origin** — id 1, standing in for the
Prophet as in `menger_certs` — and the virtual collector 0. The max-flow machinery,
the `Cert` structure and the kernel certificate rendering of `src/menger_certs.py`
are reused unchanged; only loading, grouping and the MIDS-specific text differ.

Narrator ids are the dataset's mapped ids. The 1,999 numeric ids keep their value;
the 93 dataset-internal ids (80 `NM_*` and 13 disambiguated `…_1`) are mapped
deterministically to `NONNUM_BASE` + rank in sorted order, above every numeric id.

**Data and license.** The workbook is pinned by SHA-256 in `PIN` and staged under
`.cache/upstream/pinned/`; `scripts/mis_certs.py fetch` verifies the zip and
extracts the three workbooks into `.cache/upstream/pinned/mis_gzprcr93zn/`. The
dataset is CC BY 4.0 (see `data/stats/NOTICE.md`); the repository commits only the
derived structure — narrator ids, hadith references and certificates — not the
Arabic texts or narrator names.
"""

from __future__ import annotations

import json
import re
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from collections import Counter, defaultdict
from dataclasses import dataclass
from pathlib import Path

import menger_certs as mc

ROOT = mc.ROOT
PIN = {
    "dataset": "Multi-IsnadSet (MIDS) for Sahih Muslim Hadith with chain of Narrators",
    "citation": "Farooqi et al., Data in Brief 54:110439 (2024)",
    "doi": "10.17632/gzprcr93zn.2",
    "url": "https://data.mendeley.com/datasets/gzprcr93zn/2",
    "version": "2",
    "file": "mis_gzprcr93zn_v2.zip",
    "sha256": "36ad27ddf55e835a510014011c5cccd1a98496ccfae6a5ded1c9e55de3e6b9d3",
    "license": "CC BY 4.0",
}
ZIP_STAGED = ROOT / ".cache" / "upstream" / "pinned" / PIN["file"]
PINNED = ROOT / ".cache" / "upstream" / "pinned" / "mis_gzprcr93zn"
SHEETS = {
    "content": "1_Hadith_SahihMuslim_HadithContent.xlsx",
    "narrators": "2_Hadith_SahihMuslim_Narrators=Nodes for Graph.xlsx",
    "edges": "3_Hadith_SahihMuslim_Isnad=Edges for Graph.xlsx",
}
FILE_SHA256 = {
    "1_Hadith_SahihMuslim_HadithContent.xlsx":
        "7bc22f27ec9230544e083f3dae1f2e3db2d75994e5bcdc52c952e51822923334",
    "2_Hadith_SahihMuslim_Narrators=Nodes for Graph.xlsx":
        "301c336b3581954b9e5509b6ee9c5721386787ec12c2d510cd909c2f5330561b",
    "3_Hadith_SahihMuslim_Isnad=Edges for Graph.xlsx":
        "e98e7de910b4ce8ac106536a752a23f07c2c3e04c28c298ea1f9938102556820",
}
# Mendeley's public API resolves each pinned file id to a signed download URL.
FILE_API = {
    "1_Hadith_SahihMuslim_HadithContent.xlsx":
        "https://data.mendeley.com/public-api/datasets/gzprcr93zn/files/"
        "4a4650f1-b6d5-4cbd-892a-cc469bdea323/file_downloaded",
    "2_Hadith_SahihMuslim_Narrators=Nodes for Graph.xlsx":
        "https://data.mendeley.com/public-api/datasets/gzprcr93zn/files/"
        "8408bd32-e725-44fd-b427-c2cd6ef03ac9/file_downloaded",
    "3_Hadith_SahihMuslim_Isnad=Edges for Graph.xlsx":
        "https://data.mendeley.com/public-api/datasets/gzprcr93zn/files/"
        "fed5b7e8-760c-49a2-9cb4-81e8c8079521/file_downloaded",
}
LEAN_OUT = ROOT / "lean" / "Scripture" / "Islamic" / "Generated" / "IsnadMIS.lean"
STATS_OUT = ROOT / "data" / "stats" / "mis.json"

ORIGIN = mc.PROPHET     # id 1: virtual origin standing in for the Prophet (MIDS has no Prophet node)
COLLECTOR = mc.COLLECTOR  # id 0: virtual collector fed by each chain's last narrator
MAX_LEAN_VERTICES = mc.MAX_LEAN_VERTICES
NONNUM_BASE = 100_000    # every numeric narrator id is below this (the dataset's max is 38,834)
LEAN_SUBSET: int | None = 400  # kernel-check at most this many bundles (None = all).
# Budget: ~0.05 s per certificate, and the one-line summary theorem hits Lean's default
# maxRecDepth beyond roughly 450 entries (measured on v4.35.0; 400 elaborates clean in
# ~34 s, 500 fails). The full table of 3,586 values stays in data/stats/mis.json.


class MisError(ValueError):
    """Raised for malformed MIDS workbooks or chains that are not simple paths."""


def fetch_workbooks(pinned: Path = PINNED) -> int:
    """Download the pinned workbooks via Mendeley's public API and verify each SHA-256."""
    pinned.mkdir(parents=True, exist_ok=True)
    for name in SHEETS.values():
        target = pinned / name
        if target.exists() and mc.file_sha256(target) == FILE_SHA256[name]:
            continue
        try:
            req = urllib.request.Request(FILE_API[name], headers={"User-Agent": "lean-scripture/1.0"})
            with urllib.request.urlopen(req, timeout=120) as resp:
                meta = json.loads(resp.read().decode("utf-8"))
            with urllib.request.urlopen(meta["url"], timeout=120) as resp:
                target.write_bytes(resp.read())
        except Exception as exc:  # network/API failure: report, do not leave partial data
            print(f"could not download {name}: {exc}")
            return 1
        sha = mc.file_sha256(target)
        if sha != FILE_SHA256[name]:
            print(f"pin mismatch: downloaded {name} has sha256 {sha}")
            return 1
    print(f"fetched {len(SHEETS)} workbooks into {pinned} (per-file sha256 verified)")
    return 0


# ------------------------------------------------------------------ xlsx reading (stdlib only)

_SS = "{http://schemas.openxmlformats.org/spreadsheetml/2006/main}"
_REL = "{http://schemas.openxmlformats.org/package/2006/relationships}"


def _shared_strings(zf: zipfile.ZipFile) -> list[str]:
    try:
        root = ET.fromstring(zf.read("xl/sharedStrings.xml"))
    except KeyError:
        return []
    return ["".join(t.text or "" for t in si.iter(f"{_SS}t")) for si in root.findall(f"{_SS}si")]


def _first_sheet(zf: zipfile.ZipFile) -> str:
    """Zip path of the workbook's first worksheet (via workbook.xml and its rels)."""
    wb = ET.fromstring(zf.read("xl/workbook.xml"))
    rels = ET.fromstring(zf.read("xl/_rels/workbook.xml.rels"))
    targets = {r.get("Id"): r.get("Target") for r in rels.iter(f"{_REL}Relationship")}
    for sheet in wb.iter(f"{_SS}sheet"):
        rid = sheet.get("{http://schemas.openxmlformats.org/officeDocument/2006/relationships}id")
        target = targets.get(rid, "worksheets/sheet1.xml")
        return target if target.startswith("xl/") else "xl/" + target.lstrip("/")
    return "xl/worksheets/sheet1.xml"


def xlsx_rows(path: Path) -> list[dict[str, str]]:
    """Rows of a workbook's first worksheet, each keyed by column letter (A, B, …)."""
    with zipfile.ZipFile(path) as zf:
        shared = _shared_strings(zf)
        root = ET.fromstring(zf.read(_first_sheet(zf)))
    rows: list[dict[str, str]] = []
    for row in root.iter(f"{_SS}row"):
        cells: dict[str, str] = {}
        for c in row.iter(f"{_SS}c"):
            col = re.match(r"[A-Z]+", c.get("r", "")).group(0)
            kind = c.get("t")
            value = c.find(f"{_SS}v")
            if kind == "s":
                cells[col] = shared[int(value.text)]
            elif kind == "inlineStr":
                inline = c.find(f"{_SS}is")
                cells[col] = "".join(t.text or "" for t in inline.iter(f"{_SS}t")) if inline is not None else ""
            else:
                cells[col] = value.text if value is not None else ""
        rows.append(cells)
    return rows


def _columns(rows: list[dict[str, str]], needed: tuple[str, ...]) -> dict[str, str]:
    """Map the needed column names to their letters, from the header row."""
    header = rows[0] if rows else {}
    cols = {v: k for k, v in header.items()}
    missing = [name for name in needed if name not in cols]
    if missing:
        raise MisError(f"worksheet is missing columns: {', '.join(missing)}")
    return {name: cols[name] for name in needed}


# ------------------------------------------------------------------ loading

def narrator_map(ids: set[str]) -> dict[str, int]:
    """Dataset narrator ids to ints: numeric ids keep their value, the rest get
    `NONNUM_BASE` + rank in sorted order (deterministic, collision-free)."""
    mapping = {i: int(i) for i in sorted(ids) if i.isdigit()}
    for rank, i in enumerate(sorted(ids - mapping.keys())):
        mapping[i] = NONNUM_BASE + rank
    return mapping


@dataclass(frozen=True)
class MisData:
    chains: list[mc.Chain]   # one chain per (hadith, sanad), from the earliest narrator down
    hadiths: int
    narrators: int
    edges: int


def load(pinned: Path = PINNED) -> MisData:
    """Reconstruct every sanad chain from the MIDS workbooks, verifying the invariants."""
    sheets = {key: pinned / name for key, name in SHEETS.items()}
    missing = [str(p) for p in sheets.values() if not p.exists()]
    if missing:
        raise MisError(f"missing {missing[0]}: run scripts/mis_certs.py fetch")

    content = xlsx_rows(sheets["content"])
    narrators = xlsx_rows(sheets["narrators"])
    edge_rows = xlsx_rows(sheets["edges"])
    ccol = _columns(content, ("BookNo", "HadithNo", "ChapterNo", "UnitNo",
                              "SanadCount", "SanadWithNarratorsCount"))
    ncol = _columns(narrators, ("NarratorID_Mapped",))
    ecol = _columns(edge_rows, ("BookNo", "HadithNo", "ChapterNo", "UnitNo", "SanadNo",
                                "sourceNarratorID", "targetNarratorID"))

    narrator_ids = {r[ncol["NarratorID_Mapped"]].strip() for r in narrators[1:]}
    id_map = narrator_map(narrator_ids)

    groups: dict[tuple[str, str, str, str, str], list[tuple[str, str]]] = defaultdict(list)
    for r in edge_rows[1:]:
        src = r[ecol["sourceNarratorID"]].strip()
        tgt = r[ecol["targetNarratorID"]].strip()
        if src not in id_map or tgt not in id_map:
            raise MisError(f"edge references an unknown narrator: {src} -> {tgt}")
        key = (r[ecol["BookNo"]], r[ecol["HadithNo"]], r[ecol["ChapterNo"]],
               r[ecol["UnitNo"]], r[ecol["SanadNo"]])
        groups[key].append((src, tgt))

    chains: list[mc.Chain] = []
    for key in sorted(groups):
        book, hadith, chapter, unit, sanad = key
        edges = groups[key]
        # every group must be a simple path: one source, one sink, degrees at most 1
        nxt = dict(edges)
        indeg, outdeg = Counter(t for _, t in edges), Counter(s for s, _ in edges)
        sources = [s for s in outdeg if indeg[s] == 0]
        sinks = [t for t in indeg if outdeg[t] == 0]
        if len(sources) != 1 or len(sinks) != 1 or max(list(indeg.values()) + list(outdeg.values())) > 1:
            raise MisError(f"chain {key} is not a simple path: {edges}")
        path = [sources[0]]
        while path[-1] in nxt:
            path.append(nxt[path[-1]])
        if len(path) - 1 != len(edges) or len(set(path)) != len(path):
            raise MisError(f"chain {key} does not walk to a simple path: {edges}")
        ref = f"muslim:{book}:{hadith}"
        chains.append(mc.Chain(f"{book}:{hadith}:{chapter}:{unit}:{sanad}", ref,
                               tuple(id_map[v] for v in path)))

    # cross-check against the hadith content sheet
    chain_by_row = {c.row: c for c in chains}
    by_hadith: dict[tuple[str, str, str, str], list[str]] = defaultdict(list)
    for c in chains:
        book, hadith, chapter, unit, _ = c.row.split(":")
        by_hadith[(book, hadith, chapter, unit)].append(c.row)
    hadith_keys = {(r[ccol["BookNo"]], r[ccol["HadithNo"]], r[ccol["ChapterNo"]],
                    r[ccol["UnitNo"]]) for r in content[1:]}
    if hadith_keys != set(by_hadith):
        raise MisError("the content sheet and the edge sheet disagree on the hadith set")
    for r in content[1:]:
        key = (r[ccol["BookNo"]], r[ccol["HadithNo"]], r[ccol["ChapterNo"]], r[ccol["UnitNo"]])
        rows = by_hadith[key]
        if int(r[ccol["SanadCount"]]) != len(rows):
            raise MisError(f"SanadCount disagrees with the edge sheet for {key}")
        declared = {p.split("=")[0]: int(p.split("=")[1])
                    for p in r[ccol["SanadWithNarratorsCount"]].split(",") if "=" in p}
        for row in rows:
            chain = chain_by_row[row]
            if declared.get(row.split(":")[-1]) != len(chain.narrators):
                raise MisError(f"SanadWithNarratorsCount disagrees for chain {row}")

    return MisData(chains, len(content) - 1, len(narrators) - 1, len(edge_rows) - 1)


# ------------------------------------------------------------------ certificates

def hadith_bundles(chains: list[mc.Chain]) -> list[mc.Cert]:
    """One Menger certificate per hadith with at least two sanads, in reference order."""
    groups: dict[str, list[tuple[int, ...]]] = defaultdict(list)
    for c in chains:
        groups[c.ref].append(c.narrators)
    certs = []
    for ref in sorted(groups):
        sanads = sorted(groups[ref])
        if len(sanads) < 2:
            continue
        bundled = [(ORIGIN, *s, COLLECTOR) for s in sanads]
        certs.append(mc.certify("hadith_" + re.sub(r"\W", "_", ref), "hadith", ref,
                                bundled, COLLECTOR))
    return certs


def select_shown(certs: list[mc.Cert], subset: int | None = LEAN_SUBSET
                 ) -> tuple[list[mc.Cert], list[mc.Cert]]:
    """Split into kernel-checked bundles (within the vertex cap and, if set, the
    first `subset` in reference order) and the rest, which stats records only."""
    shown, held = [], []
    for c in certs:
        if len(c.vertices) > MAX_LEAN_VERTICES:
            held.append(c)
        elif subset is not None and len(shown) >= subset:
            held.append(c)
        else:
            shown.append(c)
    return shown, held


# ------------------------------------------------------------------ rendering

def _lean_list(xs) -> str:
    return "[" + ", ".join(map(str, xs)) + "]"


def lean_cert(c: mc.Cert) -> str:
    idx = {v: i for i, v in enumerate(c.vertices)}
    n = len(c.vertices)
    edges = ", ".join(f"({a}, {b})" for a, b in sorted((idx[a], idx[b]) for a, b in c.edges))
    fam = ", ".join(_lean_list(idx[v] for v in p) for p in c.paths)
    return f'''/-- Bundle of the report {c.label} (Sahih Muslim, MIDS), with virtual origin {ORIGIN}
and virtual collector {COLLECTOR}: {c.chains} sanads, {n} vertices, {len(c.edges)} edges.
Corroboration is exactly **{c.k}** ({mc.grade(c.k)}); the cut is
{_lean_list(c.cut)} in dataset ids. `{c.name}_ids` maps vertex indices back to ids. -/
def {c.name}_ids : List Nat := {_lean_list(c.vertices)}

def {c.name}_E : List (Nat × Nat) := [{edges}]

def {c.name} : ExactCert {n} {c.name}_E 0 {n - 1} where
  family := [{fam}]
  cut := {_lean_list(idx[v] for v in c.cut)}
  sizes := rfl
  valid := by decide
  disjoint := by decide
  bounded := by decide
  checked := by decide
'''


def lean_module(data: MisData, certs: list[mc.Cert], shown: list[mc.Cert], held: list[mc.Cert],
                subset: int | None = LEAN_SUBSET) -> str:
    over_cap = [c for c in held if len(c.vertices) > MAX_LEAN_VERTICES]
    over_bound = [c for c in held if c.name not in {o.name for o in over_cap}]
    body = "\n".join(lean_cert(c) for c in shown)
    names = ", ".join(f"{c.name}.family.length" for c in shown)
    ks = ", ".join(str(c.k) for c in shown)
    top = max(shown, key=lambda c: (len(c.vertices), c.name))
    bound_line = (f"the first {subset} of them in reference order" if subset is not None
                  else "all of them")
    budget_clause = ("; the bound keeps `decide` and the summary theorem inside Lean's "
                     "default recursion and time budget" if subset is not None else "")
    held_lines = []
    if over_cap:
        held_lines.append(f"* not certified here: {len(over_cap)} bundles exceed the kernel budget "
                          f"of {MAX_LEAN_VERTICES} vertices; their values are computed in Python "
                          "only (`data/stats/mis.json`).")
    if over_bound:
        held_lines.append(f"* not certified here: {len(over_bound)} further bundles lie beyond the "
                          f"kernel-checked subset ({bound_line}); their values are computed in "
                          "Python only (`data/stats/mis.json`).")
    held_block = ("\n" + "\n".join(held_lines)) if held_lines else ""
    return f'''import Scripture.Core.Provenance.Menger

/-!
# Layer 2 — Exact corroboration certificates for Sahih Muslim hadith bundles (generated)

Generated by `scripts/mis_certs.py` from the Multi-IsnadSet (MIDS) dataset for Sahih
Muslim ({PIN["citation"]}; Mendeley Data {PIN["doi"]}, version {PIN["version"]},
SHA-256 `{PIN["sha256"][:16]}…`, license {PIN["license"]} — attribution in
`data/stats/NOTICE.md`). Do not edit by hand. Only derived structure (narrator ids,
hadith references, certificates) is reproduced; the dataset's texts and names are not.

The dataset documents {data.hadiths:,} hadiths (Book 2), {data.narrators:,} narrators and
{data.edges:,} transmission edges forming {len(data.chains):,} sanad chains. Edges point
teacher → student, from the earliest narrator of each chain (mostly a Companion) toward
the compiler's circle. The graph has no Prophet node, so every bundle is certified between a
**virtual origin** (id {ORIGIN}, standing in for the Prophet) fed by each chain's
first narrator and a **virtual collector** (id {COLLECTOR}) fed by each chain's last
narrator. Each certificate is an `ExactCert`: a family of internally disjoint chains
and a cut of the same size, checked by `decide`, so `ExactCert.maximal` makes the
corroboration number exact.

* {len(certs):,} of the hadiths carry at least two sanads and are certifiable;
  the rest have a single chain.
* {len(shown)} bundles are kernel-checked here ({bound_line}, at most
  {MAX_LEAN_VERTICES} vertices each){budget_clause}.{held_block}

Narrator ids are the dataset's mapped ids; ids of {NONNUM_BASE} and above denote the
dataset's internal narrators without a numeric mapping (`NM_*` and disambiguated
duplicates), mapped deterministically in sorted order.

Layer: **L2**.
-/

namespace Scripture.Islamic.Generated.IsnadMIS

open Scripture.Core.Provenance.Menger
open Scripture.Core.Provenance.Corroboration

{body}
/-- The certified corroboration numbers, in the order above. -/
theorem corroboration_numbers : [{names}] = [{ks}] := rfl

/-- Exactness for the largest certified bundle: no interior-disjoint family of valid
chains from the virtual origin to the collector is larger than {top.k}. -/
theorem {top.name}_exact (fam : List Chain)
    (hval : ∀ c ∈ fam, ∃ c', c = 0 :: c' ∧ Valid {top.name}_E c ∧ c'.getLast? = some {len(top.vertices) - 1})
    (hd : DisjointFamily fam) : fam.length ≤ {top.k} :=
  {top.name}.maximal fam hval hd

end Scripture.Islamic.Generated.IsnadMIS
'''


def stats(data: MisData, certs: list[mc.Cert], shown: list[mc.Cert], held: list[mc.Cert],
          subset: int | None, file_shas: dict[str, str]) -> dict:
    shown_names = {c.name for c in shown}
    rows = [{"name": c.name, "kind": c.kind, "label": c.label, "chains": c.chains,
             "vertices": len(c.vertices), "edges": len(c.edges), "corroboration": c.k,
             "cut": c.cut, "grade": mc.grade(c.k),
             "mutawatir": {str(tau): c.k >= tau for tau in mc.TAWATUR},
             "in_lean": c.name in shown_names,
             "skip": (None if c.name in shown_names else
                      "over the kernel vertex cap" if len(c.vertices) > MAX_LEAN_VERTICES else
                      "beyond the kernel-checked subset")}
            for c in certs]
    by_k: dict[str, int] = defaultdict(int)
    for r in rows:
        by_k[str(r["corroboration"])] += 1
    return {
        "schema": "lean-scripture-mis-v1",
        "source": {**PIN, "files": file_shas},
        "orientation": ("teacher -> student; chains run from the earliest narrator toward the "
                        "compiler's circle; origin 1 and collector 0 are virtual (the MIDS graph "
                        "has no Prophet node)"),
        "dataset": {"hadiths": data.hadiths, "narrators": data.narrators,
                    "edges": data.edges, "chains": len(data.chains),
                    "multi_chain_hadiths": len(certs),
                    "single_chain_hadiths": data.hadiths - len(certs)},
        "certificates": rows,
        "distribution": {"hadith": dict(sorted(by_k.items()))},
        "in_lean": len(shown),
        "lean_subset_bound": subset,
        "skipped_vertex_cap": sum(r["skip"] == "over the kernel vertex cap" for r in rows),
        "skipped_subset_bound": sum(r["skip"] == "beyond the kernel-checked subset" for r in rows),
        "largest_in_lean": max(shown, key=lambda c: (len(c.vertices), c.name)).name,
        "thresholds": list(mc.TAWATUR),
    }


def render(data: MisData, subset: int | None = LEAN_SUBSET,
           file_shas: dict[str, str] | None = None) -> dict[str, str]:
    certs = hadith_bundles(data.chains)
    shown, held = select_shown(certs, subset)
    return {"lean": lean_module(data, certs, shown, held, subset),
            "stats": json.dumps(stats(data, certs, shown, held, subset,
                                      file_shas or {}), indent=2, sort_keys=True) + "\n"}


def main(argv: list[str], pinned: Path = PINNED, lean_out: Path = LEAN_OUT,
         stats_out: Path = STATS_OUT, subset: int | None = LEAN_SUBSET) -> int:
    sheets = {key: pinned / name for key, name in SHEETS.items()}
    missing = [str(p) for p in sheets.values() if not p.exists()]
    if missing:
        print(f"missing {missing[0]}: run scripts/mis_certs.py fetch")
        return 2
    for key, path in sheets.items():
        sha = mc.file_sha256(path)
        if sha != FILE_SHA256[SHEETS[key]]:
            print(f"pin mismatch: {path.name} has sha256 {sha}")
            return 1
    file_shas = {SHEETS[key]: mc.file_sha256(path) for key, path in sheets.items()}
    texts = render(load(pinned), subset, file_shas)
    outputs = {Path(lean_out): texts["lean"], Path(stats_out): texts["stats"]}
    if "--check" in argv:
        drift = [str(p) for p, text in outputs.items() if not p.exists() or p.read_text(encoding="utf-8") != text]
        print("MIDS certificates up to date" if not drift else "drift: " + ", ".join(drift))
        return 1 if drift else 0
    for p, text in outputs.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        print(f"wrote {p}")
    return 0