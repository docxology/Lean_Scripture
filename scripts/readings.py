#!/usr/bin/env python3
"""Compile an offline, printable comparison of the Lean-exported trials."""
from __future__ import annotations

import hashlib
import json
import re
from urllib.parse import urlsplit
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from comparison import comparisons  # noqa: E402
from corpus_ingest import unpack_blob  # noqa: E402
from formalization_map import locate  # noqa: E402
from stats import load_declarations, load_domain  # noqa: E402


def witness(root: Path, shard: str, path: str, uid: str) -> dict:
    """Bind the supplied locus to an indexed, digest-checked payload."""
    if not re.fullmatch(r"[a-z][a-z_0-9]*", shard) or not re.fullmatch(r"[0-9a-f]{16}", uid):
        raise ValueError("invalid witness key")
    base = root / "data/corpus"
    if shard == "sample":
        index = base / "MANIFEST.sha256"
        rows = [line.split("  ", 4) for line in index.read_text().splitlines()[2:]]
        refs = [ref for _, key, _, pos, ref in rows if (pos, key) == (path, uid)]
    else:
        base /= "shards"
        index = base / f"{shard}.loci"
        rows = [line.split("\t") for line in index.read_text().splitlines()]
        refs = [ref for pos, key, ref in rows if (pos, key) == (path, uid)]
    if len(refs) != 1:
        raise ValueError(f"unresolved locus {shard} {path} {uid}")
    text = dict(unpack_blob((base / f"{shard}.bin").read_bytes()))[int(uid, 16)]
    if hashlib.sha256(text.encode()).hexdigest()[:16] != uid:
        raise ValueError(f"payload mismatch for {shard} {path}")
    item = {"ref": refs[0], "uid": uid, "path": path, "shard": shard,
            "index": "../" + index.relative_to(root).as_posix()}
    # Keep other editions as addresses. Japjī lines carry the Shabad OS MIT notice.
    if shard in {"sample", "udana", "nidana", "elements", "hammurabi", "japji"}:
        item["text"] = text
        if shard == "sample":
            sample = json.loads((root / "data/upstream/sample_corpus.json").read_text())["units"]
            item["lang"] = next(u["lang"] for u in sample if u["ref"] == item["ref"])
        else:
            item["lang"] = {"elements": "grc", "hammurabi": "en", "japji": "pa-Guru"}.get(shard, "pi")
    return item


class UniqueLoader(yaml.SafeLoader):
    """Reject ambiguous duplicate keys at any depth of the editorial file."""

    def construct_mapping(self, node, deep=False):
        result = super().construct_mapping(node, deep)
        if len(result) != len(node.value):
            raise ValueError("duplicate reading or note key")
        return result


def proof_link(root: Path, decls: dict, name: str) -> dict:
    """Check the qualified name and module against Lean's own inventory."""
    full = "Scripture." + name
    record = decls.get(full)
    found = locate(root / "lean", full)
    if (not record or record["kind"] != "theorem" or record["generated"] or not found
            or Path(found[0]).as_posix() != "lean/" + record["module"].replace(".", "/") + ".lean"):
        raise ValueError(f"unresolved theorem {name}")
    return {"file": "../" + Path(found[0]).as_posix(), "line": found[1]}


def editorial(row: dict, note: dict) -> None:
    required = {"focus", "title", "note", "proof"}
    if not required <= note.keys() or note.keys() - required - {"source", "loci"}:
        raise ValueError(f"invalid editorial fields for {row['id']}")
    if not all(isinstance(note[k], str) and note[k].strip() for k in required - {"focus"}):
        raise ValueError("invalid reading label")
    if type(note["focus"]) is not int or not 0 <= note["focus"] < len(row["rules"]):
        raise ValueError(f"invalid selection for {row['id']}")
    if "source" in note:
        url = urlsplit(note["source"])
        if url.scheme != "https" or not url.hostname:
            raise ValueError("expected HTTPS source")
    elif not note.get("loci"):
        raise ValueError("missing witness")
    if len(set(row["seeds"])) != len(row["seeds"]):
        raise ValueError("duplicate starting atom")


def render(root: Path) -> str:
    domain = load_domain(root / "data/stats/domain.jsonl")
    paired = comparisons(domain)
    rows = domain["readings"]
    decls = {d["name"]: d for d in load_declarations(root / "data/stats/declarations.jsonl")}
    notes = yaml.load((root / "data/readings.yaml").read_text(encoding="utf-8"), Loader=UniqueLoader)
    if [r["id"] for r in rows] != list(notes):
        raise ValueError("reading IDs or order disagree with the Lean export")
    for row in rows:
        note = notes[row["id"]]
        editorial(row, note)
        row.update(note)
        row.update(proof_link(root, decls, note["proof"]))
        row["witnesses"] = [witness(root, *loc) for loc in row.pop("loci", [])]
    theorem_links = {}
    for key, module in (("verdict", "Consequence"), ("separating_model", "Consequence"),
                        ("empty_iff", "Comparison"), ("validates_iff_all", "Comparison"),
                        ("blocks_iff_hits", "Support"), ("within_iff", "Support")):
        link = proof_link(root, decls, f"Core.Logic.{module}.{key}")
        theorem_links[key] = f"{link['file']}#L{link['line']}"
    payload = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    template = (root / "scripts/readings.template.html").read_text(encoding="utf-8")
    template = template.replace("{{COMPARISONS}}", json.dumps(paired).replace("<", "\\u003c"))
    return template.replace("{{THEOREMS}}", json.dumps(theorem_links)).replace("{{READINGS}}", payload)


def main(args: list[str]) -> int:
    if args not in ([], ["--check"]):
        print("usage: python scripts/readings.py [--check]")
        return 2
    target = ROOT / "docs/readings.html"
    page = render(ROOT)
    if args:
        if not target.exists() or target.read_text(encoding="utf-8") != page:
            print("stale docs/readings.html — run scripts/readings.py")
            return 1
    else:
        target.write_text(page, encoding="utf-8")
    print("docs/readings.html is current")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
