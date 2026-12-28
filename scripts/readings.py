#!/usr/bin/env python3
"""Compile an offline, printable comparison of the Lean-exported trials."""
from __future__ import annotations

import hashlib
import json
import sys
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))

from corpus_ingest import unpack_blob  # noqa: E402
from formalization_map import locate  # noqa: E402
from stats import load_domain  # noqa: E402


def witness(root: Path, shard: str, path: str, uid: str) -> dict:
    """Bind the supplied locus to an indexed, digest-checked payload."""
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
    # Only include the public-domain sample and SuttaCentral roots inline.
    # Give the other editions their index and address, retaining their own terms.
    if shard in {"sample", "udana", "nidana"}:
        item["text"] = text
    return item


def render(root: Path) -> str:
    rows = load_domain(root / "data/stats/domain.jsonl")["readings"]
    notes = yaml.safe_load((root / "data/readings.yaml").read_text(encoding="utf-8"))
    if [r["id"] for r in rows] != list(notes):
        raise ValueError("reading IDs or order disagree with the Lean export")
    for row in rows:
        note = notes[row["id"]]
        proof = locate(root / "lean", "Scripture." + note["proof"])
        if proof is None or not 0 <= note["focus"] < len(row["rules"]):
            raise ValueError(f"invalid proof or selection for {row['id']}")
        row.update(note)
        row["file"] = "../" + proof[0]
        row["line"] = proof[1]
        row["witnesses"] = [witness(root, *loc) for loc in row.pop("loci", [])]
    payload = json.dumps(rows, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    template = (root / "scripts/readings.template.html").read_text(encoding="utf-8")
    return template.replace("{{READINGS}}", payload)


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
