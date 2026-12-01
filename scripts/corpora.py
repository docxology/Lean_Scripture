#!/usr/bin/env python3
"""Fetch pinned upstream snapshots and build the sharded corpora.

    uv run --locked --extra dev python scripts/corpora.py fetch   # network: pinned commits/URLs
    uv run --locked --extra dev python scripts/corpora.py build   # .cache/upstream/pinned -> data/corpus/shards
    uv run --locked --extra dev python scripts/corpora.py check   # rebuild in a temp dir; fail on any byte drift

`fetch` writes ``data/upstream/sources.lock.json`` (SHA-256 of every fetched file)
on first use and verifies against it afterwards.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import re
import shutil
import subprocess
import sys
import tempfile
import urllib.request
from pathlib import Path

import yaml

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import corpus_shards as cs  # noqa: E402

SOURCES = ROOT / "data" / "upstream" / "sources.yaml"
LOCK = ROOT / "data" / "upstream" / "sources.lock.json"
PINNED = ROOT / ".cache" / "upstream" / "pinned"
SHARDS = ROOT / "data" / "corpus" / "shards"


def expand_braces(pattern: str) -> list[str]:
    parts = re.split(r"(\{[^}]*\})", pattern)
    options = [p[1:-1].split(",") if p.startswith("{") else [p] for p in parts]
    return ["".join(c) for c in itertools.product(*options)]


def git_fetch(repo: str, commit: str, patterns: list[str], dest: Path) -> list[Path]:
    work = dest / ".git-work"
    if work.exists():
        shutil.rmtree(work)
    run = lambda *a: subprocess.run(a, cwd=work, check=True, capture_output=True, text=True)  # noqa: E731
    work.mkdir(parents=True)
    run("git", "init", "-q")
    run("git", "config", "core.quotepath", "false")  # non-ASCII paths (e.g. 论语/) listed verbatim
    run("git", "remote", "add", "origin", f"https://github.com/{repo}")
    run("git", "fetch", "-q", "--depth", "1", "--filter=blob:none", "origin", commit)
    names = run("git", "ls-tree", "-r", "--name-only", "FETCH_HEAD").stdout.split("\n")
    wanted = sorted({n for n in names for p in patterns if Path(n).match(p) and n.count("/") == p.count("/")})
    run("git", "sparse-checkout", "set", "--no-cone", *wanted)
    run("git", "checkout", "-q", "FETCH_HEAD")
    out = []
    for n in wanted:
        target = dest / n
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / n, target)
        out.append(target)
    shutil.rmtree(work)
    return out


def fetch() -> int:
    spec = yaml.safe_load(SOURCES.read_text(encoding="utf-8"))
    lock = json.loads(LOCK.read_text(encoding="utf-8")) if LOCK.exists() else {}
    new_lock = {}
    for shard in spec["shards"]:
        dest = PINNED / shard["name"]
        dest.mkdir(parents=True, exist_ok=True)
        if "repo" in shard:
            files = git_fetch(shard["repo"], shard["commit"], expand_braces(shard["files"]), dest)
        else:
            target = dest / Path(shard["url"]).name
            with urllib.request.urlopen(shard["url"].replace(" ", "%20"), timeout=120) as r:  # noqa: S310
                target.write_bytes(r.read())
            files = [target]
        for f in files:
            key = f"{shard['name']}/{f.relative_to(dest)}"
            new_lock[key] = cs.file_sha256(f)
    # every locked file must come back byte-identical; files of newly added shards extend the lock
    bad = sorted(k for k in lock if new_lock.get(k) != lock[k])
    if bad:
        print("pin mismatch:\n  " + "\n  ".join(bad))
        return 1
    added = sorted(set(new_lock) - set(lock))
    LOCK.write_text(json.dumps(new_lock, indent=1, sort_keys=True) + "\n", encoding="utf-8")
    print(f"fetched {len(new_lock)} files; lock {'verified' if lock else 'written'}"
          + (f"; {len(added)} new file(s) locked" if lock and added else ""))
    return 0


def build(out: Path) -> dict:
    out.mkdir(parents=True, exist_ok=True)
    p = PINNED
    oshb_units, codes = cs.parse_oshb(p / "oshb" / "wlc")
    apparatus = cs.parse_sblgnt_apparatus(p / "sblgnt" / "data" / "sblgntapp" / "text")
    results = [
        cs.build_shard("oshb", "biblical/tanakh", oshb_units, out, extra={"morph_codes": len(codes)}),
        cs.build_shard("sblgnt", "biblical/protestant66", cs.parse_sblgnt(p / "sblgnt" / "data" / "sblgnt" / "text"),
                       out, extra={"apparatus_units": len(apparatus)}),
        cs.build_shard("dhp", "buddhist/paliTipitaka", cs.parse_dhp(p / "dhp" / "root" / "pli" / "ms" / "sutta" / "kn" / "dhp"), out),
        cs.build_shard("mishnah_berakhot", "talmudic/mishnah",
                       cs.parse_mishnah(p / "mishnah_berakhot" / "merged.json", 1, "Mishnah Berakhot"), out),
        cs.build_shard("quran", "quranic/hafs", cs.parse_tanzil(p / "quran" / "data" / "tanzil" / "simple.json"),
                       out, verbatim=True),
        cs.build_shard("rigveda", "vedic/rig",
                       cs.parse_gretil_rv(p / "rigveda" / "1_sanskr" / "sa_Rgveda-edAufrecht.xml"), out),
        cs.build_shard("mishnah_kiddushin", "talmudic/mishnah",
                       cs.parse_mishnah(p / "mishnah_kiddushin" / "merged.json", 30, "Mishnah Kiddushin"), out),
        cs.build_shard("lunyu", "chinese/lunyu", cs.parse_chinese_poetry(p / "lunyu" / "论语" / "lunyu.json", "Lunyu"),
                       out),
    ]
    (out / "oshb_morph_codes.tsv").write_text("".join(f"{c}\t{n}\n" for c, n in codes.items()), encoding="utf-8")
    (out / "sblgnt_apparatus.jsonl").write_text(
        "".join(json.dumps(u, ensure_ascii=False, sort_keys=True) + "\n" for u in apparatus), encoding="utf-8")
    index = {"schema": "lean-scripture-shards-v1",
             "shards": [{"name": r.name, "tradition": r.tradition, "units": r.units, "blob_sha256": r.blob_sha256,
                         "nfc_changes": r.nfc_changes, **r.extra} for r in results],
             "total_units": sum(r.units for r in results)}
    (out / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return index


def check() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp))
        drift = [f.name for f in sorted(Path(tmp).iterdir())
                 if not (SHARDS / f.name).exists() or (SHARDS / f.name).read_bytes() != f.read_bytes()]
    print("shards up to date" if not drift else "drift: " + ", ".join(drift))
    return 1 if drift else 0


if __name__ == "__main__":
    cmd = sys.argv[1:] or ["build"]
    if cmd == ["fetch"]:
        raise SystemExit(fetch())
    if cmd == ["check"]:
        raise SystemExit(check())
    if cmd == ["build"]:
        idx = build(SHARDS)
        print(json.dumps({s["name"]: s["units"] for s in idx["shards"]}), "total", idx["total_units"])
        raise SystemExit(0)
    print(__doc__)
    raise SystemExit(2)
