#!/usr/bin/env python3
"""Fetch pinned upstream snapshots and build the sharded corpora.

    uv run --locked --extra dev python scripts/corpora.py fetch   # network: pinned commits/URLs
    uv run --locked --extra dev python scripts/corpora.py fetch --only nidana   # one named pin set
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
    literal = {p for p in patterns if not any(ch in p for ch in "*?[")}
    globs = [p for p in patterns if p not in literal]
    wanted = sorted({n for n in names if n in literal}
                    | {n for n in names for p in globs if Path(n).match(p) and n.count("/") == p.count("/")})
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


def raw_fetch(shard: dict, dest: Path, lock: dict[str, str]) -> list[Path]:
    """Fetch a short list of explicit paths at a full Git commit, without a Git checkout."""
    paths = expand_braces(shard["files"])
    if not re.fullmatch("[0-9a-f]{40}", shard["commit"]) or not all(
        re.fullmatch(r"[\w./-]+", name) and not name.startswith("/") and ".." not in Path(name).parts
        for name in paths
    ):
        raise ValueError("raw sources require a commit and literal relative paths")
    staged = {}
    for name in paths:
        url = f"https://raw.githubusercontent.com/{shard['repo']}/{shard['commit']}/{name}"
        with urllib.request.urlopen(url, timeout=30) as response:  # noqa: S310
            payload = response.read()
        key = f"{shard['name']}/{name}"
        if key in lock and hashlib.sha256(payload).hexdigest() != lock[key]:
            raise ValueError(f"pin mismatch: {key}")
        staged[dest / name] = payload
    for target, payload in staged.items():
        target.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as tmp:
            tmp.write(payload)
        Path(tmp.name).replace(target)
    return list(staged)


def fetch(only: str | None = None, *, local_pin: Path | None = None) -> int:
    """Allow an offline copy of a single URL source only against a known digest."""
    spec = yaml.safe_load(SOURCES.read_text(encoding="utf-8"))
    lock = json.loads(LOCK.read_text(encoding="utf-8")) if LOCK.exists() else {}
    selected = [s for s in spec["shards"] if only is None or s["name"] == only]
    if not selected:
        print(f"unknown shard: {only}")
        return 1
    if local_pin is not None and (not only or "url" not in selected[0]):
        raise ValueError("a local pin requires one URL source")
    new_lock = {k: v for k, v in lock.items() if only and not k.startswith(only + "/")}
    retained = len(new_lock)
    for shard in selected:
        dest = PINNED / shard["name"]
        dest.mkdir(parents=True, exist_ok=True)
        if shard.get("transport") == "raw":
            files = raw_fetch(shard, dest, lock)
        elif "repo" in shard:
            files = git_fetch(shard["repo"], shard["commit"], expand_braces(shard["files"]), dest)
            if shard.get("follow") == "shabados-bani-lines":  # the bani lists its line records
                lines = [cs.shabados_line_path(i) for i in cs.shabados_bani_lines(files[0])]
                files += git_fetch(shard["repo"], shard["commit"], lines, dest)
        else:
            target = dest / Path(shard["url"]).name
            key = f"{shard['name']}/{target.name}"
            expected = lock.get(key, shard.get("sha256"))
            if local_pin is None:
                with urllib.request.urlopen(shard["url"].replace(" ", "%20"), timeout=120) as r:  # noqa: S310
                    payload = r.read()
            elif expected:
                payload = local_pin.read_bytes()
            else:
                raise ValueError("no digest for offline import")
            if expected and hashlib.sha256(payload).hexdigest() != expected:
                raise ValueError(f"pin mismatch before cache replacement: {key}")
            with tempfile.NamedTemporaryFile(dir=dest, delete=False) as tmp:
                tmp.write(payload)
            Path(tmp.name).replace(target)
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
    print(f"fetched {len(new_lock) - retained} files; selected pins {'verified' if lock else 'written'}"
          + (f"; {len(added)} new file(s) locked" if lock and added else ""))
    return 0


def selected_files(name: str, base: Path) -> list[Path]:
    """Only the selected, lock-verified witnesses may assign ordinals to this shard."""
    spec = yaml.safe_load(SOURCES.read_text(encoding="utf-8"))
    shard = next(s for s in spec["shards"] if s["name"] == name)
    lock = json.loads(LOCK.read_text(encoding="utf-8"))
    paths = expand_braces(shard["files"])
    files = [base / path for path in paths]
    for path, f in zip(paths, files):
        if not f.is_file() or cs.file_sha256(f) != lock.get(f"{name}/{path}"):
            raise ValueError(f"absent or mismatched {name} pin: {path}")
    return files


def nidana_units(base: Path) -> list[cs.Unit]:
    return cs.parse_pali_files(selected_files("nidana", base), "sn", "SN", 6)


def build(out: Path) -> dict:
    out.mkdir(parents=True, exist_ok=True)
    p = PINNED
    oshb_units, codes = cs.parse_oshb(p / "oshb" / "wlc")
    apparatus = cs.parse_sblgnt_apparatus(p / "sblgnt" / "data" / "sblgntapp" / "text")
    [elements] = selected_files("elements", p / "elements")
    [johns] = selected_files("hammurabi", p / "hammurabi")
    results = [
        cs.build_shard("oshb", "biblical/tanakh", oshb_units, out, extra={"morph_codes": len(codes)}),
        cs.build_shard("sblgnt", "biblical/protestant66", cs.parse_sblgnt(p / "sblgnt" / "data" / "sblgnt" / "text"),
                       out, extra={"apparatus_units": len(apparatus)}),
        cs.build_shard("dhp", "buddhist/paliTipitaka", cs.parse_dhp(p / "dhp" / "root" / "pli" / "ms" / "sutta" / "kn" / "dhp"), out),
        cs.build_shard("nidana", "buddhist/paliTipitaka",
                       nidana_units(p / "nidana"), out),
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
        cs.build_shard("mengzi", "chinese/mengzi",
                       cs.parse_chinese_poetry(p / "mengzi" / "四书五经" / "mengzi.json", "Mengzi"), out),
        cs.build_shard("daxue", "chinese/daxue",
                       cs.parse_chinese_poetry(p / "daxue" / "四书五经" / "daxue.json", "Daxue"), out),
        cs.build_shard("zhongyong", "chinese/zhongyong",
                       cs.parse_chinese_poetry(p / "zhongyong" / "四书五经" / "zhongyong.json", "Zhongyong"), out),
        cs.build_shard("shijing", "chinese/shijing", cs.parse_shijing(p / "shijing" / "诗经" / "shijing.json"), out),
        cs.build_shard("udana", "buddhist/paliTipitaka",
                       cs.parse_pali_book(p / "udana" / "root" / "pli" / "ms" / "sutta" / "kn" / "ud", "ud", "Ud", 3), out),
        cs.build_shard("itivuttaka", "buddhist/paliTipitaka",
                       cs.parse_pali_book(p / "itivuttaka" / "root" / "pli" / "ms" / "sutta" / "kn" / "iti", "iti", "Iti", 4),
                       out),
        cs.build_shard("suttanipata", "buddhist/paliTipitaka",
                       cs.parse_pali_book(p / "suttanipata" / "root" / "pli" / "ms" / "sutta" / "kn" / "snp", "snp", "Snp", 5),
                       out),
        cs.build_shard("mishnah_avot", "talmudic/mishnah",
                       cs.parse_mishnah(p / "mishnah_avot" / "merged.json", 39, "Mishnah Avot"), out),
        cs.build_shard("mishnah_sanhedrin", "talmudic/mishnah",
                       cs.parse_mishnah(p / "mishnah_sanhedrin" / "merged.json", 34, "Mishnah Sanhedrin"), out),
        cs.build_shard("mmk", "buddhist/sanskrit",
                       cs.parse_gretil_marked(p / "mmk" / "1_sanskr" / "sa_nAgArjuna-mUlamadhyamakakArikA.xml", "MMK", "MMK"),
                       out),
        cs.build_shard("yogasutra", "darsana/yoga",
                       cs.parse_gretil_marked(p / "yogasutra" / "1_sanskr" / "sa_pataJjali-yogasUtra.xml", "YS", "YS"), out),
        cs.build_shard("katha_upanishad", "vedic/upanisad",
                       cs.parse_gretil_marked(p / "katha_upanishad" / "1_sanskr" / "sa_kathopaniSad.xml", "KaU", "KaU"), out),
        cs.build_shard("book_of_mormon", "restoration/bookOfMormon",
                       cs.parse_lds(p / "book_of_mormon" / "book-of-mormon.json"), out),
        cs.build_shard("japji", "sikh/guruGranthSahib", cs.parse_shabados_bani(p / "japji", "JAPJ", "SGGS"), out),
        cs.build_shard("vulgate_clementine", "biblical/catholic73",
                       cs.parse_scrollmapper(p / "vulgate_clementine" / "formats" / "json" / "VulgClementine.json", "Vg"),
                       out),
        cs.build_shard("hammurabi", "mesopotamian/hammurabi", cs.parse_hammurabi(johns), out),
        cs.build_shard("elements", "greek/elements", cs.parse_elements(elements), out),
    ]
    (out / "oshb_morph_codes.tsv").write_text("".join(f"{c}\t{n}\n" for c, n in codes.items()), encoding="utf-8")
    (out / "sblgnt_apparatus.jsonl").write_text(
        "".join(json.dumps(u, ensure_ascii=False, sort_keys=True) + "\n" for u in apparatus), encoding="utf-8")
    index = {"schema": "lean-scripture-shards-v1",
             "shards": [{"name": r.name, "tradition": r.tradition, "units": r.units, "blob_sha256": r.blob_sha256,
                         "nfc_changes": r.nfc_changes, **r.extra} for r in results],
             "distinct_uids": cs.distinct_addresses(out, results),
             "total_units": sum(r.units for r in results)}
    (out / "index.json").write_text(json.dumps(index, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return index


def check() -> int:
    with tempfile.TemporaryDirectory() as tmp:
        build(Path(tmp))
        drift = [f.name for f in sorted(Path(tmp).iterdir())
                 if not (SHARDS / f.name).exists() or (SHARDS / f.name).read_bytes() != f.read_bytes()]
        drift += [f.name for f in sorted(SHARDS.iterdir())
                  if f.suffix in {".loci", ".bin", ".manifest"} and not (Path(tmp) / f.name).exists()]
    print("shards up to date" if not drift else "drift: " + ", ".join(drift))
    return 1 if drift else 0


if __name__ == "__main__":
    cmd = sys.argv[1:] or ["build"]
    if cmd == ["fetch"]:
        raise SystemExit(fetch())
    if len(cmd) == 3 and cmd[:2] == ["fetch", "--only"]:
        raise SystemExit(fetch(cmd[2]))
    if len(cmd) == 5 and cmd[:2] == ["fetch", "--only"] and cmd[3] == "--from-file":
        raise SystemExit(fetch(cmd[2], local_pin=Path(cmd[4])))
    if cmd == ["check"]:
        raise SystemExit(check())
    if cmd == ["build"]:
        idx = build(SHARDS)
        print(json.dumps({s["name"]: s["units"] for s in idx["shards"]}), "total", idx["total_units"])
        raise SystemExit(0)
    print(__doc__)
    raise SystemExit(2)
