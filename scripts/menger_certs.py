#!/usr/bin/env python3
"""Exact Menger certificates for a real isnād dataset.

    uv run --locked --extra dev python scripts/menger_certs.py fetch     # pinned clone into .cache/
    uv run --locked --extra dev python scripts/menger_certs.py           # write Lean module + data/stats/menger.json
    uv run --locked --extra dev python scripts/menger_certs.py --check   # fail on drift
"""

from __future__ import annotations

import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

import menger_certs as mc  # noqa: E402


def fetch() -> int:
    dest = mc.PINNED
    work = dest.parent / (dest.name + ".git-work")
    shutil.rmtree(work, ignore_errors=True)
    work.mkdir(parents=True)

    def run(*args: str) -> str:
        return subprocess.run(args, cwd=work, check=True, capture_output=True, text=True).stdout

    run("git", "init", "-q")
    run("git", "remote", "add", "origin", f"https://github.com/{mc.PIN['repo']}")
    run("git", "fetch", "-q", "--depth", "1", "origin", mc.PIN["commit"])
    run("git", "checkout", "-q", "FETCH_HEAD")
    target = dest / mc.PIN["file"]
    target.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(work / mc.PIN["file"], target)
    shutil.rmtree(work)
    sha = mc.file_sha256(target)
    print(f"fetched {target} ({'pin verified' if sha == mc.PIN['sha256'] else 'PIN MISMATCH ' + sha})")
    return 0 if sha == mc.PIN["sha256"] else 1


if __name__ == "__main__":
    args = sys.argv[1:]
    raise SystemExit(fetch() if args == ["fetch"] else mc.main(args))
