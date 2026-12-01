#!/usr/bin/env python3
"""Type-check the Cubical Agda bridge (agda/Everything.agda).

    python3 scripts/agda_check.py --agda /path/to/agda --cubical /path/to/cubical

`--agda` defaults to $AGDA or `agda` on PATH; `--cubical` (a checkout of
agda/cubical containing cubical.agda-lib) defaults to $CUBICAL_DIR or
.cache/agda/cubical.  A throwaway libraries file registers exactly the pinned
cubical checkout and agda/lean-scripture.agda-lib, so no user-level Agda
configuration is read.  The exit code is Agda's (0 = every module checked under
--safe), or 2 for a setup error.  Pins live in agda/README.md.
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AGDA_DIR = ROOT / "agda"
AGDA_VERSION = "2.8.0"
CUBICAL_LIB = "cubical-0.9"
CUBICAL_COMMIT = "b150186d2544e7efeddd31e5d14a8b9ecbb100f7"  # tag v0.9


def setup_problems(agda: str | None, cubical: Path) -> list[str]:
    problems = []
    if agda is None or shutil.which(agda) is None:
        problems.append(f"agda binary not found: {agda} (pass --agda or set AGDA)")
    else:
        out = subprocess.run([agda, "--version"], capture_output=True, text=True, check=False).stdout
        if f"Agda version {AGDA_VERSION}" not in out:
            problems.append(f"expected Agda {AGDA_VERSION}, got: {out.strip() or 'no version output'}")
    lib = cubical / "cubical.agda-lib"
    if not lib.is_file():
        problems.append(f"no cubical.agda-lib under {cubical}")
    elif not re.search(rf"^name:\s*{re.escape(CUBICAL_LIB)}\s*$", lib.read_text(encoding="utf-8"), re.M):
        problems.append(f"{lib} is not {CUBICAL_LIB}")
    elif (cubical / ".git").exists():
        head = subprocess.run(["git", "-C", str(cubical), "rev-parse", "HEAD"], capture_output=True, text=True,
                              check=False).stdout.strip()
        if head != CUBICAL_COMMIT:
            problems.append(f"cubical checkout at {head or '?'}, expected {CUBICAL_COMMIT} (tag v0.9)")
    for f in sorted(AGDA_DIR.rglob("*.agda")):
        if "_build" in f.parts:
            continue
        head = f.read_text(encoding="utf-8").split("\n", 1)[0]
        if not (head.startswith("{-# OPTIONS") and "--safe" in head and "--cubical" in head):
            problems.append(f"{f.relative_to(ROOT)}: first line must be an OPTIONS pragma with --cubical --safe")
    return problems


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    ap.add_argument("--agda", default=os.environ.get("AGDA") or shutil.which("agda"))
    ap.add_argument("--cubical", type=Path,
                    default=Path(os.environ.get("CUBICAL_DIR", ROOT / ".cache" / "agda" / "cubical")))
    ap.add_argument("--entry", default="Everything.agda")
    args = ap.parse_args(argv)
    problems = setup_problems(args.agda, args.cubical.resolve())
    if problems:
        print("setup FAILED:\n  " + "\n  ".join(problems))
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        libs = Path(tmp) / "libraries"
        libs.write_text(f"{args.cubical.resolve() / 'cubical.agda-lib'}\n{AGDA_DIR / 'lean-scripture.agda-lib'}\n",
                        encoding="utf-8")
        start = time.monotonic()
        proc = subprocess.run([args.agda, f"--library-file={libs}", args.entry], cwd=AGDA_DIR,
                              capture_output=True, text=True, check=False)
        elapsed = time.monotonic() - start
    own = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip().startswith("Checking ")
           and "Cubical." not in ln and "Agda." not in ln]
    if proc.returncode != 0:
        print(proc.stdout[-4000:] + proc.stderr[-4000:])
        print(f"agda FAILED (exit {proc.returncode}) after {elapsed:.1f}s")
        return proc.returncode
    print(f"ok: {args.entry} type-checks under --cubical --safe ({len(own)} bridge module(s) rechecked, "
          f"{elapsed:.1f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
