#!/usr/bin/env python3
"""Per-hadith Menger certificates for the Multi-IsnadSet (MIDS) Sahih Muslim dataset.

    uv run --locked --extra dev python scripts/mis_certs.py fetch     # verify the pinned zip, extract into .cache/
    uv run --locked --extra dev python scripts/mis_certs.py           # write Lean module + data/stats/mis.json
    uv run --locked --extra dev python scripts/mis_certs.py --check   # fail on drift
"""

from __future__ import annotations

import sys
import zipfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "src"))

import mis_certs as mis  # noqa: E402


def fetch() -> int:
    if not mis.ZIP_STAGED.exists():
        print(f"missing {mis.ZIP_STAGED}: download {mis.PIN['url']} (version {mis.PIN['version']}, "
              f"sha256 {mis.PIN['sha256']}) and place it there")
        return 2
    sha = mis.mc.file_sha256(mis.ZIP_STAGED)
    if sha != mis.PIN["sha256"]:
        print(f"pin mismatch: {mis.ZIP_STAGED} has sha256 {sha}")
        return 1
    mis.PINNED.mkdir(parents=True, exist_ok=True)
    with zipfile.ZipFile(mis.ZIP_STAGED) as zf:
        for name in mis.SHEETS.values():
            members = [n for n in zf.namelist() if Path(n).name == name]
            if len(members) != 1:
                print(f"zip does not contain exactly one {name}")
                return 1
            target = mis.PINNED / name
            target.write_bytes(zf.read(members[0]))
            sha = mis.mc.file_sha256(target)
            if sha != mis.FILE_SHA256[name]:
                print(f"pin mismatch: extracted {name} has sha256 {sha}")
                return 1
    print(f"fetched {len(mis.SHEETS)} workbooks into {mis.PINNED} (zip pin verified)")
    return 0


if __name__ == "__main__":
    args = sys.argv[1:]
    raise SystemExit(fetch() if args == ["fetch"] else mis.main(args))