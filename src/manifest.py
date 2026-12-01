"""Source-tree manifest (``MANIFEST_SHA256.txt``) for shipping and drift checks."""

from __future__ import annotations

import hashlib
import subprocess
from pathlib import Path

EXCLUDED_PREFIXES = ("lean/.lake/", ".venv/", "output/", ".pytest_cache/")
EXCLUDED_NAMES = ("MANIFEST_SHA256.txt",)


def tracked_files(root: Path) -> list[str]:
    """Files tracked by git (sorted), minus generated and cache paths."""
    out = subprocess.run(
        ["git", "ls-files"], cwd=root, capture_output=True, text=True, check=True
    ).stdout.split("\n")
    return sorted(
        f for f in out
        if f and not f.startswith(EXCLUDED_PREFIXES) and Path(f).name not in EXCLUDED_NAMES
    )


def sha256_file(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def render(root: Path, files: list[str]) -> str:
    """``<sha256>  ./<path>`` lines, ``shasum -c`` compatible."""
    return "".join(f"{sha256_file(root / f)}  ./{f}\n" for f in files)


def check(root: Path, manifest_text: str) -> list[str]:
    """Paths whose current hash differs from (or is missing in) the manifest."""
    problems = []
    for line in manifest_text.splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        p = root / rel.removeprefix("./")
        if not p.exists():
            problems.append(f"missing {rel}")
        elif sha256_file(p) != digest:
            problems.append(f"changed {rel}")
    return problems
