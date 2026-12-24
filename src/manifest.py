"""Source-tree manifest (``MANIFEST_SHA256.txt``) for shipping and drift checks."""

from __future__ import annotations

import hashlib
import subprocess
from pathlib import Path

EXCLUDED_PREFIXES = ("lean/.lake/", ".venv/", "output/", ".pytest_cache/")
EXCLUDED_NAMES = ("MANIFEST_SHA256.txt",)


def tracked_files(root: Path) -> list[str] | None:
    """Files tracked by git (sorted), minus generated and cache paths.

    Returns ``None`` when ``root`` is not the top level of a Git worktree (for
    example, an extracted ``git archive``), so callers can fall back to the
    manifest itself.
    """
    resolved = Path(root).resolve()
    try:
        top = subprocess.run(
            ["git", "rev-parse", "--show-toplevel"],
            cwd=root, capture_output=True, text=True, check=False,
        )
        if top.returncode != 0 or Path(top.stdout.strip()).resolve() != resolved:
            return None
        proc = subprocess.run(
            ["git", "ls-files"], cwd=root, capture_output=True, text=True, check=False
        )
    except OSError:
        return None
    if proc.returncode != 0:
        return None
    return sorted(
        f for f in proc.stdout.split("\n")
        if f and not f.startswith(EXCLUDED_PREFIXES) and Path(f).name not in EXCLUDED_NAMES
    )


def sha256_file(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def render(root: Path, files: list[str]) -> str:
    """``<sha256>  ./<path>`` lines, ``shasum -c`` compatible."""
    return "".join(f"{sha256_file(root / f)}  ./{f}\n" for f in files)


def check(root: Path, manifest_text: str) -> list[str]:
    """Problems in the manifest: unlisted, missing or changed tracked files."""
    problems: list[str] = []
    listed: dict[str, str] = {}
    for line in manifest_text.splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        listed[rel.removeprefix("./")] = digest
    tracked = tracked_files(root)
    if tracked is None:
        for rel in sorted(listed):
            p = root / rel
            if not p.exists():
                problems.append(f"missing ./{rel}")
            elif sha256_file(p) != listed[rel]:
                problems.append(f"changed ./{rel}")
        return problems
    for rel in sorted(listed):
        p = root / rel
        if rel not in tracked or not p.exists():
            problems.append(f"missing ./{rel}")
        elif sha256_file(p) != listed[rel]:
            problems.append(f"changed ./{rel}")
    for rel in sorted(set(tracked) - set(listed)):
        problems.append(f"unlisted ./{rel}")
    return problems
