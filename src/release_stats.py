"""Measure the library's growth at each release tag.

Every count is read from the repository at the tag itself, with git plumbing
only: the module registry in ``lean/Scripture/Audit/Layers.lean``, authored
``theorem`` declarations under ``lean/Scripture``, test functions under
``tests/`` and the figure registry in ``src/figures.py``.  The result is
committed to ``data/stats/releases.json`` and drawn by ``fig:release-ladder``.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TARGET = ROOT / "data" / "stats" / "releases.json"

# The release ladder starts with the zero-sorry release; earlier tags predate
# the metrics the figure compares.
FIRST_RELEASE = (0, 2, 3)

_VERSION_RE = re.compile(r"\d+(?:\.\d+)*")


def version_key(tag: str) -> tuple[int, ...]:
    """The numeric tuple of a tag such as ``v0.2.10``, for semantic ordering."""
    match = _VERSION_RE.search(tag)
    return tuple(int(part) for part in match.group().split(".")) if match else ()


def build_report(measurements: list[dict]) -> dict:
    """Sort measurements by release version and wrap them in the committed schema."""
    releases = sorted((dict(m) for m in measurements),
                      key=lambda m: (version_key(str(m["tag"])), str(m["tag"])))
    return {"schema": 1, "releases": releases}


def render(report: dict) -> str:
    """The exact file content ``data/stats/releases.json`` carries."""
    return json.dumps(report, indent=1, sort_keys=True) + "\n"


def is_stale(committed: str | None, report: dict) -> bool:
    """True when the committed content is missing or differs from ``report``."""
    return committed != render(report)


def _git(root: Path, *args: str) -> str:
    return subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,
                          check=True).stdout


def _tag_date(root: Path, tag: str) -> str:
    """The tag's own date, falling back to the commit date for lightweight tags."""
    for field in ("taggerdate", "creatordate"):
        date = _git(root, "for-each-ref", f"refs/tags/{tag}",
                    f"--format=%({field}:short)").strip()
        if date:
            return date
    return ""


def _count_show(root: Path, tag: str, path: str, needle: str) -> int:
    """Lines containing ``needle`` in a blob at ``tag``; a missing path counts as zero."""
    try:
        text = _git(root, "show", f"{tag}:{path}")
    except subprocess.CalledProcessError:
        return 0
    return sum(1 for line in text.splitlines() if needle in line)


def _count_occurrences(root: Path, tag: str, path: str, needle: str) -> int:
    """Occurrences of ``needle`` in a blob at ``tag``; a missing path counts as zero."""
    try:
        text = _git(root, "show", f"{tag}:{path}")
    except subprocess.CalledProcessError:
        return 0
    return text.count(needle)


def _sum_grep(root: Path, tag: str, pattern: str, path: str) -> int:
    """Total ``git grep -c`` counts for ``pattern`` under ``path`` at ``tag``."""
    try:
        output = _git(root, "grep", "-c", "-E", pattern, tag, "--", path)
    except subprocess.CalledProcessError:
        return 0
    total = 0
    for line in output.splitlines():
        _, sep, count = line.rpartition(":")
        if sep and count.isdigit():
            total += int(count)
    return total


def release_tags(root: Path) -> list[str]:
    """Release tags reachable from ``HEAD``, in version order, leaving out any tag on ``HEAD`` itself.

    A release tag is created on the commit that already carries this report, so the
    report measures the releases before it; leaving out the tag at ``HEAD`` keeps
    ``--check`` valid both before and after that commit is tagged.
    """
    head = _git(root, "rev-parse", "HEAD").strip()
    tags = []
    for line in _git(root, "tag", "--list", "v*", "--merged", "HEAD",
                     "--sort=version:refname").splitlines():
        tag = line.strip()
        if tag and _git(root, "rev-parse", f"{tag}^{{commit}}").strip() != head:
            tags.append(tag)
    return tags


def measure(root: Path) -> list[dict]:
    """Measure every release tag from ``FIRST_RELEASE`` onwards in ``root``."""
    releases = []
    for tag in release_tags(root):
        if version_key(tag) < FIRST_RELEASE:
            continue
        releases.append({
            "tag": tag,
            "date": _tag_date(root, tag),
            "modules": _count_show(root, tag, "lean/Scripture/Audit/Layers.lean", "(`Scripture."),
            "theorems": _sum_grep(root, tag, r"^theorem ", "lean/Scripture"),
            "tests": _sum_grep(root, tag, r"^def test_", "tests/"),
            "figures": _count_occurrences(root, tag, "src/figures.py", '("fig:'),
        })
    return releases


def main(argv: list[str] | None = None) -> int:
    """Write the report, or with ``--check`` fail when the committed file is stale."""
    parser = argparse.ArgumentParser(
        description="Regenerate the release statistics report from Git tags.",
        allow_abbrev=False,
    )
    parser.add_argument(
        "--check", action="store_true", help="fail if the existing report is stale"
    )
    args = parser.parse_args(argv)

    report = build_report(measure(ROOT))
    if args.check:
        committed = TARGET.read_text(encoding="utf-8") if TARGET.exists() else None
        if is_stale(committed, report):
            print("release statistics stale: run scripts/release_stats.py")
            return 1
        print("release statistics up to date")
        return 0
    TARGET.parent.mkdir(parents=True, exist_ok=True)
    TARGET.write_text(render(report), encoding="utf-8")
    print(f"wrote {TARGET.relative_to(ROOT)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
