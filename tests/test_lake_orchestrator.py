"""Lake orchestration: path resolution, missing-Lake branches, real build."""

from __future__ import annotations

import importlib
import os
import subprocess
import sys
from pathlib import Path

import lake_orchestrator as lo
from tests.conftest import requires_lake


def test_paths(root: Path) -> None:
    assert lo.project_root() == root
    d = lo.lean_dir(root)
    assert (d / "lakefile.lean").is_file() and (d / "lean-toolchain").is_file()
    assert lo.lean_dir() == d


def test_missing_lake_subprocess(root: Path) -> None:
    script = (
        "import os, sys\n"
        f"sys.path.insert(0, {str(root / 'src')!r})\n"
        "os.environ['PATH'] = ''\n"
        "from lake_orchestrator import run_lake_build\n"
        "sys.exit(run_lake_build())\n"
    )
    proc = subprocess.run([sys.executable, "-c", script], check=False, capture_output=True)
    assert proc.returncode == lo.MISSING_LAKE


def test_missing_lake_in_process(root: Path) -> None:
    old = os.environ.get("PATH", "")
    try:
        os.environ["PATH"] = ""
        importlib.reload(lo)
        assert lo.lake_path() is None
        r = lo.check_file(root / "lean" / "Scripture.lean", root)
        assert r.returncode == lo.MISSING_LAKE and not r.ok
        assert lo.run_lake_build(root) == lo.MISSING_LAKE
    finally:
        os.environ["PATH"] = old
        importlib.reload(lo)


@requires_lake
def test_real_build_runs_gates(built: Path) -> None:
    r = lo.run_lake(["build", "Scripture.Audit.Check"], built)
    assert r.ok
    assert lo.run_lake_build(built) == 0


@requires_lake
def test_lookup_exe_cross_validates_sha256(built: Path) -> None:
    """The pure-Lean SHA-256 re-derives every uid written by the Python ingester."""
    r = lo.run_lake(["exe", "scripture-lookup", "verify", str(built / "data/corpus/sample.bin")], built)
    assert r.ok and "17 units verified" in r.output


@requires_lake
def test_lookup_get_returns_text(built: Path) -> None:
    line = (built / "data/corpus/MANIFEST.sha256").read_text(encoding="utf-8").splitlines()[2]
    uid = line.split()[1]
    r = lo.run_lake(["exe", "scripture-lookup", "get", str(built / "data/corpus/sample.bin"), "0x" + uid], built)
    assert r.ok and r.output.strip()
