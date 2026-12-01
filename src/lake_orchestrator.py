"""Resolve the embedded Lean tree and run Lake (build, executables, single files)."""

from __future__ import annotations

import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path

MISSING_LAKE = 127


def project_root() -> Path:
    """Repository root (parent of ``src/``)."""
    return Path(__file__).resolve().parent.parent


def lean_dir(root: Path | None = None) -> Path:
    """Return ``<root>/lean`` (the Lake package directory)."""
    return (root if root is not None else project_root()) / "lean"


def lake_path() -> str | None:
    """Absolute path of ``lake`` on ``PATH``, if any."""
    return shutil.which("lake")


@dataclass(frozen=True)
class LakeResult:
    """Exit code and combined output of a Lake invocation."""

    returncode: int
    output: str

    @property
    def ok(self) -> bool:
        return self.returncode == 0


def run_lake(args: list[str], root: Path | None = None, timeout: float | None = None) -> LakeResult:
    """Run ``lake <args>`` inside the Lean package; ``127`` when Lake is missing."""
    lake = lake_path()
    if lake is None:
        return LakeResult(MISSING_LAKE, "lake not found on PATH")
    proc = subprocess.run(
        [lake, *args],
        cwd=lean_dir(root),
        capture_output=True,
        text=True,
        check=False,
        timeout=timeout,
    )
    return LakeResult(proc.returncode, proc.stdout + proc.stderr)


def run_lake_build(root: Path | None = None) -> int:
    """Run ``lake build`` (which also executes the kernel-side audit gates)."""
    result = run_lake(["build"], root)
    print(result.output, end="")
    return result.returncode


def check_file(path: Path, root: Path | None = None, timeout: float | None = 600) -> LakeResult:
    """Elaborate a single Lean file against the built package (``lake env lean``)."""
    return run_lake(["env", "lean", str(Path(path).resolve())], root, timeout=timeout)
