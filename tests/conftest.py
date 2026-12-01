"""Pytest configuration: put ``src/`` on the path; expose repository paths."""

from __future__ import annotations

import shutil
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parent.parent
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

requires_lake = pytest.mark.skipif(shutil.which("lake") is None, reason="Lake not on PATH")


@pytest.fixture(scope="session")
def root() -> Path:
    return ROOT


@pytest.fixture(scope="session")
def built(root: Path) -> Path:
    """Ensure the Lake package is built once per session (skips without Lake)."""
    if shutil.which("lake") is None:
        pytest.skip("Lake not on PATH")
    from lake_orchestrator import run_lake

    result = run_lake(["build"], root)
    assert result.ok, result.output[-4000:]
    return root
