"""Source manifest rendering and verification."""

from __future__ import annotations

import subprocess
from pathlib import Path

import manifest as mf


def _repo(tmp_path: Path) -> Path:
    tmp_path.mkdir(parents=True, exist_ok=True)
    subprocess.run(["git", "init", "-q"], cwd=tmp_path, check=True)
    (tmp_path / "a.txt").write_text("alpha\n", encoding="utf-8")
    (tmp_path / "lean" / ".lake").mkdir(parents=True)
    (tmp_path / "lean" / ".lake" / "x").write_text("cache\n", encoding="utf-8")
    (tmp_path / "MANIFEST_SHA256.txt").write_text("", encoding="utf-8")
    subprocess.run(["git", "add", "-A", "-f"], cwd=tmp_path, check=True)
    return tmp_path


def test_render_and_check(tmp_path: Path) -> None:
    root = _repo(tmp_path)
    files = mf.tracked_files(root)
    assert files == ["a.txt"]
    text = mf.render(root, files)
    assert text.endswith("  ./a.txt\n")
    assert mf.check(root, text + "\n") == []
    (root / "a.txt").write_text("changed\n", encoding="utf-8")
    assert mf.check(root, text) == ["changed ./a.txt"]
    (root / "a.txt").unlink()
    assert mf.check(root, text) == ["missing ./a.txt"]


def test_check_detects_added_file(tmp_path: Path) -> None:
    root = _repo(tmp_path)
    text = mf.render(root, mf.tracked_files(root))
    (root / "b.txt").write_text("beta\n", encoding="utf-8")
    subprocess.run(["git", "add", "b.txt"], cwd=root, check=True)
    assert mf.check(root, text) == ["unlisted ./b.txt"]
    assert mf.check(root, mf.render(root, mf.tracked_files(root))) == []


def test_check_ignores_untracked_files(tmp_path: Path) -> None:
    root = _repo(tmp_path)
    text = mf.render(root, mf.tracked_files(root))
    (root / "scratch.txt").write_text("not tracked\n", encoding="utf-8")
    assert mf.check(root, text) == []


def test_check_without_git_metadata(tmp_path: Path) -> None:
    repo = _repo(tmp_path / "repo")
    files = mf.tracked_files(repo)
    assert files == ["a.txt"]
    text = mf.render(repo, files)
    archive = tmp_path / "archive"
    archive.mkdir()
    (archive / "a.txt").write_text("alpha\n", encoding="utf-8")
    assert mf.tracked_files(archive) is None
    assert mf.check(archive, text) == []
    (archive / "a.txt").write_text("changed\n", encoding="utf-8")
    assert mf.check(archive, text) == ["changed ./a.txt"]
    (archive / "a.txt").unlink()
    assert mf.check(archive, text) == ["missing ./a.txt"]
