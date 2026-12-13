"""Release statistics: report ordering, schema and drift comparison."""

from __future__ import annotations

from src.release_stats import build_report, is_stale, render


def _measurement(tag: str, **counts: int) -> dict:
    row = {"tag": tag, "date": "2026-12-09", "modules": 113, "theorems": 1400,
           "tests": 200, "figures": 30}
    row.update(counts)
    return row


def test_build_report_sorts_by_semantic_version() -> None:
    report = build_report([
        _measurement("v0.2.10", figures=34),
        _measurement("v0.2.3", figures=31),
        _measurement("v0.2.9", figures=33),
    ])
    assert report["schema"] == 1
    assert [r["tag"] for r in report["releases"]] == ["v0.2.3", "v0.2.9", "v0.2.10"]


def test_build_report_preserves_measurement_fields() -> None:
    measurement = _measurement("v0.2.3", modules=113, theorems=1436, tests=200, figures=31)
    report = build_report([measurement])
    assert report["releases"] == [measurement]
    assert set(report["releases"][0]) == {"tag", "date", "modules", "theorems", "tests", "figures"}


def test_check_comparison_detects_stale_content() -> None:
    measurements = [_measurement("v0.2.4", figures=31), _measurement("v0.2.3", figures=31)]
    report = build_report(measurements)
    committed = render(report)
    assert committed == render(build_report(measurements))
    assert not is_stale(committed, report)
    assert is_stale(None, report)
    assert is_stale(committed + "\n", report)
    measurements[0]["theorems"] += 1
    assert committed != render(build_report(measurements))
    assert is_stale(committed, build_report(measurements))


def _git(repo, *args: str) -> str:
    import subprocess
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True, check=True,
                          stdin=subprocess.DEVNULL).stdout


def _commit(repo, name: str) -> None:
    (repo / name).write_text(name, encoding="utf-8")
    _git(repo, "add", name)
    _git(repo, "commit", "-q", "-m", name)


def test_release_tags_skip_head_and_unmerged_tags(tmp_path, monkeypatch) -> None:
    """Tags across minor versions are measured; a tag on HEAD and a tag off HEAD's history are not."""
    from src.release_stats import release_tags

    monkeypatch.setenv("GIT_CEILING_DIRECTORIES", str(tmp_path))  # never climb into an enclosing repository
    # A hermetic identity: CI runners have none, and an annotated tag needs a tagger.
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", "/dev/null")
    monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    for role in ("AUTHOR", "COMMITTER"):
        monkeypatch.setenv(f"GIT_{role}_NAME", "t")
        monkeypatch.setenv(f"GIT_{role}_EMAIL", "t@example.org")
    repo = tmp_path / "repo"
    repo.mkdir()
    _git(repo, "init", "-q", "-b", "main")
    _commit(repo, "a")
    _git(repo, "tag", "v0.2.9")
    _commit(repo, "b")
    _git(repo, "tag", "v0.2.10")
    _git(repo, "checkout", "-q", "-b", "side")
    _commit(repo, "side")
    _git(repo, "tag", "v0.9.0")
    _git(repo, "checkout", "-q", "main")
    _commit(repo, "c")
    _git(repo, "tag", "-a", "v0.3.0", "-m", "release")
    assert release_tags(repo) == ["v0.2.9", "v0.2.10"]
    _commit(repo, "d")
    assert release_tags(repo) == ["v0.2.9", "v0.2.10", "v0.3.0"]
