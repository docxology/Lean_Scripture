"""Gate 4 revision loops — the reusable logic.

The blind single-shot run (``data/gate4/llm/``) gives every proposal exactly one
verdict and no chance to repair it.  A *revision loop* lets the proposer resubmit
corrected candidates over successive ``round<N>`` directories until the kernel
accepts them.  ``scripts/gate4_loop.py`` is the CLI that runs such a loop; the
kernel judgment is delegated to :mod:`gate4_log`, so a loop verdict means exactly
what a single-shot verdict means.

Everything here is pure or filesystem-only (no Lake), so it is unit-testable
directly; ``run_loop`` — which elaborates candidates through Lake — lives in the
CLI rather than here.
"""

from __future__ import annotations

import json
from pathlib import Path

import gate4_log as g4

SCHEMA = "lean-scripture-gate4-loop-v1"



def checked_rounds(loop_dir: Path) -> list[Path]:
    """Reject gaps and aliases before attributing submissions to a round."""
    dirs = round_dirs(loop_dir)
    for index, directory in enumerate(dirs, 1):
        if directory.name != f"round{index}":
            raise ValueError(f"expected round{index}, got {directory.name}")
    return dirs


def round_dirs(loop_dir: Path) -> list[Path]:
    """The ``round<N>`` directories under ``loop_dir``, in numeric order."""
    if not loop_dir.is_dir():
        return []

    def num(d: Path) -> int:
        tail = d.name.removeprefix("round")
        return int(tail) if tail.isdigit() else 1 << 30

    return sorted((d for d in loop_dir.iterdir() if d.is_dir() and d.name.startswith("round")), key=num)


def stable_record(rec: dict) -> dict:
    """A loop record without volatile fields, tagged with the round it was proposed in."""
    tagged = dict(g4.stable(rec))
    tagged["round"] = rec["round"]
    return tagged


def convergence(records: list[dict]) -> dict:
    """Per-proposal verdict trajectory; converged means accepted and staying accepted."""
    trajectories: dict[str, list[tuple[int, str]]] = {}
    for rec in records:
        trajectories.setdefault(rec["id"], []).append((rec["round"], rec["verdict"]))
    per_candidate = {}
    for cid in sorted(trajectories):
        traj = sorted(trajectories[cid])
        if len({r for r, _ in traj}) != len(traj):
            raise ValueError(f"duplicate round for {cid}")
        accepted_at = None
        for r, verdict in reversed(traj):
            if verdict != "accepted":
                break
            accepted_at = r
        per_candidate[cid] = {
            "trajectory": [f"R{r}:{v}" for r, v in traj],
            "accepted_at_round": accepted_at,
            "converged": traj[-1][1] == "accepted",
        }
    all_converged = bool(per_candidate) and all(c["converged"] for c in per_candidate.values())
    return {"per_candidate": per_candidate, "all_converged": all_converged}


def summarize_loop(records: list[dict]) -> dict:
    """Deterministic aggregate (no timing, no commit)."""
    rounds = []
    for n in sorted({r["round"] for r in records}):
        rr = [r for r in records if r["round"] == n]
        rounds.append({
            "round": n,
            "candidates": len(rr),
            "accepted": sum(1 for r in rr if r["verdict"] == "accepted"),
            "rejected": sum(1 for r in rr if r["verdict"] == "rejected"),
        })
    return {"schema": SCHEMA, "rounds": rounds, "convergence": convergence(records), "records": len(records)}


def write_loop(records: list[dict], loop_dir: Path) -> None:
    loop_dir.mkdir(parents=True, exist_ok=True)
    summary = summarize_loop(records)
    lines = [json.dumps(stable_record(r), ensure_ascii=False, sort_keys=True) for r in records]
    (loop_dir / "log.jsonl").write_text("\n".join(lines) + "\n", encoding="utf-8")
    (loop_dir / "summary.json").write_text(
        json.dumps(summary, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        encoding="utf-8")


def read_loop_log(loop_dir: Path) -> list[dict]:
    path = loop_dir / "log.jsonl"
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line]


def loop_drift(stored: list[dict], fresh: list[dict]) -> list[str]:
    """Differences between a stored loop log and a fresh run, keyed by (round, id)."""
    def key(r: dict) -> tuple:
        return (r["round"], r["id"])

    s = {key(r): stable_record(r) for r in stored}
    f = {key(r): stable_record(r) for r in fresh}
    if len(s) != len(stored) or len(f) != len(fresh):
        return ["duplicate (round, id) in loop log"]
    problems: list[str] = []
    for k in sorted(set(s) | set(f), key=lambda x: (x[0], str(x[1]))):
        if k not in f:
            problems.append(f"round {k[0]} {k[1]}: disappeared from a fresh run")
        elif k not in s:
            problems.append(f"round {k[0]} {k[1]}: new in a fresh run")
        else:
            for field in sorted(s[k].keys() | f[k].keys()):
                if field not in s[k] or field not in f[k] or s[k][field] != f[k][field]:
                    problems.append(f"round {k[0]} {k[1]}: {field} drifted")
    return problems