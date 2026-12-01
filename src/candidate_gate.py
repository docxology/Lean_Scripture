"""Gate 4 — kernel-anchored acceptance of machine-proposed formalizations.

An LLM (or a person) may *propose* a Lean formalization of a commentary,
a legal derivation or a debate.  Acceptance is decided only by the kernel:
the candidate must elaborate against the built package, and every theorem it
declares must depend on no axiom beyond Lean's standard three plus an explicit
allowance.  ``sorry`` is always rejected.
"""

from __future__ import annotations

import re
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from lake_orchestrator import MISSING_LAKE, check_file

STANDARD = frozenset({"propext", "Quot.sound", "Classical.choice"})
THEOREM_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+)?theorem\s+([^\s(:{\[]+)", re.M)
NAMESPACE_RE = re.compile(r"^\s*namespace\s+(\S+)", re.M)
AXIOM_LINE_RE = re.compile(r"'([^']+)' depends on axioms: \[(.*?)\]")
CLEAN_RE = re.compile(r"'([^']+)' does not depend on any axioms")
# Lean ≤ 4.2x prints ``error:``; Lean 4.35 prints ``error(lean.<code>):``.
ERROR_RE = re.compile(r"\berror(?:\([^)]*\))?:")


@dataclass
class Verdict:
    accepted: bool
    reasons: list[str] = field(default_factory=list)
    axioms: dict[str, list[str]] = field(default_factory=dict)


def declared_theorems(source: str) -> list[str]:
    """Fully qualified names of ``theorem`` declarations (single top-level namespace)."""
    ns = NAMESPACE_RE.search(source)
    prefix = ns.group(1) + "." if ns else ""
    return [prefix + n for n in THEOREM_RE.findall(source)]


def with_audit(source: str, theorems: list[str]) -> str:
    """Append ``#print axioms`` for every declared theorem."""
    lines = [source.rstrip(), ""] + [f"#print axioms {t}" for t in theorems]
    return "\n".join(lines) + "\n"


def parse_axioms(output: str) -> dict[str, list[str]]:
    """Parse ``#print axioms`` messages."""
    found: dict[str, list[str]] = {}
    for name, axs in AXIOM_LINE_RE.findall(output):
        found[name] = [a.strip() for a in axs.split(",") if a.strip()]
    for name in CLEAN_RE.findall(output):
        found[name] = []
    return found


def judge(output: str, returncode: int, theorems: list[str], allowed: frozenset[str]) -> Verdict:
    """Decide acceptance from Lake's output (pure; unit-testable without Lean)."""
    v = Verdict(accepted=True)
    if returncode == MISSING_LAKE:
        return Verdict(False, ["lake not available: the kernel is the only judge"])
    if not theorems:
        v.accepted = False
        v.reasons.append("candidate declares no theorem")
    if returncode != 0 or ERROR_RE.search(output):
        v.accepted = False
        v.reasons.append("candidate does not elaborate")
    v.axioms = parse_axioms(output)
    for t in theorems:
        axs = v.axioms.get(t)
        if axs is None:
            if v.accepted:
                v.accepted = False
                v.reasons.append(f"no axiom report for {t}")
            continue
        if "sorryAx" in axs:
            v.accepted = False
            v.reasons.append(f"{t} uses sorry")
        extra = sorted(set(axs) - STANDARD - allowed - {"sorryAx"})
        if extra:
            v.accepted = False
            v.reasons.append(f"{t} depends on unregistered axioms {extra}")
    return v


def check_candidate(path: Path, allowed: frozenset[str] = frozenset(), root: Path | None = None) -> Verdict:
    """Elaborate a candidate file with an appended axiom audit and judge it."""
    source = Path(path).read_text(encoding="utf-8")
    theorems = declared_theorems(source)
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "Candidate.lean"
        probe.write_text(with_audit(source, theorems), encoding="utf-8")
        result = check_file(probe, root)
    return judge(result.output, result.returncode, theorems, allowed)
