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
_IDENT = r"(?:«[^»]*»|[^\W\d][\w']*)"
_IDENT_RE = re.compile(rf"{_IDENT}(?:\.{_IDENT})*")
# Command keywords that can follow ``section`` without a section name.
_NO_SECTION_NAME = frozenset({
    "theorem", "lemma", "def", "abbrev", "example", "instance", "structure", "class",
    "inductive", "axiom", "opaque", "namespace", "section", "end", "open", "variable",
    "universe", "set_option", "attribute", "mutual", "macro", "syntax", "elab",
    "notation", "infix", "prefix", "postfix", "import", "private", "protected",
    "noncomputable", "#check", "#eval", "#print",
})
AXIOM_LINE_RE = re.compile(r"'([^']+)' depends on axioms: \[(.*?)\]")
CLEAN_RE = re.compile(r"'([^']+)' does not depend on any axioms")
# Lean ≤ 4.2x prints ``error:``; Lean 4.35 prints ``error(lean.<code>):``.
ERROR_RE = re.compile(r"\berror(?:\([^)]*\))?:")
# Private declarations print as ``_private.<module>.<n>.<name>``.
_PRIVATE_PREFIX_RE = re.compile(r"^_private\..*?\.\d+\.(.+)$")


@dataclass
class Verdict:
    accepted: bool
    reasons: list[str] = field(default_factory=list)
    axioms: dict[str, list[str]] = field(default_factory=dict)


def _is_ident_char(ch: str) -> bool:
    return ch.isalnum() or ch in "_'!?«»"


def _char_literal_end(source: str, start: int) -> int | None:
    """Index just past a Lean character literal at ``start``, else ``None``."""
    n = len(source)
    j = start + 1
    if j >= n or source[j] in "'\n\r":
        return None
    if source[j] != "\\":
        return j + 2 if j + 1 < n and source[j + 1] == "'" else None
    j += 1
    if j >= n:
        return None
    if source[j] == "u":
        close = source.find("}", j + 1)
        if close < 0:
            return None
        j = close + 1
    elif source[j] == "x":
        j += 3
    else:
        j += 1
    return j + 1 if j < n and source[j] == "'" else None


def _raw_string_end(source: str, start: int) -> int | None:
    """Index just past a Lean raw string (``r"..."`` or ``r#"..."#``), else ``None``."""
    if start > 0 and _is_ident_char(source[start - 1]):
        return None
    j = start + 1
    while j < len(source) and source[j] == "#":
        j += 1
    if j >= len(source) or source[j] != '"':
        return None
    terminator = '"' + "#" * (j - start - 1)
    end = source.find(terminator, j + 1)
    return None if end < 0 else end + len(terminator)


def _code_only(source: str) -> str:
    """Drop comments, char literals and strings, leaving Lean's tokens (as spaces)."""
    out: list[str] = []
    i, n = 0, len(source)
    while i < n:
        if source.startswith("/-", i):
            depth, i = 1, i + 2
            while i < n and depth:
                if source.startswith("/-", i):
                    depth, i = depth + 1, i + 2
                elif source.startswith("-/", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            out.append(" ")
        elif source.startswith("--", i):
            j = source.find("\n", i)
            i = n if j < 0 else j
        elif source[i] == '"':
            i += 1
            while i < n and source[i] != '"':
                i += 2 if source[i] == "\\" else 1
            i += 1
            out.append(" ")
        elif source[i] == "'":
            end = _char_literal_end(source, i)
            if end is None:
                out.append(source[i])
                i += 1
            else:
                i = end
                out.append(" ")
        elif source[i] == "r":
            end = _raw_string_end(source, i)
            if end is None:
                out.append(source[i])
                i += 1
            else:
                i = end
                out.append(" ")
        elif source[i] == "«":
            j = source.find("»", i + 1)
            if j < 0:
                i = n
            else:
                out.append(source[i : j + 1])
                i = j + 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def declared_theorems(source: str) -> list[str]:
    """Fully qualified names of every ``theorem`` declaration in ``source``.

    Scans Lean tokens (comments and strings excluded) while tracking ``namespace``,
    ``section`` and ``end`` blocks.  Every declaration modifier (``private``,
    ``protected``, ``noncomputable``, …) and attribute — single-line or spanning
    lines — is ignored, so no theorem can hide from the kernel audit.
    """
    tokens = _IDENT_RE.findall(_code_only(source))
    scopes: list[tuple[str, str]] = []
    found: list[str] = []
    i = 0
    while i < len(tokens):
        tok = tokens[i]
        nxt = tokens[i + 1] if i + 1 < len(tokens) else ""
        if tok == "namespace" and nxt:
            scopes.append(("namespace", nxt))
            i += 2
        elif tok == "section":
            if nxt and nxt not in _NO_SECTION_NAME:
                scopes.append(("section", nxt))
                i += 2
            else:
                scopes.append(("section", ""))
                i += 1
        elif tok == "end":
            if nxt and any(name == nxt for _, name in scopes):
                while scopes and scopes.pop()[1] != nxt:
                    pass
                i += 2
            else:
                if scopes:
                    scopes.pop()
                i += 1
        elif tok == "theorem" and nxt:
            prefix = ".".join(name for kind, name in scopes if kind == "namespace")
            found.append(f"{prefix}.{nxt}" if prefix else nxt)
            i += 2
        else:
            i += 1
    return found


def with_audit(source: str, theorems: list[str]) -> str:
    """Append ``#print axioms`` for every declared theorem."""
    lines = [source.rstrip(), ""] + [f"#print axioms {t}" for t in theorems]
    return "\n".join(lines) + "\n"


def public_name(name: str) -> str:
    """Strip Lean's private-declaration prefix: ``_private.<module>.<n>.<name>``."""
    match = _PRIVATE_PREFIX_RE.match(name)
    return match.group(1) if match else name


def parse_axioms(output: str) -> dict[str, list[str]]:
    """Parse ``#print axioms`` messages, normalising private declaration names."""
    found: dict[str, list[str]] = {}
    for name, axs in AXIOM_LINE_RE.findall(output):
        found[public_name(name)] = [a.strip() for a in axs.split(",") if a.strip()]
    for name in CLEAN_RE.findall(output):
        found[public_name(name)] = []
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
