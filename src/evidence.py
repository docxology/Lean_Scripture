"""Measured evidence for every number the manuscript states.

The docxology template's Stage 04 rejects manuscript numbers that no project
artifact supports.  This module *measures* the repository: Lean sources, the
kernel gate report, the axiom ledger, the corpus manifest, the citation audit,
the bibliography and the formalization map.  It writes ``data/evidence.json``,
so each number in the paper traces to a computation rather than to prose.
Scriptural and historical constants (verse numbers, dates, letter counts) live
separately in ``data/domain_facts.yaml``, each tied to the Lean declaration that
encodes it.
"""

from __future__ import annotations

import json
import re
from collections import Counter
from pathlib import Path

GATE_RE = re.compile(r"Gate 0 ok: (\d+) registered modules")
AUDIT_RE = re.compile(r"Gates 2.3 ok: (\d+) declarations audited")
LAYER_RE = re.compile(r"\(`(Scripture(?:\.\w+)+),\s*(\d)\)")
THEOREM_RE = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?theorem ", re.M)
EXAMPLE_RE = re.compile(r"^\s*example", re.M)
# Doc and block comments (`/- … -/`, `/-- … -/`, `/-! … -/`) and line comments: prose that
# happens to start a line with "theorem" must not be counted as a declaration.
COMMENT_RE = re.compile(r"/-.*?-/|--[^\n]*", re.S)
LEDGER_ROW_RE = re.compile(r"^\| `[^`]+` \| `[^`]+` \| (.*) \|$", re.M)
AUDIT_ROW_RE = re.compile(r"^\| ([0-9]+)[a-z]? \| .*? \| (VERIFIED|PARTIAL)\b", re.M)


def lean_stats(lean_root: Path) -> dict:
    """Module, line, theorem and example counts, overall and per layer."""
    layers = {m: int(l) for m, l in LAYER_RE.findall(
        (lean_root / "Scripture" / "Audit" / "Layers.lean").read_text(encoding="utf-8"))}
    files = sorted((lean_root / "Scripture").rglob("*.lean")) + [lean_root / "Scripture.lean"]
    per_layer = {str(k): {"modules": 0, "theorems": 0, "examples": 0, "lines": 0} for k in range(5)}
    for mod, layer in layers.items():
        text = (lean_root / (mod.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        code = COMMENT_RE.sub("", text)
        row = per_layer[str(layer)]
        row["modules"] += 1
        row["theorems"] += len(THEOREM_RE.findall(code))
        row["examples"] += len(EXAMPLE_RE.findall(code))
        row["lines"] += len(text.splitlines())
    # Use one measure at both resolutions. Small standalone fixtures have no export.
    summary = lean_root.parent / "data" / "stats" / "summary.json"
    if summary.exists():
        report = json.loads(summary.read_text(encoding="utf-8"))["declarations"]
        for k, row in per_layer.items():
            row["theorems"] = report["by_layer"][k]["theorems"]
        if sum(row["theorems"] for row in per_layer.values()) != report["authored_theorems"]:
            raise ValueError("inconsistent per-layer theorem counts")
    return {
        "registered_modules": len(layers),
        "lean_files": len(files),
        "lean_lines": sum(len(f.read_text(encoding="utf-8").splitlines()) for f in files),
        "theorems": sum(r["theorems"] for r in per_layer.values()),
        "examples": sum(r["examples"] for r in per_layer.values()),
        "per_layer": per_layer,
    }


def gate_stats(build_output: str) -> dict:
    """Numbers reported by the kernel-side gates during ``lake build``."""
    g, a = GATE_RE.search(build_output), AUDIT_RE.search(build_output)
    if not (g and a):
        raise ValueError("gate report not found in build output")
    return {"gate0_registered_modules": int(g.group(1)), "declarations_audited": int(a.group(1))}


def ledger_stats(ledger_md: str) -> dict:
    """Layer-4 ledger entry count and per-axiom usage from ``docs/AXIOM_LEDGER.md``."""
    rows = LEDGER_ROW_RE.findall(ledger_md)
    usage: Counter = Counter()
    for cell in rows:
        if cell.strip() != "(none)":
            usage.update(a.strip() for a in cell.split(","))
    return {"layer4_entries": len(rows), "axiom_usage": dict(sorted(usage.items()))}


def citation_stats(audit_md: str) -> dict:
    """Per-item verdicts: an item (e.g. 19a/19b/19c) is PARTIAL if any of its rows is."""
    rows = AUDIT_ROW_RE.findall(audit_md)
    items: dict[str, set[str]] = {}
    for number, status in rows:
        items.setdefault(number, set()).add(status)
    partial = sum(1 for s in items.values() if "PARTIAL" in s)
    return {
        "items": len(items),
        "verified_items": len(items) - partial,
        "partial_items": partial,
        "rows": len(rows),
        "partial_rows": sum(1 for _, s in rows if s == "PARTIAL"),
    }


def count_lines_matching(text: str, pattern: str) -> int:
    return len(re.findall(pattern, text, re.M))


def shard_stats(index_path: Path) -> dict:
    """Per-shard unit counts of the pinned-upstream corpora (``scripts/corpora.py``)."""
    index = json.loads(Path(index_path).read_text(encoding="utf-8"))
    keep = ("units", "source_units", "duplicate_texts", "nfc_changes", "morph_codes", "apparatus_units")
    return {"distinct_uids": index["distinct_uids"],
            "total_units": index["total_units"], "total_source_units": sum(s["source_units"] for s in index["shards"]),
            "by_shard": {s["name"]: {k: s[k] for k in keep if k in s} for s in index["shards"]}}


def trial_counts(path: Path) -> dict:
    """Count exported experiments, including repeated outcomes in different modes."""
    from stats import load_domain

    from comparison import comparisons
    domain = load_domain(path)
    rows = domain["readings"]
    paired = comparisons(domain)
    counts = {key: sum(len(r[key]) for r in rows) for key in
              ("profiles", "pairs", "stages", "omitRule", "omitSeed", "singleton", "supports", "cuts")}
    counts["readings"] = len(rows)
    counts["comparisons"] = len(paired)
    counts["matched_inputs"] = sum(sum(c["counts"].values()) for c in paired)
    counts["disagreements"] = sum(c["counts"]["leftOnly"] + c["counts"]["rightOnly"] for c in paired)
    counts["separators"] = sum(len(c[d]["only"]) for c in paired for d in ("forward", "backward"))
    counts["closures"] = sum(counts[k] for k in ("profiles", "pairs", "omitRule", "omitSeed", "singleton"))
    return counts


def collect(root: Path, build_output: str) -> dict:
    """All measured facts (deterministic for a given tree and build log)."""
    docs = root / "docs"
    return {
        "lean": lean_stats(root / "lean"),
        "gates": gate_stats(build_output),
        "ledger": ledger_stats((docs / "AXIOM_LEDGER.md").read_text(encoding="utf-8")),
        "citations": citation_stats((docs / "CITATION_AUDIT.md").read_text(encoding="utf-8")),
        "corpus_units": count_lines_matching(
            (root / "data/corpus/MANIFEST.sha256").read_text(encoding="utf-8"), r"^[0-9a-f]{64}  [0-9a-f]{16}  "),
        "bibliography_entries": count_lines_matching(
            (docs / "manuscript/references.bib").read_text(encoding="utf-8"), r"^@\w+\{"),
        "shards": shard_stats(root / "data/corpus/shards/index.json"),
        "trials": trial_counts(root / "data/stats/domain.jsonl"),
        "formalization_map_claims": count_lines_matching(
            (docs / "FORMALIZATION_MAP.md").read_text(encoding="utf-8"), r"^\| L[0-4] \|"),
    }


def render(facts: dict, python: dict | None = None) -> str:
    payload = {"schema": "lean-scripture-evidence-v1", "measured": facts}
    if python is not None:
        payload["python"] = python
    return json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n"


def drift(committed: dict, facts: dict, python: dict | None) -> list[str]:
    """Sections whose committed evidence differs from the freshly measured payload."""
    expected = json.loads(render(facts, python))
    return [key for key in ("schema", "measured", "python") if committed.get(key) != expected.get(key)]


def coverage_percent(coverage_json: dict) -> float:
    """Total branch-aware coverage from a ``coverage json`` report, two decimals."""
    return round(float(coverage_json["totals"]["percent_covered"]), 1)
