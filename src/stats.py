"""Statistics over the formalization and over the formal domain objects.

Inputs are printed by Lean itself:

* ``lake env lean Reports/Stats.lean`` → one JSON object per declaration of every
  registered module (kind, axioms, sharing-aware term sizes, references);
* ``lake env lean Reports/Export.lean`` → domain data obtained by *evaluating* the
  definitions the theorems are about (psalm map, hexagrams, sandhi junctions, an
  argumentation census, syādvāda pairs, a logic-validity profile, isnād chains).

Outputs (committed, drift-checked in CI):

* ``data/stats/declarations.jsonl`` — authored declarations only (one per line);
* ``data/stats/domain.jsonl`` — one line per export section;
* ``data/stats/summary.json`` — the aggregates the manuscript reports.

Only ``summary.json`` is a ``.json`` file, so only aggregates enter the Template's
evidence registry; the raw tables stay out of it by design.
"""

from __future__ import annotations

import json
import math
from collections import Counter, defaultdict
from pathlib import Path

from lake_orchestrator import LakeResult, check_file, lean_dir

STANDARD = ("propext", "Quot.sound", "Classical.choice")
PROFILES = (
    "no axioms",
    "propext only",
    "Quot.sound with or without propext",
    "uses Classical.choice",
    "registered premise",
    "tracked sorry",
)
LAYERS = (0, 1, 2, 3, 4)


class StatsError(ValueError):
    """Raised when a Lean report block is missing or malformed."""


def block(output: str, begin: str, end: str) -> list[str]:
    """Lines strictly between two marker lines (markers may carry a message prefix)."""
    lines = output.splitlines()
    try:
        i = next(k for k, l in enumerate(lines) if l.rstrip().endswith(begin))
        j = next(k for k, l in enumerate(lines) if l.strip() == end and k > i)
    except StopIteration as exc:
        raise StatsError(f"markers {begin}/{end} not found") from exc
    return [l for l in lines[i + 1 : j] if l.strip()]


def parse_declarations(output: str) -> list[dict]:
    return [json.loads(l) for l in block(output, "STATS-BEGIN", "STATS-END")]


def parse_export(output: str) -> dict:
    rows = block(output, "EXPORT-BEGIN", "EXPORT-END")
    if len(rows) != 1:
        raise StatsError("export block must be a single JSON line")
    return json.loads(rows[0])


def axiom_profile(axioms: list[str]) -> str:
    """Coarse profile of an axiom set (ordered by strength of commitment)."""
    s = set(axioms)
    if "sorryAx" in s:
        return "tracked sorry"
    if s - set(STANDARD):
        return "registered premise"
    if "Classical.choice" in s:
        return "uses Classical.choice"
    if "Quot.sound" in s:
        return "Quot.sound with or without propext"
    if "propext" in s:
        return "propext only"
    return "no axioms"


def quantiles(xs: list[float]) -> dict:
    """Median, quartiles (linear interpolation), min, max, n."""
    if not xs:
        return {"n": 0}
    ys = sorted(xs)

    def q(p: float) -> float:
        pos = (len(ys) - 1) * p
        lo, hi = math.floor(pos), math.ceil(pos)
        return ys[lo] + (ys[hi] - ys[lo]) * (pos - lo)

    return {"n": len(ys), "min": ys[0], "q1": q(0.25), "median": q(0.5), "q3": q(0.75), "max": ys[-1]}


def ranks(xs: list[float]) -> list[float]:
    """Average ranks (1-based) with ties."""
    order = sorted(range(len(xs)), key=lambda i: xs[i])
    r = [0.0] * len(xs)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and xs[order[j + 1]] == xs[order[i]]:
            j += 1
        for k in range(i, j + 1):
            r[order[k]] = (i + j) / 2 + 1
        i = j + 1
    return r


def spearman(xs: list[float], ys: list[float]) -> float:
    """Spearman's rank correlation (Pearson on average ranks)."""
    if len(xs) != len(ys) or len(xs) < 2:
        raise StatsError("spearman needs two equal-length samples of size >= 2")
    rx, ry = ranks(xs), ranks(ys)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    cov = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    vx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    vy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return cov / (vx * vy) if vx and vy else 0.0


def r3(x: float) -> float:
    return round(x, 3)


def summarize_declarations(decls: list[dict]) -> dict:
    authored = [d for d in decls if not d["generated"]]
    theorems = [d for d in authored if d["kind"] == "theorem"]
    by_layer: dict[str, dict] = {}
    for layer in LAYERS:
        lt = [d for d in theorems if d["layer"] == layer]
        la = [d for d in authored if d["layer"] == layer]
        prof = Counter(axiom_profile(d["axioms"]) for d in lt)
        by_layer[str(layer)] = {
            "declarations": sum(1 for d in decls if d["layer"] == layer),
            "authored": len(la),
            "theorems": len(lt),
            "definitions": sum(1 for d in la if d["kind"] == "def"),
            "types": sum(1 for d in la if d["kind"] in ("inductive", "structure")),
            "axiom_profile": {p: prof.get(p, 0) for p in PROFILES},
            "axiom_free_percent": round(100 * prof.get("no axioms", 0) / len(lt), 1) if lt else 0.0,
            "proof_size": quantiles([d["value_size"] for d in lt]),
            "statement_size": quantiles([d["type_size"] for d in lt]),
        }
    sizes_v = [d["value_size"] for d in theorems]
    sizes_t = [d["type_size"] for d in theorems]
    largest = sorted(theorems, key=lambda d: -d["value_size"])[:5]
    overall_prof = Counter(axiom_profile(d["axioms"]) for d in theorems)
    return {
        "declarations": len(decls),
        "generated": len(decls) - len(authored),
        "authored": len(authored),
        "authored_theorems": len(theorems),
        "kinds": dict(sorted(Counter(d["kind"] for d in authored).items())),
        "axiom_profile": {p: overall_prof.get(p, 0) for p in PROFILES},
        "axiom_profile_percent": {p: round(100 * overall_prof.get(p, 0) / len(theorems), 1)
                                  for p in PROFILES} if theorems else {},
        "axiom_free_theorems": overall_prof.get("no axioms", 0),
        "by_layer": by_layer,
        "proof_size": quantiles(sizes_v),
        "statement_size": quantiles(sizes_t),
        "spearman_statement_vs_proof": r3(spearman(sizes_t, sizes_v)),
        "largest_proofs": [{"name": d["name"], "layer": d["layer"], "value_size": d["value_size"]}
                           for d in largest],
    }


MONTHS = {3: "March", 4: "April"}


def _easter_summary(rows: list[dict]) -> dict:
    """Gregorian Easter dates over the exported range (Christian.Computus)."""
    if not rows:
        return {}
    dates = Counter((r["month"], r["day"]) for r in rows)
    (m, d), n = max(dates.items(), key=lambda kv: (kv[1], -kv[0][0], -kv[0][1]))
    lo, hi = min(dates), max(dates)
    return {"years": len(rows), "first_year": rows[0]["year"], "last_year": rows[-1]["year"],
            "distinct_dates": len(dates), "earliest": f"{lo[1]} {MONTHS[lo[0]]}",
            "latest": f"{hi[1]} {MONTHS[hi[0]]}", "most_frequent": f"{d} {MONTHS[m]}", "most_frequent_count": n}


WEEKDAYS = ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"]


def _hebrew_summary(rows: list[dict]) -> dict:
    """Weekday of Rosh Hashanah and year length over the exported years (Judaic.Calendar)."""
    if not rows:
        return {}
    kinds = Counter((r["weekday"], r["length"]) for r in rows)
    return {"years": len(rows), "first_am": rows[0]["am"], "last_am": rows[-1]["am"],
            "year_types": len(kinds), "leap_years": sum(r["length"] > 380 for r in rows),
            "weekdays": sorted({WEEKDAYS[w] for w, _ in kinds}, key=WEEKDAYS.index),
            "lengths": sorted({l for _, l in kinds}),
            "by_type": {f"{WEEKDAYS[w]}-{l}": c for (w, l), c in sorted(kinds.items())}}


def summarize_domain(dom: dict) -> dict:
    psalms = dom["psalms"]
    refused = [p["mt"] for p in psalms if p["lxx"] is None]
    shifts = Counter((p["lxx"] - p["mt"]) for p in psalms if p["lxx"] is not None)
    basins = Counter(h["nuclear2"] for h in dom["yijing"])
    sandhi = Counter(j["sutra"] for j in dom["sandhi"])
    drops = Counter(j["drop"] for j in dom["sandhi"])
    census = defaultdict(Counter)
    cf2 = defaultdict(Counter)
    for r in dom["af_census"]:
        census["acyclic" if r["acyclic"] else "cyclic"][r["stable"]] += 1
        cf2["acyclic" if r["acyclic"] else "cyclic"][r["cf2"]] += 1
    groups: dict[tuple[str, str], set[str]] = defaultdict(set)
    for r in dom["syadvada"]:
        groups[(r["p"], r["q"])].add(r["conj"])
    valid = {logic: sum(1 for r in dom["logic_profile"] if r[logic])
             for logic in ("CL", "K3", "LP", "FDE", "FDEe")}
    return {
        "psalms": {"total": len(psalms), "aligned": len(psalms) - len(refused),
                   "refused": refused, "offsets": {str(k): v for k, v in sorted(shifts.items())}},
        "yijing": {"hexagrams": len(dom["yijing"]),
                   "basin_sizes": {str(k): v for k, v in sorted(basins.items())},
                   "fixed_points": sorted(h["hex"] for h in dom["yijing"] if h["nuclear"] == h["hex"]),
                   "reversal_symmetric": sum(1 for h in dom["yijing"] if h["reverse"] == h["hex"])},
        "sandhi": {"junctions": len(dom["sandhi"]),
                   "by_sutra": dict(sorted(sandhi.items())),
                   "weight_drop": {str(k): v for k, v in sorted(drops.items())}},
        "af_census": {"frameworks": len(dom["af_census"]),
                      "acyclic": sum(census["acyclic"].values()),
                      "cyclic": sum(census["cyclic"].values()),
                      "stable_counts": {k: {str(n): c for n, c in sorted(v.items())}
                                        for k, v in sorted(census.items())},
                      "cf2_counts": {k: {str(n): c for n, c in sorted(v.items())}
                                     for k, v in sorted(cf2.items())},
                      "no_stable": sum(1 for r in dom["af_census"] if r["stable"] == 0),
                      "no_cf2": sum(1 for r in dom["af_census"] if r["cf2"] == 0),
                      "cf2_exceeds_stable": sum(1 for r in dom["af_census"] if r["cf2"] > r["stable"])},
        "syadvada": {"pairs": len(dom["syadvada"]), "component_classes": len(groups),
                     "non_compositional_classes": sum(1 for v in groups.values() if len(v) > 1),
                     "max_outcomes": max(len(v) for v in groups.values())},
        "logic_profile": {"laws": len(dom["logic_profile"]), "valid_per_logic": valid},
        "isnad": {"chains": len(dom["isnad"]),
                  "distinct_narrators": len({n for c in dom["isnad"] for n in c})},
        "menger": {c["graph"]: {"vertices": c["vertices"], "edges": c["edges"],
                                "corroboration": c["disjoint_chains"], "cut": c["cut"]}
                   for c in dom["menger"]},
        "faraid": {c["case"]: {"den": c["den"], "parts": {p["heir"]: p["num"] for p in c["parts"]}}
                   for c in dom.get("faraid", [])},
        "syllogistic": {
            "forms": len(dom.get("syllogistic", [])),
            "valid_import": sum(r["valid_import"] for r in dom.get("syllogistic", [])),
            "valid_no_import": sum(r["valid_no_import"] for r in dom.get("syllogistic", [])),
            "import_dependent": sum(r["valid_import"] and not r["valid_no_import"] for r in dom.get("syllogistic", [])),
            "valid_by_figure": dict(Counter(r["figure"] for r in dom.get("syllogistic", []) if r["valid_import"])),
        },
        "hetucakra": dict(Counter(r["verdict"] for r in dom.get("hetucakra", []))),
        "easter": _easter_summary(dom.get("easter", [])),
        "hebrew_years": _hebrew_summary(dom.get("hebrew_years", [])),
        "oshb_coverage": {**dom["oshb_coverage"],
                          "stems_attested": len(dom["oshb_coverage"]["stem_tokens"]),
                          "verb_tokens": sum(r["tokens"] for r in dom["oshb_coverage"]["stem_tokens"]),
                          "stems_attested_by_lang": dict(Counter(r["lang"] for r in dom["oshb_coverage"]["stem_tokens"]))},
    }


def run_reports(root: Path | None = None) -> tuple[LakeResult, LakeResult]:
    base = lean_dir(root) / "Reports"
    return check_file(base / "Stats.lean", root), check_file(base / "Export.lean", root)


def render_outputs(decls: list[dict], dom: dict) -> dict[str, str]:
    """File name → content for ``data/stats/``."""
    authored = [d for d in decls if not d["generated"]]
    summary = {
        "schema": "lean-scripture-stats-v1",
        "declarations": summarize_declarations(decls),
        "domain": summarize_domain(dom),
    }
    return {
        "declarations.jsonl": "".join(json.dumps(d, sort_keys=True) + "\n" for d in authored),
        "domain.jsonl": "".join(
            json.dumps({"section": k, "data": dom[k]}, sort_keys=True, ensure_ascii=False) + "\n"
            for k in sorted(dom) if k != "schema"),
        "summary.json": json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
    }


def load_domain(path: Path) -> dict:
    """Inverse of the ``domain.jsonl`` rendering."""
    out = {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        if line.strip():
            row = json.loads(line)
            if row["section"] in out:
                raise ValueError(f"duplicate domain section {row['section']}")
            out[row["section"]] = row["data"]
    return out


def load_declarations(path: Path) -> list[dict]:
    return [json.loads(l) for l in Path(path).read_text(encoding="utf-8").splitlines() if l.strip()]
