"""Manuscript variables injected by the docxology template at render time.

The template's PDF and HTML writers load ``docs/manuscript/manuscript_vars.yaml``
and replace every ``{{dotted.key}}`` placeholder in the combined Markdown with the
flattened value (``infrastructure.rendering._pdf_combined_markdown``).  This
module builds that YAML **only from generated data**:

* ``data/evidence.json`` — measured Lean/Python facts;
* ``data/stats/summary.json`` — aggregates of the Lean reports;
* ``data/stats/apparatus.json``, ``data/stats/menger.json``,
  ``data/stats/notes_port.json`` — generated data sets;
* ``data/gate4/summary.json`` and ``data/gate4/llm/summary.json`` — Gate 4 logs;
* ``data/corpus/shards/index.json`` — the pinned-upstream shards;
* ``data/toolchain.yaml`` — pinned toolchain versions;
* ``docs/manuscript/config.yaml`` — the release identifiers (version, repository, Zenodo DOIs);
* the ``sutras_count`` theorems of the Lean grammar modules (kernel-checked counts).

Every quantity the manuscript states is therefore one regeneration away from the
data it describes; ``scripts/manuscript_vars.py --check`` fails on drift and
``tests/test_manuscript_vars.py`` lints the prose for stray measured literals.
"""

from __future__ import annotations

import json
import re
import unicodedata
from pathlib import Path
from typing import Any

import yaml

SCHEMA = "lean-scripture-manuscript-vars-v1"
TARGET = Path("docs") / "manuscript" / "manuscript_vars.yaml"
PLACEHOLDER_RE = re.compile(r"\{\{([^}]+)\}\}")
SUTRAS_COUNT_RE = re.compile(r"theorem sutras_count\s*:\s*sutras\.length\s*=\s*(\d+)")

_ONES = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten",
         "eleven", "twelve", "thirteen", "fourteen", "fifteen", "sixteen", "seventeen", "eighteen",
         "nineteen"]
_TENS = ["", "", "twenty", "thirty", "forty", "fifty", "sixty", "seventy", "eighty", "ninety"]


def words(n: int) -> str:
    """English words for 0 ≤ n < 100 (hyphenated compounds), digits otherwise."""
    if not 0 <= n < 100:
        return f"{n:,}"
    if n < 20:
        return _ONES[n]
    tens, ones = divmod(n, 10)
    return _TENS[tens] + ("-" + _ONES[ones] if ones else "")


def cap(text: str) -> str:
    return text[:1].upper() + text[1:]


def num(n: int | float) -> str:
    """Integers with thousands separators; non-integers in shortest form."""
    if isinstance(n, float) and not n.is_integer():
        return f"{n:g}"
    return f"{int(n):,}"


def pct(x: float, digits: int = 1) -> str:
    return f"{x:.{digits}f}%"


def _load(path: Path) -> Any:
    text = path.read_text(encoding="utf-8")
    return yaml.safe_load(text) if path.suffix in (".yaml", ".yml") else json.loads(text)


def counted(n: int) -> dict[str, str]:
    """A count in digits and in words (lower case and sentence case)."""
    return {"n": num(n), "words": words(n), "Words": cap(words(n))}


def sutras_count(lean_file: Path) -> int:
    m = SUTRAS_COUNT_RE.search(lean_file.read_text(encoding="utf-8"))
    if not m:
        raise ValueError(f"no sutras_count theorem in {lean_file}")
    return int(m.group(1))


def lean_section(ev: dict) -> dict:
    lean = ev["lean"]
    per = {f"l{k}": {"modules": num(v["modules"]), "theorems": num(v["theorems"]), "lines": num(v["lines"])}
           for k, v in sorted(lean["per_layer"].items())}
    return {"modules": counted(lean["registered_modules"]), "files": num(lean["lean_files"]),
            "lines": num(lean["lean_lines"]), "theorems": num(lean["theorems"]),
            "examples": num(lean["examples"]), "per_layer": per,
            "declarations": num(ev["gates"]["declarations_audited"]),
            "declarations_raw": str(ev["gates"]["declarations_audited"])}


def release_section(cfg: dict) -> dict:
    """The release identifiers the manuscript config declares: version, repository and Zenodo DOIs."""
    pub = cfg.get("publication") or {}
    # The release table and BibTeX entry always cite the archived edition.
    published = pub.get("last_published", pub)
    return {"version": str(pub.get("last_published_version") or ""),
            "repository": str(pub.get("repository_url") or ""),
            "concept_doi": str(published.get("doi") or ""),
            "version_doi": str(published.get("version_doi") or ""),
            "version_record": str(published.get("version_record") or "")}


def declarations_section(summary: dict) -> dict:
    d = summary["declarations"]
    prof, share = d["axiom_profile"], d["axiom_profile_percent"]
    keys = {"none": "no axioms", "propext": "propext only", "quot": "Quot.sound with or without propext",
            "choice": "uses Classical.choice", "premise": "registered premise", "sorry": "tracked sorry"}
    layers = {}
    for k, v in sorted(d["by_layer"].items()):
        layers[f"l{k}"] = {"theorems": num(v["theorems"]), "axiom_free": num(v["axiom_profile"]["no axioms"]),
                           "axiom_free_pct": pct(v["axiom_free_percent"]),
                           "proof_median": num(v["proof_size"]["median"])}
    ranked = sorted(d["by_layer"].items(), key=lambda kv: (-kv[1]["axiom_free_percent"], kv[0]))
    rank = {name: {"layer": k, "pct": pct(v["axiom_free_percent"]), "n": num(v["axiom_profile"]["no axioms"]),
                   "theorems": num(v["theorems"])} for name, (k, v) in zip(("first", "second"), ranked)}
    rest = [v["axiom_free_percent"] for _, v in ranked[2:]]
    ps = d["proof_size"]
    return {
        "audited": num(d["declarations"]), "generated": num(d["generated"]), "authored": num(d["authored"]),
        "theorems": num(d["kinds"]["theorem"]), "definitions": num(d["kinds"]["def"]),
        "inductives": num(d["kinds"]["inductive"]), "constructors": num(d["kinds"]["constructor"]),
        "axiom_profile": {k: {"n": num(prof[v]), "pct": pct(share[v])} for k, v in keys.items()},
        "by_layer": layers,
        "largest": ", ".join(f"`{row['name'].rsplit('.', 1)[-1]}`" for row in d["largest_proofs"]),
        "axiom_free_rank": {**rank, "rest_min": pct(min(rest)), "rest_max": pct(max(rest)),
                            "rest_layers": ", ".join(k for k, _ in sorted(ranked[2:])[:-1]) + " and "
                            + sorted(ranked[2:])[-1][0]},
        "proof_size": {"median": num(ps["median"]), "q1": num(ps["q1"]), "q3": num(ps["q3"]), "max": num(ps["max"])},
        "spearman": f"{d['spearman_statement_vs_proof']:g}",
    }


def syadvada_mixed(domain_rows: list[dict]) -> tuple[int, int]:
    """Classes whose two components are both compound (mixed) bhaṅgas, and how many
    of those are non-compositional, from the raw syādvāda census."""
    groups: dict[tuple[str, str], set[str]] = {}
    for r in domain_rows:
        groups.setdefault((r["p"], r["q"]), set()).add(r["conj"])
    mixed = [k for k in groups if "-" in k[0] and "-" in k[1]]
    return len(mixed), sum(1 for k in mixed if len(groups[k]) > 1)


def domain_section(summary: dict, syadvada_rows: list[dict] | None = None) -> dict:
    dom = summary["domain"]
    ps, yj, sa, af = dom["psalms"], dom["yijing"], dom["sandhi"], dom["af_census"]
    sy, lp, cov = dom["syadvada"], dom["logic_profile"], dom["oshb_coverage"]
    stems = {f"{r['lang']}_{r['stem']}": num(r["tokens"]) for r in cov["stem_tokens"]}
    by = {k.replace(".", "_"): num(v) for k, v in sa["by_sutra"].items()}
    basin = sorted(set(yj["basin_sizes"].values()))
    return {
        "psalms": {"total": num(ps["total"]), "aligned": num(ps["aligned"]),
                   "same": num(ps["offsets"].get("0", 0)), "shifted": num(ps["offsets"].get("-1", 0)),
                   "refused": counted(len(ps["refused"]))},
        "yijing": {"hexagrams": num(yj["hexagrams"]), "basins": counted(len(yj["basin_sizes"])),
                   "basin_size": num(basin[0]) if len(basin) == 1 else ", ".join(num(b) for b in basin),
                   "reversal_symmetric": num(yj["reversal_symmetric"])},
        "sandhi": {"junctions": num(sa["junctions"]), "by_sutra": by,
                   "drop1": num(sa["weight_drop"].get("1", 0)), "drop2": num(sa["weight_drop"].get("2", 0)),
                   "sutras": counted(len(sa["by_sutra"]))},
        "af": {"frameworks": num(af["frameworks"]), "acyclic": num(af["acyclic"]), "cyclic": num(af["cyclic"]),
               "stable": {k: num(v) for k, v in af["stable_counts"]["cyclic"].items()},
               "cf2": {k: num(v) for k, v in af["cf2_counts"]["cyclic"].items()},
               "cf2_exceeds_stable": num(af["cf2_exceeds_stable"]), "no_stable": num(af["no_stable"])},
        "syadvada": {"pairs": num(sy["pairs"]), "classes": num(sy["component_classes"]),
                     "non_compositional": num(sy["non_compositional_classes"]),
                     "max_outcomes": counted(sy["max_outcomes"]),
                     **dict(zip(("mixed_classes", "mixed_non_compositional"),
                                (num(x) for x in syadvada_mixed(syadvada_rows or []))))},
        "logic": {"laws": counted(lp["laws"]), **{k: num(v) for k, v in lp["valid_per_logic"].items()}},
        "oshb": {"codes": num(cov["codes"]), "hebrew_codes": num(cov["hebrew_codes"]),
                 "aramaic_codes": num(cov["aramaic_codes"]), "tokens": num(cov["tokens"]),
                 "verb_tokens": num(cov["verb_tokens"]), "stems_attested": num(cov["stems_attested"]),
                 "hebrew_stems_attested": num(cov["stems_attested_by_lang"]["hebrew"]),
                 "aramaic_stems_attested": num(cov["stems_attested_by_lang"]["aramaic"]), "stems": stems},
        "isnad": {"chains": num(dom["isnad"]["chains"]), "narrators": num(dom["isnad"]["distinct_narrators"])},
        **logic_census_section(dom),
        **calendar_section(dom),
    }


def _slug(name: str) -> str:
    """ASCII key for a named case: ``ʿumariyya (wife)`` -> ``umariyya_wife``."""
    folded = unicodedata.normalize("NFKD", name).encode("ascii", "ignore").decode("ascii")
    return "_".join(re.findall(r"[a-z0-9]+", folded.lower().replace("al-", "")))


def logic_census_section(dom: dict) -> dict:
    """Syllogistic and hetucakra censuses and the named farāʾiḍ cases, when exported."""
    out: dict = {}
    if "syllogistic" in dom:
        sy = dom["syllogistic"]
        out["syllogistic"] = {"forms": num(sy["forms"]), "valid_import": num(sy["valid_import"]),
                              "valid_no_import": num(sy["valid_no_import"]),
                              "import_dependent": num(sy["import_dependent"]),
                              "by_figure": {k: num(v) for k, v in sy["valid_by_figure"].items()}}
    if "hetucakra" in dom:
        out["hetucakra"] = {k: num(v) for k, v in dom["hetucakra"].items()}
        out["hetucakra"]["cells"] = num(sum(dom["hetucakra"].values()))
    if "faraid" in dom:
        out["faraid"] = {_slug(name): {"den": num(case["den"]),
                                       **{h: num(v) for h, v in case["parts"].items()},
                                       "heirs": counted(len(case["parts"]))}
                         for name, case in dom["faraid"].items()}
    return out


def _joined(items: list) -> str:
    """``a, b and c``."""
    items = [str(x) for x in items]
    return items[0] if len(items) == 1 else ", ".join(items[:-1]) + " and " + items[-1]


def calendar_section(dom: dict) -> dict:
    """Easter and Hebrew-year censuses computed by the verified calendar modules, when exported."""
    out: dict = {}
    if "easter" in dom:
        e = dom["easter"]
        out["easter"] = {"years": num(e["years"]), "first_year": str(e["first_year"]),
                         "last_year": str(e["last_year"]), "distinct_dates": counted(e["distinct_dates"]),
                         "earliest": e["earliest"], "latest": e["latest"],
                         "most_frequent": e["most_frequent"],
                         "most_frequent_count": num(e["most_frequent_count"])}
    if "hebrew_years" in dom:
        h = dom["hebrew_years"]
        by_type = {k.replace("-", "_").lower(): num(v) for k, v in h["by_type"].items()}
        common = max(h["by_type"].items(), key=lambda kv: kv[1])
        rare = min(h["by_type"].items(), key=lambda kv: kv[1])
        out["hebrew_years"] = {
            "years": num(h["years"]), "first_am": str(h["first_am"]), "last_am": str(h["last_am"]),
            "year_types": counted(h["year_types"]), "leap_years": num(h["leap_years"]),
            "common_years": num(h["years"] - h["leap_years"]),
            "weekdays": _joined(h["weekdays"]), "weekday_count": counted(len(h["weekdays"])),
            "lengths": _joined(h["lengths"]), "by_type": by_type,
            "most_common": {"type": common[0].replace("-", ", "), "count": num(common[1])},
            "least_common": {"type": rare[0].replace("-", ", "), "count": num(rare[1])}}
    return out


def shards_table(index: dict, sources: dict) -> str:
    """The shard inventory as a Markdown table (one row per committed shard)."""
    titles = {s["name"]: s.get("title", s["name"]) for s in sources.get("shards", [])}
    rows = ["| Shard | Upstream | Tradition | Source units | Content addresses |",
            "|---|---|---|---:|---:|"]
    for s in index["shards"]:
        rows.append(f"| `{s['name']}` | {titles.get(s['name'], s['name'])} | `{s['tradition']}` "
                    f"| {num(s['source_units'])} | {num(s['units'])} |")
    rows.append(f"| **Sum of shards** | | | **{num(sum(s['source_units'] for s in index['shards']))}** "
                f"| **{num(index['total_units'])}** |")
    return "\n".join(rows)


def shards_section(index: dict, ev_shards: dict, sources: dict | None = None) -> dict:
    per = {s["name"]: {"units": num(s["units"]), "source_units": num(s["source_units"]),
                       "duplicates": num(s["duplicate_texts"]), "nfc_changes": num(s["nfc_changes"])}
           for s in index["shards"]}
    traditions = sorted({s["tradition"].split("/")[0] for s in index["shards"]})
    return {"count": counted(len(index["shards"])), "units": num(index["total_units"]),
            "distinct": num(index["distinct_uids"]),
            "shared": num(index["total_units"] - index["distinct_uids"]),
            "source_units": num(sum(s["source_units"] for s in index["shards"])), "by": per,
            "traditions": counted(len(traditions)), "table": shards_table(index, sources or {})}


def apparatus_section(app: dict) -> dict:
    eds = ("NA28", "NIV", "WH", "Treg", "RP")
    john = app["john"]["pairwise"]
    return {"units": num(app["units"]),
            "agree": {e: num(app["agree_with_sblgnt"][e]) for e in eds},
            "agree_pct": {e: pct(app["agree_percent"][e]) for e in eds},
            "rp_alone": num(app["alone"]["RP"]),
            "john": {"units": num(john["SBLGNT"]["SBLGNT"]),
                     **{e: num(john["SBLGNT"][e]) for e in eds}, "na28_rp": num(john["NA28"]["RP"])}}


def menger_section(m: dict) -> dict:
    certs = m["certificates"]
    lean = [c for c in certs if c["in_lean"]]
    largest = next(c for c in certs if c["name"] == m["largest_in_lean"])
    corpus = next((c for c in certs if c["kind"] == "corpus"), None)
    hadith = [c for c in lean if c["kind"] == "hadith"]
    dist = {k: num(v) for k, v in m["distribution"]["narrator"].items()}
    return {"certificates": num(m["in_lean"]), "narrator_bundles": num(m["narrator_bundles"]),
            "narrator_chains": num(m["narrator_chains_total"]),
            "narrator_corroboration": num(m["narrator_corroboration_total"]),
            "largest": {"chains": num(largest["chains"]), "vertices": num(largest["vertices"]),
                        "corroboration": num(largest["corroboration"])},
            "corpus": {"vertices": num(corpus["vertices"]), "corroboration": num(corpus["corroboration"]),
                       "chains": num(corpus["chains"])}
            if corpus else {},
            "hadith_bundles": counted(len(hadith)),
            "skipped_adjacent": counted(len(m["skipped_adjacent"])), "distribution": dist}


def mis_section(m: dict) -> dict:
    d = m["dataset"]
    return {"hadiths": num(d["hadiths"]), "narrators": num(d["narrators"]),
            "edges": num(d["edges"]), "chains": num(d["chains"]),
            "bundles": num(d["multi_chain_hadiths"]),
            "single_chain": num(d["single_chain_hadiths"]),
            "kernel_checked": num(m["in_lean"]),
            "distribution": {k: num(v) for k, v in m["distribution"]["hadith"].items()}}


def corpus_flow_section(c: dict) -> dict:
    g = c["graph"]
    return {"corroboration": num(c["corroboration"]),
            "chains": num(g["chains"]), "edges": num(g["edges"]),
            "vertices": num(g["vertices"]),
            "cut_size": num(len(c["decomposition"]["cut"])),
            "grade": c["grade"]}


def notes_section(n: dict) -> dict:
    return {"modules": num(n["modules"]), "theorems": num(n["theorems_ported"]),
            "axioms": num(n["axioms_original"]), "signature_classes": num(n["axioms_as_signature_classes"]),
            "premise_classes": num(n["axioms_as_premise_classes"]),
            "instance_binders": num(n["axioms_as_instance_binders"]),
            "statements_only": num(n["statements_only"]), "parse_examples": num(n["parse_agreement_examples"])}


def gate4_section(g: dict) -> dict:
    v = g["verdicts"]
    return {"candidates": counted(g["candidates"]), "accepted": counted(v["accepted"]),
            "rejected": counted(v["rejected"]), "kernel_accepted": num(g["kernel_accepted"]),
            "anchors": {k: counted(x) for k, x in g["anchors"].items()},
            "categories": counted(len(g["rejection_categories"]))}


def loop_section(g: dict) -> dict:
    rounds = g.get("rounds", [])
    c = sum(r["candidates"] for r in rounds)
    a = sum(r["accepted"] for r in rounds)
    per = g["convergence"]["per_candidate"]
    first = sum(v["converged"] and v["trajectory"][0] == f"R{v['accepted_at_round']}:accepted"
                for v in per.values())
    return {"rounds": num(len(rounds)), "candidates": counted(c),
            "distinct": num(len(per)), "first": num(first), "accepted": counted(a),
            "rejected": counted(c - a)}


def ledger_section(ev: dict) -> dict:
    led = ev["ledger"]
    use = led["axiom_usage"]
    fiat = next(v for k, v in use.items() if k.endswith("fiat_creation"))
    return {"entries": num(led["layer4_entries"]), "theorems": num(led["layer4_entries"] - 1),
            "propext": num(use.get("propext", 0)), "quot": num(use.get("Quot.sound", 0)),
            "choice": num(use.get("Classical.choice", 0)), "fiat": num(fiat),
            "fiat_theorems": counted(fiat - 1), "sorry": num(use.get("sorryAx", 0))}


def domain_rows(path: Path, section: str) -> list[dict]:
    """One section of ``data/stats/domain.jsonl`` (the raw Lean export)."""
    for line in path.read_text(encoding="utf-8").splitlines():
        row = json.loads(line) if line.strip() else {}
        if row.get("section") == section:
            return row["data"]
    raise KeyError(section)


def build(root: Path) -> dict:
    """The complete variable tree (deterministic for a given data directory)."""
    data = root / "data"
    ev = _load(data / "evidence.json")
    summary = _load(data / "stats" / "summary.json")
    tool = _load(data / "toolchain.yaml")
    lean_dir = root / "lean" / "Scripture" / "Vedic"
    tripadi, tripadi2 = sutras_count(lean_dir / "Tripadi.lean"), sutras_count(lean_dir / "Tripadi2.lean")
    sandhi_sutras = len(summary["domain"]["sandhi"]["by_sutra"])
    measured, python = ev["measured"], ev.get("python", {})
    cit = measured["citations"]
    return {
        "schema": SCHEMA,
        "lean": lean_section(measured),
        "decl": declarations_section(summary),
        "ledger": ledger_section(measured),
        "python": {"tests": num(python.get("tests_passed", 0)), "coverage": pct(python.get("coverage_percent", 0.0))},
        "corpus": {"sample_units": num(measured["corpus_units"])},
        "trials": {key: num(value) for key, value in measured["trials"].items()},
        "bib": {"entries": num(measured["bibliography_entries"])},
        "fmap": {"claims": num(measured["formalization_map_claims"])},
        "citations": {"items": num(cit["items"]), "verified": num(cit["verified_items"]),
                      "partial": num(cit["partial_items"]), "rows": num(cit["rows"]),
                      "partial_rows": num(cit["partial_rows"])},
        "dom": domain_section(summary, domain_rows(data / "stats" / "domain.jsonl", "syadvada")),
        "shards": shards_section(_load(data / "corpus" / "shards" / "index.json"), measured["shards"],
                                 _load(data / "upstream" / "sources.yaml")),
        "apparatus": apparatus_section(_load(data / "stats" / "apparatus.json")),
        "menger": menger_section(_load(data / "stats" / "menger.json")),
        "mis": mis_section(_load(data / "stats" / "mis.json")),
        "corpus_flow": corpus_flow_section(_load(data / "stats" / "corpus_flow.json")),
        "notes": notes_section(_load(data / "stats" / "notes_port.json")),
        "gate4": gate4_section(_load(data / "gate4" / "summary.json")),
        "llm": gate4_section(_load(data / "gate4" / "llm" / "summary.json")),
        "loop": loop_section(_load(data / "gate4" / "loop" / "summary.json")),
        "sutras": {"sandhi": counted(sandhi_sutras), "tripadi": counted(tripadi), "tripadi_all": counted(tripadi2),
                   "tripadi_added": counted(tripadi2 - tripadi), "total": counted(sandhi_sutras + tripadi2)},
        "toolchain": {"lean": tool["lean"]["version"], "agda": tool["agda"]["version"],
                      "cubical": tool["cubical"]["tag"]},
        "release": release_section(_load(root / "docs" / "manuscript" / "config.yaml")),
    }


def render(tree: dict) -> str:
    header = ("# Generated by scripts/manuscript_vars.py from data/ — do not edit.\n"
              "# The docxology template substitutes {{dotted.key}} placeholders with these values.\n")
    return header + yaml.safe_dump(tree, allow_unicode=True, sort_keys=True, width=1000)


def flatten(tree: Any, prefix: str = "") -> dict[str, str]:
    """Dotted keys → strings, exactly as the template flattens the YAML."""
    flat: dict[str, str] = {}
    if isinstance(tree, dict):
        for k, v in tree.items():
            key = f"{prefix}.{k}" if prefix else str(k)
            if isinstance(v, dict):
                flat.update(flatten(v, key))
            else:
                flat[key] = str(v)
    return flat


def manuscript_variable_keys(text: str) -> list[str]:
    """Read trimmed variable keys between double braces, in source order including repeats."""
    return [m.strip() for m in PLACEHOLDER_RE.findall(text)]


# Existing scripts and downstream callers use the original public name.
placeholders = manuscript_variable_keys


def substitute(text: str, flat: dict[str, str]) -> str:
    return PLACEHOLDER_RE.sub(lambda m: flat.get(m.group(1).strip(), m.group(0)), text)


# ---------------------------------------------------------------- lint

#: Number tokens as the template's evidence validator reads them.
NUMBER_RE = re.compile(r"(?<![A-Za-z0-9_@.-])-?(?:\d{1,3}(?:,\d{3})+|\d+)(?:\.\d+)?%?(?!(?:[A-Za-z0-9_-]|\.\d))")

#: References, not quantities: they stay literal and are backed by data/domain_facts.yaml.
REFERENCE_PATTERNS = (
    re.compile(r"\b\d+:\d+(?:[–-]\d+(?::\d+)?)?"),                      # chapter:verse (Gen 1:1, 7:53–8:11)
    re.compile(r"\b\d+(?:\.\d+){2,3}\b"),                              # sūtra / verse triples (8.4.1, 1.1.1)
    re.compile(r"\b(?:1[0-9]|20)\d{2}\b"),                             # years 1000–2099
    re.compile(r"\b(?:MT|LXX|Psalms?|Ps|English|Hebrew|Hebrew Malachi|Malachi|Joel|Lev|Num|Mozi|"
               r"chapter|ch\.|q\.|a\.|no\.|pp?\.|c\.|vol\.|Vol\.|Theorems?|Thm|Cor\.|Def\.|book|"
               r"maṇḍala|watch|Gate|Gates|Layers?|L|layer|figure|Figure|Table|Supplement|S0)\s*\d+(?:[–-]\d+)?"),
    re.compile(r"arXiv:?\s*\d{4}\.\d{4,5}"),
    re.compile(r"\b\d+(?:[–-]\d+)?\s*(?:in|cm|days?|hours?|bytes?|bits?)\b"),
)


def _strip(line: str) -> str:
    """Drop code spans, link targets, attributes, placeholders and references."""
    line = re.sub(r"`[^`]*`", " ", line)
    line = re.sub(r"\]\([^)]*\)", "]", line)
    line = re.sub(r"\{#[^}]*\}", " ", line)
    line = re.sub(r"\{[^{}]*=[^{}]*\}", " ", line)
    line = PLACEHOLDER_RE.sub(" ", line)
    line = re.sub(r"\$[^$]*\$", " ", line)
    for pat in REFERENCE_PATTERNS:
        line = pat.sub(" ", line)
    return line


def domain_constants(root: Path) -> set[str]:
    """Every value registered in ``data/domain_facts.yaml`` (references, not measurements)."""
    facts = _load(root / "data" / "domain_facts.yaml")["facts"]
    return {f"{v:g}" if isinstance(v, float) else str(v) for f in facts for v in f["values"]}


def stray_literals(text: str, flat: dict[str, str], *, constants: frozenset[str] = frozenset(),
                   floor: int = 10) -> list[tuple[int, str]]:
    """Measured quantities written as bare literals.

    Flags, outside code, math and references: every number with a thousands
    separator, every percentage, and every integer ≥ ``floor`` that equals the
    value of some manuscript variable — unless the value is a registered domain
    constant (``data/domain_facts.yaml``: verse numbers, dates, cited dataset
    sizes), which is a reference, not a measurement.  Smaller integers are too
    often structural (layer and gate numbers) to lint mechanically; the
    conversion covers them by hand.
    """
    values = {v for v in flat.values() if re.fullmatch(r"[\d,]+(?:\.\d+)?%?", v)}
    found: list[tuple[int, str]] = []
    fence = False
    for i, raw in enumerate(text.splitlines(), 1):
        if raw.strip().startswith(("```", "~~~")):
            fence = not fence
            continue
        if fence or raw.lstrip().startswith("$$"):
            continue
        for m in NUMBER_RE.finditer(_strip(raw)):
            tok = m.group(0)
            plain = tok.replace(",", "").rstrip("%")
            if plain in constants:
                continue
            measured = "," in tok or tok.endswith("%") or (
                tok in values and float(plain) >= floor)
            if measured:
                found.append((i, tok))
    return found


def manuscript_files(root: Path) -> list[Path]:
    md = root / "docs" / "manuscript"
    return sorted(p for p in md.glob("*.md")
                  if re.match(r"(\d\d|S\d\d)_", p.name) and not p.name.startswith("99_"))


# ---------------------------------------------------------------- injected tree

#: Developer documentation in the manuscript directory, never rendered (as in the template).
EXCLUDED = frozenset({"AGENTS.md", "README.md", "SYNTAX.md", "MANUSCRIPT_STATUS.md"})
_SOURCE_OUTPUT_LINK_RE = re.compile(r"(?P<open>\]\()\.\./\.\./output/")


def inject(root: Path, out_dir: Path | None = None) -> tuple[Path, int]:
    """Write a fully resolved copy of ``docs/manuscript`` to ``output/manuscript``.

    The template renders from ``output/manuscript/`` whenever it holds Markdown,
    and its HTML writer — unlike the PDF writer — does not apply
    ``manuscript_vars.yaml``.  Injecting first gives both writers resolved text.
    Links into ``output/`` are re-expressed for the copy's depth.  Returns the
    directory and the number of placeholders substituted.
    """
    src = root / "docs" / "manuscript"
    out = out_dir or root / "output" / "manuscript"
    out.mkdir(parents=True, exist_ok=True)
    for stale in list(out.glob("*.md")) + list(out.glob("*.bib")) + list(out.glob("*.yaml")):
        stale.unlink()
    flat = flatten(build(root))
    count = 0
    for path in sorted(src.glob("*.md")):
        if path.name in EXCLUDED:
            continue
        text = path.read_text(encoding="utf-8")
        count += sum(1 for k in placeholders(text) if k in flat)
        text = _SOURCE_OUTPUT_LINK_RE.sub(r"\g<open>../", substitute(text, flat))
        (out / path.name).write_text(text, encoding="utf-8")
    for aux in sorted(src.glob("*.bib")) + sorted(src.glob("*.yaml")):
        (out / aux.name).write_bytes(aux.read_bytes())
    return out, count


# --------------------------------------------------------------------------- formalisms

#: Fenced-Div formalism declarations numbered by the Template's ``formalism.lua``.
FORMALISM_DECL_RE = re.compile(r"^::: \{\.(\w+) #((?:thm|prop|cor|def|ex|ax|claim|lem):[\w-]+)(?: title=\"([^\"]*)\")?\}\s*$", re.M)
#: References to them, written as citations (``[@thm:x]``).
FORMALISM_REF_RE = re.compile(r"@((?:thm|prop|cor|def|ex|ax|claim|lem):[\w-]+)")
LEDGER_TARGET = Path("data") / "formalism_claim_ledger.yaml"
KIND_BEFORE_REF_RE = re.compile(
    r"\b(?:Theorems?|Propositions?|Corollar(?:y|ies)|Definitions?|Examples?|Axioms?|Claims?|Lemmas?)"
    r"\s+\[@((?:thm|prop|cor|def|ex|ax|claim|lem):[\w-]+)")


def formalisms(root: Path) -> list[dict]:
    """Every declared formalism block: label, kind, title, file and the Lean names in its body."""
    out = []
    for path in manuscript_files(root):
        text = path.read_text(encoding="utf-8")
        for m in FORMALISM_DECL_RE.finditer(text):
            end = text.find("\n:::", m.end())
            body = text[m.end(): end if end >= 0 else len(text)]
            out.append({"id": m.group(2), "kind": m.group(1), "title": m.group(3) or "",
                        "file": path.name, "lean": sorted(set(re.findall(r"`([A-Za-z_][\w.'?!]*)`", body)))})
    return out


def formalism_problems(root: Path) -> list[str]:
    """Duplicate labels and references to undeclared labels."""
    decl = formalisms(root)
    ids = [d["id"] for d in decl]
    problems = [f"duplicate formalism label {i}" for i in sorted({i for i in ids if ids.count(i) > 1})]
    for path in manuscript_files(root):
        text = path.read_text(encoding="utf-8")
        for ref in FORMALISM_REF_RE.findall(text):
            if ref not in ids:
                problems.append(f"{path.name}: reference to undeclared {ref}")
        # formalism.lua prints the kind itself: "Theorem [@thm:x]" would read "Theorem Theorem 3".
        for doubled in KIND_BEFORE_REF_RE.findall(text):
            problems.append(f"{path.name}: kind word before reference [@{doubled}]")
    return problems


def render_ledger(root: Path) -> str:
    """The claim ledger the Template's evidence registry reads: one citation fact per label."""
    claims = [{"claim_id": d["id"], "kind": "citation", "value": d["id"],
               "source": f"docs/manuscript/{d['file']}: {d['kind']}"
                         + (f" ({d['title']})" if d["title"] else "")
                         + (f"; Lean: {', '.join(d['lean'])}" if d["lean"] else "")}
              for d in formalisms(root)]
    head = ("# Generated by scripts/manuscript_vars.py from the fenced-Div formalisms in docs/manuscript.\n"
            "# Each label is the evidence for its cross-references; do not edit by hand.\n")
    return head + yaml.safe_dump({"schema": "lean-scripture-formalism-ledger-v1", "claims": claims},
                                 allow_unicode=True, sort_keys=False, width=1000)

