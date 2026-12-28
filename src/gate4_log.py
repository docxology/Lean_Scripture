"""Gate 4 in practice: a logged, reproducible proposal–verification run.

Each candidate in ``data/gate4/candidates/`` is a Lean file whose leading block
comment (``/- gate4 … -/``, YAML) names the debate, the source passages, the
claimed layer, the proposer and the outcome the case was designed to exercise.
The run judges every candidate three ways and records all three:

* **kernel** — the unchanged Gate 4 judge (:mod:`candidate_gate`): the file must
  elaborate against the built package and every declared theorem must depend
  only on Lean's three standard axioms plus an allowance.  The allowance is the
  registered premise list of ``Layers.lean`` for Layer-4 candidates and empty
  otherwise (Gate 3: registered premises live only in L4).
* **layer discipline** — every ``import Scripture.*`` must be registered and sit
  at or below the claimed layer (Gate 0 applied to the proposal).
* **citation integrity** — every anchor that names a shard must quote words that
  occur in the cited unit of the pinned corpus (compared on a consonantal
  skeleton: NFD, combining marks and punctuation removed, case-folded).

A candidate is accepted only if all three pass.  ``log.jsonl`` keeps one record
per candidate; ``summary.json`` aggregates verdicts and is free of timing and
commit data, so it is byte-stable across runs.
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
import tempfile
import time
import unicodedata
from dataclasses import dataclass
from pathlib import Path

import yaml

import candidate_gate as cg
from corpus_ingest import unpack_blob
from lake_orchestrator import check_file, project_root, run_lake
from premises import Registry, registry_from_lean

SCHEMA = "lean-scripture-gate4-v1"
HEADER_RE = re.compile(r"\A/- gate4\n(.*?)\n-/", re.S)
IMPORT_RE = re.compile(r"^import\s+(\S+)\s*$", re.M)
DIAG_RE = re.compile(r"^\S+?:(\d+):(\d+): error(?:\([\w.]+\))?: ", re.M)
AUDIT_LINE_RE = re.compile(r"^'[^']+' (?:depends on axioms|does not depend on any axioms)", re.M)
COMMENT_RE = re.compile(r"/-.*?-/|--[^\n]*", re.S)
SORRY_RE = re.compile(r"(?<![\w.'])sorry(?![\w'])")
NATIVE_RE = re.compile(r"\._native\.native_decide\.|^Lean\.ofReduceBool$|^Lean\.trustCompiler$")
REQUIRED = ("id", "tradition", "debate", "claimed_layer", "proposer", "expected", "anchors")
VOLATILE = ("elapsed_s", "commit")
# ``none``: no verdict was registered before the run (e.g. single-shot model proposals).
EXPECTATIONS = ("accepted", "rejected", "none")


class CandidateError(ValueError):
    """Malformed candidate header."""


@dataclass(frozen=True)
class Candidate:
    path: Path
    meta: dict
    source: str

    @property
    def ident(self) -> str:
        return str(self.meta["id"])


def load_candidate(path: Path) -> Candidate:
    """Read a candidate and validate its ``/- gate4 … -/`` header."""
    source = Path(path).read_text(encoding="utf-8")
    m = HEADER_RE.match(source)
    if not m:
        raise CandidateError(f"{path.name}: missing '/- gate4' header")
    meta = yaml.safe_load(m.group(1))
    missing = [k for k in REQUIRED if k not in (meta or {})]
    if missing:
        raise CandidateError(f"{path.name}: header lacks {missing}")
    if meta["expected"] not in EXPECTATIONS:
        raise CandidateError(f"{path.name}: expected must be 'accepted', 'rejected' or 'none'")
    return Candidate(Path(path), meta, source)


def load_candidates(directory: Path) -> list[Candidate]:
    cands = [load_candidate(p) for p in sorted(Path(directory).glob("*.lean"))]
    ids = [c.ident for c in cands]
    dup = sorted({i for i in ids if ids.count(i) > 1})
    if dup:
        raise CandidateError(f"duplicate candidate ids {dup}")
    return sorted(cands, key=lambda c: c.ident)


def skeleton(text: str) -> str:
    """Consonantal skeleton: NFD, drop combining marks and format characters,
    punctuation to spaces, case-fold, collapse whitespace."""
    out = []
    for ch in unicodedata.normalize("NFD", text):
        cat = unicodedata.category(ch)
        if cat in ("Mn", "Cf"):
            continue
        out.append(" " if cat.startswith("P") else ch)
    return " ".join("".join(out).casefold().split())


class Corpus:
    """Lazy reader for ``data/corpus/shards/<name>.{loci,bin}``."""

    def __init__(self, shard_dir: Path) -> None:
        self.dir = Path(shard_dir)
        self._loci: dict[str, dict[str, int]] = {}
        self._texts: dict[str, dict[int, str]] = {}

    def lookup(self, shard: str, ref: str) -> tuple[int, str] | None:
        if shard not in self._loci:
            loci = self.dir / f"{shard}.loci"
            if not loci.exists():
                return None
            rows = (line.split("\t") for line in loci.read_text(encoding="utf-8").splitlines() if line)
            self._loci[shard] = {r[2]: int(r[1], 16) for r in rows}
            self._texts[shard] = dict(unpack_blob((self.dir / f"{shard}.bin").read_bytes()))
        uid = self._loci[shard].get(ref)
        return None if uid is None else (uid, self._texts[shard][uid])


def verify_anchor(anchor: dict, corpus: Corpus) -> dict:
    """``verified`` is True/False for shard anchors and None for references outside the corpora."""
    ref = str(anchor.get("ref", ""))
    if "shard" not in anchor:
        return {"ref": ref, "verified": None, "note": anchor.get("note", "")}
    shard = str(anchor["shard"])
    hit = corpus.lookup(shard, ref)
    rec = {"shard": shard, "ref": ref, "quote": anchor.get("quote", "")}
    if hit is None:
        return {**rec, "uid": None, "verified": False, "note": "locus not in shard"}
    uid, text = hit
    needle = skeleton(rec["quote"]) if isinstance(rec["quote"], str) else ""
    ok = bool(needle) and needle in skeleton(text)
    return {**rec, "uid": f"{uid:016x}", "verified": ok}


def layer_problems(source: str, claimed: int, registry: Registry) -> list[str]:
    """Gate 0 applied to a proposal: registered imports at or below the claimed layer."""
    problems = []
    for mod in IMPORT_RE.findall(source):
        if not mod.startswith("Scripture"):
            continue
        layer = registry.layers.get(mod)
        if layer is None:
            problems.append(f"imports unregistered module {mod}")
        elif layer > claimed:
            problems.append(f"imports {mod} (L{layer}) above the claimed layer L{claimed}")
    return problems


def allowance(claimed: int, registry: Registry) -> frozenset[str]:
    """Registered premises are admissible only in Layer-4 candidates."""
    return frozenset(registry.axioms) if claimed == 4 else frozenset()


def elaboration_errors(output: str) -> list[str]:
    """``line:col: message`` for each error, temp paths stripped, whitespace collapsed."""
    heads = list(DIAG_RE.finditer(output))
    errs = []
    for i, m in enumerate(heads):
        end = heads[i + 1].start() if i + 1 < len(heads) else len(output)
        body = output[m.end() : end]
        cuts = [x.start() for x in (re.search(r"^\S+?:\d+:\d+: (?:warning|info)", body, re.M),
                                    AUDIT_LINE_RE.search(body)) if x]
        body = body[: min(cuts)] if cuts else body
        errs.append(f"{m.group(1)}:{m.group(2)}: {' '.join(body.split())[:240]}")
    return errs


def authored_sorry(source: str) -> bool:
    """``sorry`` written in the code (not in comments).  Lean also inserts ``sorryAx``
    when it recovers from an elaboration error; that case is reported as the error."""
    return bool(SORRY_RE.search(COMMENT_RE.sub(" ", source)))


def categories(kernel_reasons: list[str], axioms: dict[str, list[str]], errors: list[str],
               layer: list[str], anchors: list[dict], source: str = "") -> list[str]:
    """Stable reason categories for aggregation."""
    cats: set[str] = set()
    for r in kernel_reasons:
        if "uses sorry" in r:
            if authored_sorry(source) or not errors:
                cats.add("sorry")
        elif "unregistered axioms" in r:
            extra = {a for axs in axioms.values() for a in axs} - cg.STANDARD - {"sorryAx"}
            if any(NATIVE_RE.search(a) for a in extra):
                cats.add("compiler-trust")
            if any(not NATIVE_RE.search(a) for a in extra):
                cats.add("unregistered-axiom")
        elif "declares no theorem" in r:
            cats.add("no-theorem")
        elif "does not elaborate" in r:
            if any("proved that the proposition" in e and "is false" in e for e in errors):
                cats.add("false-claim")
            if any("Type mismatch" in e or "type mismatch" in e for e in errors):
                cats.add("ill-typed")
            if not cats & {"false-claim", "ill-typed"}:
                cats.add("elaboration-error")
        else:
            cats.add("kernel-other")
    if layer:
        cats.add("layer-climb")
    if any(a["verified"] is False for a in anchors):
        cats.add("citation")
    return sorted(cats)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def git_commit(root: Path) -> str:
    try:
        sha = subprocess.run(["git", "rev-parse", "--short=12", "HEAD"], cwd=root, capture_output=True,
                             text=True, check=True).stdout.strip()
        dirty = subprocess.run(["git", "status", "--porcelain"], cwd=root, capture_output=True,
                               text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return "unknown"
    return sha + ("-dirty" if dirty else "")


def lean_version(root: Path) -> str:
    try:
        res = run_lake(["env", "lean", "--version"], root)
    except OSError:
        return "unknown"
    m = re.search(r"version (\S+?),", res.output)
    return m.group(1) if m else "unknown"


def run_candidate(c: Candidate, root: Path, registry: Registry, corpus: Corpus, checker: dict) -> dict:
    """Judge one candidate (kernel, layer, citation) and return its log record."""
    claimed = int(c.meta["claimed_layer"])
    theorems = cg.declared_theorems(c.source)
    allowed = allowance(claimed, registry)
    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as tmp:
        probe = Path(tmp) / "Candidate.lean"
        probe.write_text(cg.with_audit(c.source, theorems), encoding="utf-8")
        result = check_file(probe, root)
    elapsed = round(time.monotonic() - t0, 1)
    v = cg.judge(result.output, result.returncode, theorems, allowed)
    errors = elaboration_errors(result.output)
    layer = layer_problems(c.source, claimed, registry)
    anchors = [verify_anchor(a, corpus) for a in c.meta["anchors"]]
    bad_anchor = [f"anchor quote not found in {a['shard']} {a['ref']}" for a in anchors if a["verified"] is False]
    accepted = v.accepted and not layer and not bad_anchor
    premises = sorted({a for axs in v.axioms.values() for a in axs} & set(registry.axioms))
    return {
        "id": c.ident,
        "file": c.path.name,
        "source_sha256": hashlib.sha256(c.source.encode("utf-8")).hexdigest(),
        "tradition": c.meta["tradition"],
        "debate": c.meta["debate"],
        "claimed_layer": claimed,
        "proposer": c.meta["proposer"],
        "expected": c.meta["expected"],
        "verdict": "accepted" if accepted else "rejected",
        "matches_expected": None if c.meta["expected"] == "none"
        else (accepted and c.meta["expected"] == "accepted") or (not accepted and c.meta["expected"] == "rejected"),
        "kernel_accepted": v.accepted,
        "reasons": v.reasons + layer + bad_anchor,
        "categories": categories(v.reasons, v.axioms, errors, layer, anchors, c.source),
        "theorems": theorems,
        "axioms": {k: v.axioms[k] for k in sorted(v.axioms)},
        "allowance": sorted(allowed),
        "registered_premises_used": premises,
        "errors": errors,
        "anchors": anchors,
        "checker": checker,
        "elapsed_s": elapsed,
    }


def run_all(candidates_dir: Path, root: Path | None = None) -> list[dict]:
    root = root if root is not None else project_root()
    registry = registry_from_lean((root / "lean" / "Scripture" / "Audit" / "Layers.lean").read_text(encoding="utf-8"))
    corpus = Corpus(root / "data" / "corpus" / "shards")
    checker = {
        "gate": "src/candidate_gate.py",
        "gate_sha256": sha256_file(root / "src" / "candidate_gate.py"),
        "lean": lean_version(root),
        "commit": git_commit(root),
    }
    return [run_candidate(c, root, registry, corpus, checker) for c in load_candidates(candidates_dir)]


def summarize(records: list[dict]) -> dict:
    """Deterministic aggregate (no timing, no commit)."""
    def tally(key) -> dict:
        out: dict[str, dict[str, int]] = {}
        for r in records:
            k = str(key(r))
            out.setdefault(k, {"accepted": 0, "rejected": 0})[r["verdict"]] += 1
        return dict(sorted(out.items()))

    cats: dict[str, int] = {}
    for r in records:
        for c in r["categories"]:
            cats[c] = cats.get(c, 0) + 1
    anchors = [a for r in records for a in r["anchors"]]
    return {
        "schema": SCHEMA,
        "candidates": len(records),
        "verdicts": {v: sum(r["verdict"] == v for r in records) for v in ("accepted", "rejected")},
        "matches_expected": sum(r["matches_expected"] is True for r in records),
        "with_expectation": sum(r["matches_expected"] is not None for r in records),
        "kernel_accepted": sum(r["kernel_accepted"] for r in records),
        "rejection_categories": dict(sorted(cats.items())),
        "by_tradition": tally(lambda r: r["tradition"]),
        "by_claimed_layer": tally(lambda r: r["claimed_layer"]),
        "accepted_with_registered_premises": sorted(r["id"] for r in records
                                                    if r["verdict"] == "accepted" and r["registered_premises_used"]),
        "anchors": {
            "verified": sum(a["verified"] is True for a in anchors),
            "failed": sum(a["verified"] is False for a in anchors),
            "outside_corpora": sum(a["verified"] is None for a in anchors),
        },
        "lean": records[0]["checker"]["lean"] if records else "unknown",
        "gate_sha256": records[0]["checker"]["gate_sha256"] if records else "",
    }


def stable(record: dict) -> dict:
    """A record without its volatile fields (timing, commit)."""
    r = {k: v for k, v in record.items() if k not in VOLATILE}
    r["checker"] = {k: v for k, v in record["checker"].items() if k not in VOLATILE}
    return r


def write(records: list[dict], out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "log.jsonl").write_text(
        "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in records), encoding="utf-8")
    (out_dir / "summary.json").write_text(
        json.dumps(summarize(records), ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def read_log(out_dir: Path) -> list[dict]:
    path = out_dir / "log.jsonl"
    if not path.exists():
        return []
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line]


def drift(stored: list[dict], fresh: list[dict]) -> list[str]:
    """Differences between a stored log and a fresh run, ignoring volatile fields."""
    old = {r["id"]: stable(r) for r in stored}
    new = {r["id"]: stable(r) for r in fresh}
    if len(old) != len(stored) or len(new) != len(fresh):
        return ["duplicate candidate ID in log"]
    problems = [f"missing from stored log: {i}" for i in sorted(set(new) - set(old))]
    problems += [f"stale in stored log: {i}" for i in sorted(set(old) - set(new))]
    for i in sorted(set(old) & set(new)):
        keys = sorted(k for k in set(old[i]) | set(new[i]) if k not in old[i] or k not in new[i] or old[i][k] != new[i][k])
        if keys:
            problems.append(f"{i}: {', '.join(keys)} differ")
    return problems
