"""Exact Menger certificates for real isnād graphs.

An isnād is a chain of narrators from the Prophet to a later transmitter. Many
chains share narrators, so counting chains over-counts corroboration. The right
number is the maximum count of *internally vertex-disjoint* chains between a
source and a collector. By Menger's theorem it equals the size of a minimum
vertex cut. This module computes both sides by max-flow on the node-split graph
and emits them as `ExactCert` values. The Lean kernel then checks every
certificate (`Scripture.Core.Provenance.Menger.ExactCert.maximal`), so the
Python side is only a proposer.

**Orientation.** Edges point in the direction of transmission, teacher → student.
A chain is listed from the Prophet (source `PROPHET`) down to the latest
narrator.

**Graphs certified.**

* *Narrator bundles.* For a narrator `t` reached by at least two chains, the
  graph is the union of the chain prefixes that end at `t`, and the pair is
  (Prophet, `t`). A narrator who also heard directly from the Prophet in some
  chain is adjacent to the source. No interior vertex cut separates adjacent
  vertices, so such bundles are skipped and the reason is recorded.
* *Hadith bundles.* For a report (same reference) with at least two chains, the
  graph is the union of its chains plus a virtual collector `COLLECTOR` fed by
  each chain's last narrator.
* *The corpus.* All chains together, with the same virtual collector.

**Data.** `load_muhaddithat` reads `data/hadiths.csv` of the Muhaddithat Networks
isnād dataset (github.com/muhaddithat/isnad-datasets, pinned in `PIN`; narrator
ids are muslimscholars.info ids). The repository carries no licence file. Only
derived, factual structure is committed: narrator ids, hadith references and
the certificates. Names, biographies and the CSV itself are not committed.

`chains_from_records` is the entry point for Multi-IsnadSet (Farooqi et al.,
*Data in Brief* 2024). Its Mendeley release is an Excel workbook whose details
sheet has one row per (hadith, sanad, position, narrator). Convert that sheet to
dictionaries (e.g. with ``openpyxl``) and pass the four column names. Positions
must run from the Prophet (or the first companion) toward the compiler.
"""

from __future__ import annotations

import csv
import hashlib
import json
import re
from collections import defaultdict, deque
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable

ROOT = Path(__file__).resolve().parent.parent
PIN = {
    "repo": "muhaddithat/isnad-datasets",
    "commit": "e7946d133a9d1e5b1a543d2921bc96e29702cafb",
    "file": "data/hadiths.csv",
    "sha256": "74d53553ad65e972a592125215a01158640752a7dbc7d3c5ee66156cc206efc3",
}
PINNED = ROOT / ".cache" / "upstream" / "pinned" / "isnad_muhaddithat"
SOURCE_CSV = PINNED / PIN["file"]
LEAN_OUT = ROOT / "lean" / "Scripture" / "Islamic" / "Generated" / "IsnadCerts.lean"
STATS_OUT = ROOT / "data" / "stats" / "menger.json"

PROPHET = 1
COLLECTOR = 0          # virtual collector (muslimscholars.info ids start at 1)
TAWATUR = (4, 5, 10)   # illustrative mutawātir thresholds (the threshold is a parameter)
MAX_LEAN_VERTICES = 30  # larger graphs are reported but not kernel-checked (the 106-vertex corpus graph exhausts memory)


class IsnadError(ValueError):
    """Raised for malformed chains or graphs with no vertex cut."""


@dataclass(frozen=True)
class Chain:
    row: str                 # dataset row id
    ref: str                 # normalized hadith reference, e.g. "bukhari:212"
    narrators: tuple[int, ...]


# ------------------------------------------------------------------ loading

def normalize_ref(url: str) -> str:
    """``https://sunnah.com/bukhari/25`` and ``…/bukhari:25`` → ``bukhari:25``."""
    tail = url.strip().rstrip("/").split("sunnah.com/")[-1]
    return re.sub(r"^([a-z]+)[/:]", r"\1:", tail)


def parse_isnad(text: str) -> tuple[int, ...]:
    ids = tuple(int(x) for x in re.split(r"\s*,\s*", text.strip()) if x.strip())
    if len(ids) < 2:
        raise IsnadError(f"chain too short: {text!r}")
    if len(set(ids)) != len(ids):
        raise IsnadError(f"narrator repeated in chain: {text!r}")
    return ids


def load_muhaddithat(path: Path = SOURCE_CSV) -> list[Chain]:
    with Path(path).open(encoding="utf-8-sig", newline="") as f:
        return [Chain(r["id"].strip(), normalize_ref(r["URL"]), parse_isnad(r["isnad"]))
                for r in csv.DictReader(f)]


def chains_from_records(records: Iterable[dict], hadith_key: str, sanad_key: str, position_key: str,
                        narrator_key: str) -> list[Chain]:
    """Chains from one-row-per-narrator records (the Multi-IsnadSet details sheet layout)."""
    groups: dict[tuple[str, str], list[tuple[int, int]]] = defaultdict(list)
    for rec in records:
        groups[(str(rec[hadith_key]), str(rec[sanad_key]))].append(
            (int(rec[position_key]), int(rec[narrator_key])))
    out = []
    for (hadith, sanad), items in sorted(groups.items()):
        narrators = tuple(n for _, n in sorted(items))
        out.append(Chain(f"{hadith}/{sanad}", hadith, parse_isnad(",".join(map(str, narrators)))))
    return out


def file_sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


# ------------------------------------------------------------------ max-flow

def edges_of(chains: Iterable[tuple[int, ...]]) -> list[tuple[int, int]]:
    return sorted({(a, b) for c in chains for a, b in zip(c, c[1:])})


def max_disjoint(edges: list[tuple[int, int]], s: int, t: int) -> tuple[list[list[int]], list[int]]:
    """Maximum family of internally vertex-disjoint s–t paths and a minimum interior
    vertex cut of the same size (Edmonds–Karp on the node-split graph)."""
    if (s, t) in set(edges):
        raise IsnadError(f"{s} and {t} are adjacent: no interior vertex cut exists")
    big = len(edges) + 2
    cap: dict[tuple, dict[tuple, int]] = defaultdict(lambda: defaultdict(int))
    nodes = sorted({v for e in edges for v in e})

    def inn(v: int) -> tuple:
        return (v, 0)

    def out(v: int) -> tuple:
        return (v, 0) if v in (s, t) else (v, 1)

    for v in nodes:
        if v not in (s, t):
            cap[inn(v)][out(v)] += 1
    for a, b in edges:
        cap[out(a)][inn(b)] += big
    flow: dict[tuple, dict[tuple, int]] = defaultdict(lambda: defaultdict(int))
    order = sorted({u for u in cap} | {w for u in cap for w in cap[u]})
    rev: dict[tuple, list[tuple]] = defaultdict(list)
    for u in order:
        for w in cap[u]:
            rev[w].append(u)

    def residual(u: tuple) -> list[tuple]:
        fwd = [w for w in sorted(cap[u]) if cap[u][w] - flow[u][w] > 0]
        back = [w for w in sorted(rev[u]) if flow[w][u] > 0]
        return fwd + back

    source, sink = out(s), inn(t)
    value = 0
    while True:
        parent = {source: None}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for w in residual(u):
                if w not in parent:
                    parent[w] = u
                    queue.append(w)
        if sink not in parent:
            break
        w = sink
        while parent[w] is not None:
            u = parent[w]
            if cap[u][w] - flow[u][w] > 0:
                flow[u][w] += 1
            else:
                flow[w][u] -= 1
            w = u
        value += 1
    seen = set(parent)
    cut = sorted(v for v in nodes if v not in (s, t) and inn(v) in seen and out(v) not in seen)
    reach = sorted(v for v in nodes if out(v) in seen)
    paths = _decompose(flow, s, t, out, inn, value)
    if len(cut) != value:  # pragma: no cover - max-flow/min-cut duality
        raise IsnadError("cut and flow disagree")
    return paths, cut, reach


def _decompose(flow, s, t, out, inn, value) -> list[list[int]]:
    used: dict[tuple, dict[tuple, int]] = defaultdict(lambda: defaultdict(int))
    paths = []
    for _ in range(value):
        path, v = [s], s
        while v != t:
            nxt = min(w for w in flow[out(v)] if w[1] == 0 and flow[out(v)][w] - used[out(v)][w] > 0)
            used[out(v)][nxt] += 1
            v = nxt[0]
            path.append(v)
        paths.append(path)
    return sorted(paths)


def separates(edges: list[tuple[int, int]], cut: list[int], s: int, t: int) -> bool:
    """Python mirror of `checkCut`: t is unreachable from s once the cut is removed."""
    blocked, seen, stack = set(cut) - {t}, {s}, [s]
    while stack:
        u = stack.pop()
        for a, b in edges:
            if a == u and b not in seen and b not in blocked:
                seen.add(b)
                stack.append(b)
    return t not in seen


# ------------------------------------------------------------------ certificates

@dataclass
class Cert:
    name: str
    kind: str                   # narrator | hadith | corpus
    label: str                  # narrator id, hadith reference or "corpus"
    chains: int                 # chains (or chain prefixes) in the bundle
    edges: list[tuple[int, int]]
    source: int
    target: int
    paths: list[list[int]]
    cut: list[int]
    seen: list[int]  # nodes reachable from the source without crossing the cut

    @property
    def vertices(self) -> list[int]:
        """Original ids, renumbered in this order: source, sorted interior, target."""
        inner = sorted({v for e in self.edges for v in e} - {self.source, self.target})
        return [self.source, *inner, self.target]

    @property
    def k(self) -> int:
        return len(self.paths)


def certify(name: str, kind: str, label: str, chains: list[tuple[int, ...]], target: int) -> Cert:
    edges = edges_of(chains)
    paths, cut, reach = max_disjoint(edges, PROPHET, target)
    assert separates(edges, cut, PROPHET, target)
    return Cert(name, kind, label, len(chains), edges, PROPHET, target, paths, cut, reach)


def narrator_bundles(chains: list[Chain]) -> tuple[list[Cert], dict[int, str]]:
    prefixes: dict[int, set[tuple[int, ...]]] = defaultdict(set)
    for c in chains:
        for i, v in enumerate(c.narrators[1:], start=1):
            prefixes[v].add(c.narrators[: i + 1])
    certs, skipped = [], {}
    for t in sorted(prefixes):
        bundle = sorted(prefixes[t])
        if len(bundle) < 2:
            continue
        if any(len(p) == 2 for p in bundle):
            skipped[t] = "heard directly from the Prophet in some chain (adjacent to the source)"
            continue
        certs.append(certify(f"narrator_{t}", "narrator", str(t), bundle, t))
    return certs, skipped


def with_collector(chains: list[tuple[int, ...]]) -> list[tuple[int, ...]]:
    return [c + (COLLECTOR,) for c in chains]


def hadith_bundles(chains: list[Chain]) -> list[Cert]:
    groups: dict[str, list[tuple[int, ...]]] = defaultdict(list)
    for c in chains:
        groups[c.ref].append(c.narrators)
    return [certify("hadith_" + re.sub(r"\W", "_", ref), "hadith", ref, with_collector(sorted(cs)), COLLECTOR)
            for ref, cs in sorted(groups.items()) if len(cs) >= 2]


def corpus_cert(chains: list[Chain]) -> Cert:
    return certify("corpus", "corpus", "corpus", with_collector(sorted(c.narrators for c in chains)), COLLECTOR)


def all_certs(chains: list[Chain]) -> tuple[list[Cert], dict[int, str]]:
    narrators, skipped = narrator_bundles(chains)
    return [*hadith_bundles(chains), *narrators, corpus_cert(chains)], skipped


def grade(k: int) -> str:
    return {0: "unconnected", 1: "gharib", 2: "aziz"}.get(k, "mashhur")


# ------------------------------------------------------------------ rendering

def _lean_list(xs) -> str:
    return "[" + ", ".join(map(str, xs)) + "]"


def lean_cert(c: Cert) -> str:
    idx = {v: i for i, v in enumerate(c.vertices)}
    n = len(c.vertices)
    edges = ", ".join(f"({a}, {b})" for a, b in sorted((idx[a], idx[b]) for a, b in c.edges))
    fam = ", ".join(_lean_list(idx[v] for v in p) for p in c.paths)
    what = {"narrator": f"narrator {c.label} (muslimscholars.info id)",
            "hadith": f"the report {c.label} (sunnah.com), with a virtual collector 0",
            "corpus": "the whole dataset, with a virtual collector 0"}[c.kind]
    if len(c.vertices) <= MAX_LEAN_VERTICES:
        extra = ""
        cut_field = f"cut := {_lean_list(idx[v] for v in c.cut)}"
        checked = "by decide"
        valid_line = "valid := by decide"
        disjoint_line = "disjoint := by decide"
        prefix = ""
        bounded_line = "bounded := by decide"
    else:
        # Larger graphs: the blind closure `decide` exhausts the kernel, so the cut is
        # checked against an explicit reach witness (`checkCutBy_sound`, one pass over E).
        # The decidable-instance chains for the large family still exceed the elaborator's
        # recursion budget even with a raised limit, so these bundles stay Python-only.
        extra = (f"\n\ndef {c.name}_cut : List Nat := {_lean_list(idx[v] for v in c.cut)}"
                 f"\n\ndef {c.name}_seen : List Nat := {_lean_list(idx[v] for v in c.seen)}")
        cut_field = f"cut := {c.name}_cut"
        checked = (f"checkCutBy_sound (E := {c.name}_E) (C := fun v => {c.name}_cut.contains v)\n"
                   f"      (s := 0) (t := {n - 1}) (W := fun v => {c.name}_seen.contains v)\n"
                   f"      (by rfl) (by decide)")
        # `valid` gets explicit membership inversion: the family-level decidable
        # instance synthesized by `decide` exceeds the elaborator's recursion
        # budget, while each path's own `Valid` check compiles shallowly.
        names = ["rfl"] + [f"h{i + 1}" for i in range(1, len(c.paths))]
        cases = "\n".join("    · exact ⟨by decide, rfl, rfl⟩"
                          for _ in c.paths)
        valid_line = ("valid := by\n"
                      "    intro c hc\n"
                      f"    obtain {' | '.join(names)} | hnil := hc\n"
                      + cases + "\n"
                      "    · exact absurd hnil (by simp)")
        disjoint_line = "disjoint := by decide"
        # `bounded` gets the same explicit inversion: the 231-edge decidable
        # instance chain exceeds the elaborator budget, while each edge's own
        # bounds check compiles shallowly.
        names_b = ["rfl"] + [f"h{i + 1}" for i in range(1, len(c.edges))]
        bcases = "\n".join("    · exact ⟨by decide, by decide⟩" for _ in c.edges)
        bounded_line = ("bounded := by\n"
                        "    intro e he\n"
                        f"    obtain {' | '.join(names_b)} | hnil := he\n"
                        + bcases + "\n"
                        "    · exact absurd hnil (by simp)")
        prefix = "set_option maxRecDepth 20000 in\n"
    return prefix + f'''/-- Bundle of {what}: {c.chains} chains, {n} vertices, {len(c.edges)} edges.
Corroboration from the Prophet is exactly **{c.k}** ({grade(c.k)}); the cut is
{_lean_list(c.cut)} in dataset ids. `{c.name}_ids` maps vertex indices back to ids. -/
def {c.name}_ids : List Nat := {_lean_list(c.vertices)}

def {c.name}_E : List (Nat × Nat) := [{edges}]
{extra}

def {c.name} : ExactCert {n} {c.name}_E 0 {n - 1} where
  family := [{fam}]
  {cut_field}
  sizes := rfl
  {valid_line}
  {disjoint_line}
  {bounded_line}
  checked := {checked}
'''

def lean_module(certs: list[Cert], skipped: dict[int, str]) -> str:
    shown = [c for c in certs if len(c.vertices) <= MAX_LEAN_VERTICES]
    held = [c for c in certs if len(c.vertices) > MAX_LEAN_VERTICES]
    body = "\n".join(lean_cert(c) for c in shown)
    names = ", ".join(f"{c.name}.family.length" for c in shown)
    ks = ", ".join(str(c.k) for c in shown)
    corpus_line = "\n".join(
        f"* not certified here: `{c.name}` ({len(c.vertices)} vertices, {len(c.edges)} edges). "
        f"Validity, disjointness and bounds are now checkable by explicit membership inversion, "
        f"and the cut is checkable by `checkCutBy` against an explicit reach witness with the "
        f"boolean `List.all` closure (flat in the edge count) - but that check still exhausts the "
        f"elaborator's recursion budget on the 231-edge membership list, so its value ({c.k}) "
        f"remains computed in Python only (`data/stats/menger.json`)."
        for c in held)
    top = max(shown, key=lambda c: (len(c.vertices), c.name))

    return f'''import Scripture.Core.Provenance.Menger

/-!
# Layer 2 — Exact corroboration certificates for a real isnād dataset (generated)

Generated by `scripts/menger_certs.py` from the Muhaddithat Networks isnād dataset
(github.com/{PIN["repo"]} at `{PIN["commit"][:12]}`, `{PIN["file"]}`, SHA-256
`{PIN["sha256"][:16]}…`). Do not edit by hand. Narrator ids are muslimscholars.info
ids; only derived structure (ids, references, certificates) is reproduced.

Edges point teacher → student. Each certificate is an `ExactCert`: a family of
internally disjoint chains and a cut of the same size, checked by `decide`, so
`ExactCert.maximal` makes the corroboration number exact.

* {sum(c.kind == "hadith" for c in shown)} hadith bundles (reports with several chains, virtual collector `0`);
* {sum(c.kind == "narrator" for c in shown)} narrator bundles (chain prefixes ending at the narrator);
{corpus_line}

{len(skipped)} narrators reached by several chains are adjacent to the Prophet in some chain
(they heard directly), so no interior cut exists for them and they are omitted.

Layer: **L2**.
-/

namespace Scripture.Islamic.Generated.IsnadCerts

open Scripture.Core.Provenance.Menger
open Scripture.Core.Provenance.Corroboration

{body}
/-- The certified corroboration numbers, in the order above. -/
theorem corroboration_numbers : [{names}] = [{ks}] := rfl

/-- Exactness for the largest certified bundle: no interior-disjoint family of valid
chains from the Prophet to the target is larger than {top.k}. -/
theorem {top.name}_exact (fam : List Chain)
    (hval : ∀ c ∈ fam, ∃ c', c = 0 :: c' ∧ Valid {top.name}_E c ∧ c'.getLast? = some {len(top.vertices) - 1})
    (hd : DisjointFamily fam) : fam.length ≤ {top.k} :=
  {top.name}.maximal fam hval hd

end Scripture.Islamic.Generated.IsnadCerts
'''


def stats(certs: list[Cert], skipped: dict[int, str], source_sha: str) -> dict:
    rows = [{"name": c.name, "kind": c.kind, "label": c.label, "chains": c.chains,
             "vertices": len(c.vertices), "edges": len(c.edges), "corroboration": c.k,
             "cut": c.cut, "grade": grade(c.k),
             "mutawatir": {str(tau): c.k >= tau for tau in TAWATUR},
             "in_lean": len(c.vertices) <= MAX_LEAN_VERTICES}
            for c in certs]
    by_kind: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    for r in rows:
        by_kind[r["kind"]][str(r["corroboration"])] += 1
    narr = [r for r in rows if r["kind"] == "narrator"]
    return {
        "schema": "lean-scripture-menger-v1",
        "source": {**PIN, "sha256_seen": source_sha},
        "orientation": "teacher -> student; source = Prophet (id 1); collector 0 is virtual",
        "certificates": rows,
        "distribution": {k: dict(sorted(v.items())) for k, v in sorted(by_kind.items())},
        "narrator_bundles": len(narr),
        "narrator_chains_total": sum(r["chains"] for r in narr),
        "narrator_corroboration_total": sum(r["corroboration"] for r in narr),
        "skipped_adjacent": {str(k): v for k, v in sorted(skipped.items())},
        "in_lean": sum(r["in_lean"] for r in rows),
        "largest_in_lean": max((r for r in rows if r["in_lean"]), key=lambda r: (r["vertices"], r["name"]))["name"],
        "thresholds": list(TAWATUR),
    }


def render(chains: list[Chain], source_sha: str) -> dict[str, str]:
    certs, skipped = all_certs(chains)
    return {"lean": lean_module(certs, skipped),
            "stats": json.dumps(stats(certs, skipped, source_sha), indent=2, sort_keys=True) + "\n"}


def main(argv: list[str], source: Path = SOURCE_CSV, lean_out: Path = LEAN_OUT,
         stats_out: Path = STATS_OUT) -> int:
    if not Path(source).exists():
        print(f"missing {source}: run scripts/menger_certs.py fetch")
        return 2
    sha = file_sha256(source)
    if sha != PIN["sha256"]:
        print(f"pin mismatch: {source} has sha256 {sha}")
        return 1
    texts = render(load_muhaddithat(source), sha)
    outputs = {Path(lean_out): texts["lean"], Path(stats_out): texts["stats"]}
    if "--check" in argv:
        drift = [str(p) for p, text in outputs.items() if not p.exists() or p.read_text(encoding="utf-8") != text]
        print("menger certificates up to date" if not drift else "drift: " + ", ".join(drift))
        return 1 if drift else 0
    for p, text in outputs.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        print(f"wrote {p}")
    return 0
