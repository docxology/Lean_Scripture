"""Kernel-checked flow decomposition of the whole-corpus Menger value.

The corpus graph (all Muhaddithat chains, Prophet → virtual collector) has
106 vertices and 231 edges.  Its corroboration — the maximum number of
internally vertex-disjoint chains, equal by Menger's theorem to the minimum
interior vertex cut — is 13, but that value is not kernel-certified by
`menger_certs`: `decide` on the full `ExactCert` exhausts memory above about
30 vertices, because `checkCut` computes an n-round reachability closure.

This module produces a certificate the kernel *can* check: a **checked flow
decomposition**.  The decomposed paths and the cut are data, and every side
condition is checked:

* each path is a valid chain from the Prophet to the collector, following
  attested edges, with no repeated vertex;
* the paths are internally vertex-disjoint;
* the cut separates the Prophet from the collector;
* the flow *saturates* the cut: every path meets the cut in exactly one
  narrator, and the 13 paths meet the 13 cut narrators bijectively.

For the kernel, reachability is certified *without computing it*.  The set
`reachSet` of vertices reachable from the Prophet without passing through the
cut is emitted as a witness (12 vertices on the corpus graph).  The Lean
module checks only three small `decide` facts — the source is in the witness,
every attested edge leaving the witness lands in the cut or back in the
witness (closure), and the collector is outside the witness — and proves by
induction on the closure rounds that the collector is never reached.  Hence
`checkCut = true`, `ExactCert.maximal` applies, and the corroboration is
exactly 13.  No `decide` runs the n-round closure, so the 106-vertex graph is
within the kernel budget.

Data: the pinned Muhaddithat Networks isnād dataset (see `menger_certs.PIN`).
The repository carries no licence file; only derived, factual structure is
committed.
"""

from __future__ import annotations

import json
from pathlib import Path

import menger_certs as mc
from menger_certs import Chain, IsnadError

ROOT = mc.ROOT
LEAN_OUT = ROOT / "lean" / "Scripture" / "Islamic" / "Generated" / "CorpusFlow.lean"
STATS_OUT = ROOT / "data" / "stats" / "corpus_flow.json"


class DecompositionError(IsnadError):
    """Raised when a computed flow decomposition fails its verification."""


# ------------------------------------------------------------------ witness set

def reachable_without_cut(edges: list[tuple[int, int]], cut: list[int], s: int, t: int) -> list[int]:
    """Vertices reachable from `s` once the cut is removed (the kernel's witness set)."""
    blocked = set(cut) - {t}
    seen, stack = {s}, [s]
    while stack:
        u = stack.pop()
        for a, b in edges:
            if a == u and b not in seen and b not in blocked:
                seen.add(b)
                stack.append(b)
    return sorted(seen)


# ------------------------------------------------------------------ decomposition

def certificate(chains: list[Chain]) -> mc.Cert:
    """The corpus certificate: max-flow decomposition of all chains into disjoint paths."""
    return mc.corpus_cert(chains)


def verify(cert: mc.Cert) -> dict:
    """Verify the decomposition; raise `DecompositionError` on any violation.

    Checks: paths are valid simple s–t chains; their interiors are pairwise
    disjoint; paths, cut and value agree in size; the cut separates; each path
    meets the cut exactly once and the cut is saturated bijectively; and the
    witness set (vertices reachable without the cut) excludes the collector.
    """
    s, t = cert.source, cert.target
    edges = set(cert.edges)
    for i, p in enumerate(cert.paths):
        if len(p) < 2 or p[0] != s or p[-1] != t:
            raise DecompositionError(f"path {i} is not an s–t chain: {p}")
        if len(set(p)) != len(p):
            raise DecompositionError(f"path {i} repeats a vertex: {p}")
        if any((a, b) not in edges for a, b in zip(p, p[1:])):
            raise DecompositionError(f"path {i} uses an unattested edge: {p}")
    seen: set[int] = set()
    for i, p in enumerate(cert.paths):
        for v in p[1:-1]:
            if v in seen:
                raise DecompositionError(f"paths share interior vertex {v} (path {i})")
            if v in (s, t):
                raise DecompositionError(f"endpoint {v} appears as an interior vertex (path {i})")
            seen.add(v)
    if not (len(cert.paths) == len(cert.cut) == cert.k):
        raise DecompositionError("paths, cut and value disagree in size")
    if not mc.separates(cert.edges, cert.cut, s, t):
        raise DecompositionError("the cut does not separate source from target")
    cutset = set(cert.cut)
    hits = []
    for p in cert.paths:
        interior_hits = [v for v in p[1:-1] if v in cutset]
        if len(interior_hits) != 1:
            raise DecompositionError(f"path meets the cut {len(interior_hits)} times: {p}")
        hits.append(interior_hits[0])
    if sorted(hits) != sorted(cutset):
        raise DecompositionError("the paths do not saturate the cut bijectively")
    reachset = reachable_without_cut(cert.edges, cert.cut, s, t)
    if t in reachset:
        raise DecompositionError("the collector is reachable without the cut")
    return {"reachset": reachset, "cut_hits": hits,
            "checks": ["paths_valid", "interior_disjoint", "sizes_match",
                       "cut_separates", "cut_saturated", "witness_set"]}


# ------------------------------------------------------------------ rendering

def _lean_list(xs) -> str:
    return "[" + ", ".join(map(str, xs)) + "]"


def _wrap(items: list[str], width: int = 94, cont: str = "  ") -> str:
    """A Lean list literal wrapped across lines, tokens kept whole."""
    if not items:
        return "[]"
    lines, cur = [], "["
    for i, it in enumerate(items):
        tok = it if i == len(items) - 1 else it + ","
        if cur == "[":
            cur = "[ " + tok
        elif len(cur) + 1 + len(tok) <= width:
            cur += " " + tok
        else:
            lines.append(cur)
            cur = cont + tok
    lines.append(cur + " ]")
    return "\n".join(lines)


def lean_module(cert: mc.Cert, reachset: list[int], source_sha: str) -> str:
    n = max(cert.vertices) + 1
    edges = _wrap([f"({a}, {b})" for a, b in cert.edges])
    fam = "\n".join(("  [ " if i == 0 else "  , ") + _lean_list(p)
                    for i, p in enumerate(cert.paths))
    k = cert.k
    return f'''import Scripture.Core.Provenance.Menger

/-!
# Layer 2 — Kernel-checked flow decomposition of the whole-corpus Menger value (generated)

Generated by `scripts/corpus_flow.py` from the Muhaddithat Networks isnād dataset
(github.com/{mc.PIN["repo"]} at `{mc.PIN["commit"][:12]}`, `{mc.PIN["file"]}`, SHA-256
`{mc.PIN["sha256"][:16]}…`). Do not edit by hand. Narrator ids are muslimscholars.info
ids; only derived structure (ids, references, certificates) is reproduced.

Edges point teacher → student; the source is the Prophet (id {mc.PROPHET}) and the
collector (id {mc.COLLECTOR}) is virtual. The corpus graph of all {cert.chains} chains has
{len(cert.vertices)} vertices and {len(cert.edges)} edges — above the 30-vertex budget of
`IsnadCerts`, where `decide` on the full `ExactCert` exhausts memory because
`checkCut` computes an n-round reachability closure.

The certificate here is a *checked flow decomposition*. The {k} paths and the {k}-vertex
minimum cut are data.  Reachability is certified without computing it: `reachSet`
lists the {len(reachset)} vertices reachable from the Prophet without passing through the
cut, and the induction `iter_in` shows that every node the closure iteration can
reach lies in it.  The collector is outside `reachSet`, so `checkCut = true`, and
`ExactCert.maximal` makes the corroboration **{k}** exact.  Each path meets the cut in
exactly one narrator, so the decomposed flow saturates the cut bijectively.

Layer: **L2**.
-/

namespace Scripture.Islamic.Generated.CorpusFlow

open Scripture.Core.Provenance.Menger
open Scripture.Core.Provenance.Corroboration

/-- The source: the Prophet (muslimscholars.info id {mc.PROPHET}). -/
def src : Nat := {mc.PROPHET}

/-- The target: the virtual collector. -/
def tgt : Nat := {mc.COLLECTOR}

/-- Node range: every vertex id is below `n`. -/
def n : Nat := {n}

/-- The {len(cert.edges)} attested transmission edges (teacher → student) of the corpus graph. -/
def E : List (Nat × Nat) :=
{edges}

/-- The decomposed flow: {k} internally vertex-disjoint Prophet → collector paths. -/
def family : List Chain :=
{fam}
  ]

/-- The minimum interior vertex cut: the {k} narrators whose removal separates the
Prophet from the collector. -/
def cut : List Nat := {_lean_list(cert.cut)}

/-- Vertices reachable from the Prophet without passing through the cut. -/
def reachSet : List Nat := {_lean_list(reachset)}

/-- The source lies in the reachability witness. -/
theorem sReach : src ∈ reachSet := by decide

/-- The collector lies outside the reachability witness. -/
theorem tNotReach : tgt ∉ reachSet := by decide

/-- The collector lies outside the cut: an interior cut never contains the target. -/
theorem tNotCut : tgt ∉ cut := by decide

/-- Closure: every attested edge leaving the witness set lands in the cut or back
in the witness set. -/
theorem closed : ∀ e ∈ E, e.1 ∈ reachSet → e.2 ∈ cut ∨ e.2 ∈ reachSet := by
  set_option maxRecDepth 4000 in
  decide

/-- **The witness set absorbs the closure iteration.**  If `R` reaches only
witness nodes, then every node reached by `k` rounds of the closure step
(which blocks the cut and never blocks the target) is a witness. -/
theorem iter_in : ∀ (k : Nat) (R : Nat → Bool),
    (∀ w, R w = true → w ∈ reachSet) →
    ∀ v, iter E (fun w => cut.contains w) tgt k R v = true → v ∈ reachSet := by
  intro k
  induction k with
  | zero =>
    intro R hR v h
    exact hR v h
  | succ k ih =>
    intro R hR v h
    have hpre : ∀ w, step E (fun w => cut.contains w) tgt R w = true → w ∈ reachSet := by
      intro w hw
      simp only [step, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hw
      rcases hw with hw | ⟨e, he, ⟨heq, hrw⟩, hcl⟩
      · exact hR w hw
      · have he1 : e.1 ∈ reachSet := hR e.1 hrw
        rcases closed e he he1 with hc | hcr
        · have hwcut : w ∈ cut := by rw [← heq]; exact hc
          rcases hcl with hnc | hvt
          · have htrue : cut.contains w = true := List.elem_eq_true_of_mem hwcut
            rw [htrue] at hnc
            exact absurd hnc (by decide)
          · have hclosed : tgt ∈ cut ∨ tgt ∈ reachSet := by
              rw [← hvt, ← heq]
              exact closed e he he1
            rcases hclosed with hc0 | hr0
            · exact absurd hc0 tNotCut
            · exact absurd hr0 tNotReach
        · rw [← heq]; exact hcr
    exact ih (step E (fun w => cut.contains w) tgt R) hpre v h

/-- The collector is never reached, in any number of closure rounds. -/
theorem not_reached : ∀ k,
    iter E (fun w => cut.contains w) tgt k (fun w => w == src) tgt = false := by
  intro k
  have hpre : ∀ w, (fun w => w == src) w = true → w ∈ reachSet := by
    intro w hw
    have hws : w = src := by simpa using hw
    rw [hws]
    exact sReach
  cases h : iter E (fun w => cut.contains w) tgt k (fun w => w == src) tgt with
  | false => rfl
  | true => exact absurd (iter_in k (fun w => w == src) hpre tgt h) tNotReach

/-- The cut checker accepts: the collector is unreachable once the cut is removed. -/
theorem checked : checkCut n E cut src tgt = true := by
  unfold checkCut
  have hr : reach n E (fun w => cut.contains w) tgt src tgt = false := by
    show iter E (fun w => cut.contains w) tgt n (fun w => w == src) tgt = false
    exact not_reached n
  rw [hr]
  rfl

/-- The corpus certificate: {k} disjoint Prophet → collector paths and a checked
minimum cut of the same size. -/
def corpusCert : ExactCert n E src tgt where
  family := family
  cut := cut
  sizes := rfl
  valid := by decide
  disjoint := by decide
  bounded := by
    set_option maxRecDepth 4000 in
    decide
  checked := checked

/-- The certified corroboration of the whole corpus: the decomposed flow has
exactly {k} paths, saturating a cut of exactly {k} narrators. -/
theorem corroboration : family.length = {k} ∧ cut.length = {k} := ⟨rfl, rfl⟩

/-- **Exactness.** No internally vertex-disjoint family of valid Prophet →
collector chains has more than {k} members: {k} is the exact corroboration of
the whole corpus. -/
theorem corpus_exact (fam : List Chain)
    (hval : ∀ c ∈ fam, ∃ c', c = src :: c' ∧ Valid E c ∧ c'.getLast? = some tgt)
    (hd : DisjointFamily fam) : fam.length ≤ {k} :=
  corpusCert.maximal fam hval hd

end Scripture.Islamic.Generated.CorpusFlow
'''


def stats(cert: mc.Cert, reachset: list[int], cut_hits: list[int], source_sha: str) -> dict:
    return {
        "schema": "lean-scripture-corpus-flow-v1",
        "source": {**mc.PIN, "sha256_seen": source_sha},
        "orientation": "teacher -> student; source = Prophet (id 1); collector 0 is virtual",
        "graph": {"chains": cert.chains, "vertices": len(cert.vertices), "edges": len(cert.edges)},
        "corroboration": cert.k,
        "grade": mc.grade(cert.k),
        "mutawatir": {str(tau): cert.k >= tau for tau in mc.TAWATUR},
        "decomposition": {
            "paths": cert.paths,
            "cut": cert.cut,
            "cut_hits": cut_hits,
            "reachset": reachset,
            "reachset_size": len(reachset),
        },
        "kernel_certificate": {
            "module": "Scripture.Islamic.Generated.CorpusFlow",
            "exactness": "Scripture.Islamic.Generated.CorpusFlow.corpus_exact",
            "value": "Scripture.Islamic.Generated.CorpusFlow.corroboration",
            "method": "checked flow decomposition; reachability certified by a witness set, "
                      "no decide on the n-round closure",
        },
        "thresholds": list(mc.TAWATUR),
    }


def render(chains: list[Chain], source_sha: str) -> dict[str, str]:
    cert = certificate(chains)
    report = verify(cert)
    return {"lean": lean_module(cert, report["reachset"], source_sha),
            "stats": json.dumps(stats(cert, report["reachset"], report["cut_hits"], source_sha),
                                indent=2, sort_keys=True) + "\n"}


def main(argv: list[str], source: Path = mc.SOURCE_CSV, lean_out: Path = LEAN_OUT,
         stats_out: Path = STATS_OUT) -> int:
    if not Path(source).exists():
        print(f"missing {source}: run scripts/menger_certs.py fetch")
        return 2
    sha = mc.file_sha256(source)
    if sha != mc.PIN["sha256"]:
        print(f"pin mismatch: {source} has sha256 {sha}")
        return 1
    texts = render(mc.load_muhaddithat(source), sha)
    outputs = {Path(lean_out): texts["lean"], Path(stats_out): texts["stats"]}
    if "--check" in argv:
        drift = [str(p) for p, text in outputs.items() if not p.exists() or p.read_text(encoding="utf-8") != text]
        print("corpus flow certificate up to date" if not drift else "drift: " + ", ".join(drift))
        return 1 if drift else 0
    for p, text in outputs.items():
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(text, encoding="utf-8")
        print(f"wrote {p}")
    return 0