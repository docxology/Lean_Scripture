# Architecture {#sec:architecture}

## Five layers, one direction of dependency

The library is a single Lake package, `Scripture`, under `lean/`. Lean's core library is its only dependency: there is no Mathlib. A cold build therefore takes under a minute on commodity hardware, and the axiom ledger records only choices made in this repository. The five layers are:

| Layer | Content | Invariant | Modules |
|---|---|---|---|
| **L0** | Canon-parametric corpora, loci, alignments, content addressing | no `sorry`, no custom axiom | {{lean.per_layer.l0.modules}} |
| **L1** | Grammars, morphology, recitation rules, combinatorial indices | no `sorry`, no custom axiom | {{lean.per_layer.l1.modules}} |
| **L2** | Transmission and critical-apparatus graphs | no `sorry`, no custom axiom | {{lean.per_layer.l2.modules}} |
| **L3** | Executable deontic, ritual and legal semantics | no `sorry`, no custom axiom | {{lean.per_layer.l3.modules}} |
| **L4** | Non-classical logics and doctrinal kernels | premises in types, or registered in the ledger | {{lean.per_layer.l4.modules}} |

: The five layers. Module counts are those of the registry in `Scripture/Audit/Layers.lean`.

A module may import only modules of the same or a lower layer. Generic engines live in `Scripture.Core` (`Corpus`, `Provenance`, `Logic`), and tradition modules instantiate them. For example:

- `Scripture.Islamic.Fiqh` (L3) instantiates `Scripture.Core.Logic.Horn` (L3);
- `Scripture.Buddhist.Catuskoti` (L4) instantiates `Scripture.Core.Logic.FDE` (L4).

## Gates that run inside the kernel build

The design brief calls for four CI gates. We moved three of them *into the kernel build*, so a violation is a build failure rather than a lint warning. `Scripture.Audit.Check` imports every content module and runs two commands written as Lean metaprograms:

- `#scripture_dag_gate` (Gate 0) reads the module headers in the environment. It requires every `Scripture.*` module to be registered in a layer, and no import to reach a higher layer.
- `#scripture_axiom_gate` (Gates 2–3) runs `Lean.collectAxioms` on every declaration of every registered module. Lean's foundational axioms (`propext`, `Quot.sound`, `Classical.choice`) are allowed everywhere. A registered confessional axiom is allowed only in Layer 4. `sorryAx` is allowed only in the one declaration named in the registry. That declaration must keep using it, so the open goal cannot be closed or moved without updating the ledger. Anything else fails the build.

On the release described here, the gates report:

```
Gate 0 ok: {{lean.modules.n}} registered modules, imports respect the layer order
Gates 2–3 ok: {{lean.declarations_raw}} declarations audited; sorryAx confined to
  [Scripture.Biblical.Theology.Eschatology.revelation_22_20]
```

We tested the gates by adding, to the L1 module `Scripture.Oral.Ifa`, a `sorry`-proved theorem, an unregistered axiom, and a theorem that uses that axiom. The build failed and named all three declarations. Gate 1 (deterministic ingestion) and Gate 4 (candidate acceptance) live in Python because they concern files and external proposals (see *Verification and cognitive security*).

## Where everything lives: the repository layout

The repository follows the docxology template's standalone-project convention:

```
lean/                  Lake package (lakefile.lean, lean-toolchain = v4.35.0)
  Scripture/Core/      Corpus/, Provenance/, Logic/  — generic engines
  Scripture/{Biblical,Talmudic,Islamic,Vedic,NavyaNyaya,Buddhist,Jain,Chinese,Oral}/
  Scripture/Audit/     Layers.lean, Gate.lean, Check.lean
lean/Reports/          Ledger, Stats, Export (report printers; lake env lean)
data/upstream/         pinned sample snapshot; sources.yaml + lock for the shards
data/corpus/           sample.bin + MANIFEST.sha256; shards/ (five pinned-upstream blobs)
data/gate4/            Gate 4 candidates, log.jsonl, summary.json; llm/ (blind proposals)
data/upstream/benzmuller2026/  vendored sources of the ported 30-theory dataset (CC BY 4.0)
data/stats/            declaration statistics, domain exports, summary (generated, checked)
src/ scripts/ tests/   Python orchestration (no theorem content)
agda/                  Cubical Agda bridge for Navya-Nyāya and the Panday–Ghosh port (--cubical --safe)
docs/                  PREMISES, AXIOM_LEDGER, FORMALIZATION_MAP, CITATION_AUDIT
docs/manuscript/       this paper (rendered by the docxology template)
```

The Python layer only orchestrates Lake, ingests corpora, regenerates the ledger, the formalization map and the statistics, draws the figures, and checks proposed formalizations. Its {{python.tests}} tests reach {{python.coverage}} branch coverage of `src/` without mocks. Wherever a test can, it calls the real `lake`.
