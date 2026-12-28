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

::: {.definition #def:layer-discipline title="Layer discipline, Gate 0"}
Let $\ell(M)\in\{0,\dots,4\}$ be the layer that `Scripture/Audit/Layers.lean` assigns to module $M$. The library satisfies *layer discipline* when every `Scripture.*` module has a layer and every import $M \to N$ satisfies $\ell(N) \le \ell(M)$. `#scripture_dag_gate` decides this from the module headers in the environment.
:::

::: {.definition #def:axiom-gate title="Premise discipline, Gates 2–3"}
Let $\mathcal{F} = \{$`propext`, `Quot.sound`, `Classical.choice`$\}$, let $\mathcal{R}$ be the registered confessional axioms and $\mathcal{S}$ the `sorryAx` allowance. A declaration $d$ in layer $\ell$ satisfies *premise discipline* when $\mathrm{axioms}(d) \subseteq \mathcal{F}$ for $\ell \le 3$, and $\mathrm{axioms}(d) \subseteq \mathcal{F} \cup \mathcal{R} \cup \mathcal{S}$ for $\ell = 4$. The allowance is empty, $\mathcal{S} = \emptyset$: no declaration may depend on `sorryAx` anywhere in the library. A claim no derivation can reach — the eschaton is the running example — therefore enters only as an explicit hypothesis in a theorem's type, never as a fake proof; the kernel then certifies the claim's logical status instead (`promise_not_forced`, `promise_consistent`). `#scripture_axiom_gate` computes $\mathrm{axioms}(d)$ with `Lean.collectAxioms` for every declaration of every registered module.
:::

Both gates run on every build ([@def:layer-discipline] and [@def:axiom-gate]); anything else fails it.

The gates report the following results for the current snapshot.

```
Gate 0 ok: {{lean.modules.n}} registered modules, imports respect the layer order
Gates 2–3 ok: {{lean.declarations_raw}} declarations audited; no sorryAx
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
data/corpus/           sample.bin + MANIFEST.sha256; shards/ (the pinned corpus blobs, each with .loci and .manifest)
data/gate4/            Gate 4 candidates, log.jsonl, summary.json; llm/ (blind proposals)
data/upstream/benzmuller2026/  vendored sources of the ported 30-theory dataset (CC BY 4.0)
data/stats/            declaration statistics, domain exports, summary (generated, checked)
src/ scripts/ tests/   Python orchestration (no theorem content)
agda/                  Cubical Agda bridge for Navya-Nyāya and the Panday–Ghosh port (--cubical --safe)
docs/                  PREMISES, AXIOM_LEDGER, FORMALIZATION_MAP, CITATION_AUDIT
docs/manuscript/       this paper (rendered by the docxology template)
```

The Python layer only orchestrates Lake, ingests corpora, regenerates the ledger, the formalization map and the statistics, draws the figures, and checks proposed formalizations. Its {{python.tests}} tests reach {{python.coverage}} branch coverage of `src/` without mocks. Wherever a test can, it calls the real `lake`.
