# Lean Scripture — contributor handoff

For anyone, human or agent, who will clone the repository and carry the work on. Read this file first, then [`../AGENTS.md`](../AGENTS.md) (the invariants) and [`../TODO.md`](../TODO.md) (the open items). The release history is in [`../CHANGELOG.md`](../CHANGELOG.md).

---

## 1. Snapshot

<!-- facts
| Item | Value |
|---|---|
| Repository | <{{release.repository}}> |
| Last published release | {{release.version}} · concept DOI [{{release.concept_doi}}](https://doi.org/{{release.concept_doi}}) · version DOI [{{release.version_doi}}](https://doi.org/{{release.version_doi}}) |
| Lean | `leanprover/lean4:{{toolchain.lean}}`. No Mathlib and no dependencies. |
| Registered modules | {{lean.modules.n}} (L0 {{lean.per_layer.l0.modules}} · L1 {{lean.per_layer.l1.modules}} · L2 {{lean.per_layer.l2.modules}} · L3 {{lean.per_layer.l3.modules}} · L4 {{lean.per_layer.l4.modules}}) in `lean/Scripture/Audit/Layers.lean` |
| Gate output | `Gate 0 ok: {{lean.modules.n}} registered modules` · `Gates 2–3 ok: {{lean.declarations_raw}} declarations audited; no sorryAx` |
| Lean size | {{lean.files}} files, {{lean.lines}} lines, {{lean.theorems}} named theorems, {{lean.examples}} examples |
| Trusted extras | One registered axiom (`Scripture.Biblical.Theology.Creation.fiat_creation`) and no `sorry`. The eschaton is carried as an explicit hypothesis (`Promise.witnessed`). Nothing else is allowed. |
| Corpora | {{shards.count.n}} pinned shards, {{shards.units}} stored rows, {{shards.distinct}} distinct addresses ({{shards.source_units}} source units) |
| Python | {{python.tests}} tests, {{python.coverage}} branch coverage of `src/` (floor 90%) |
| Formalization map | {{fmap.claims}} claims (`docs/FORMALIZATION_MAP.md`) |
| Agda bridge | `agda/` (`--cubical --safe`), Agda {{toolchain.agda}}, cubical `{{toolchain.cubical}}` |
-->
| Item | Value |
|---|---|
| Repository | <https://github.com/docxology/Lean_Scripture> |
| Last published release | 0.3.0 · concept DOI [10.5281/zenodo.25168404](https://doi.org/10.5281/zenodo.25168404) · version DOI [10.5281/zenodo.25168405](https://doi.org/10.5281/zenodo.25168405) |
| Lean | `leanprover/lean4:v4.35.0`. No Mathlib and no dependencies. |
| Registered modules | 193 (L0 9 · L1 22 · L2 9 · L3 85 · L4 68) in `lean/Scripture/Audit/Layers.lean` |
| Gate output | `Gate 0 ok: 193 registered modules` · `Gates 2–3 ok: 22298 declarations audited; no sorryAx` |
| Lean size | 197 files, 91,559 lines, 4,287 named theorems, 81 examples |
| Trusted extras | One registered axiom (`Scripture.Biblical.Theology.Creation.fiat_creation`) and no `sorry`. The eschaton is carried as an explicit hypothesis (`Promise.witnessed`). Nothing else is allowed. |
| Corpora | 26 pinned shards, 96,596 stored rows, 96,593 distinct addresses (97,783 source units) |
| Python | 411 tests, 96.3% branch coverage of `src/` (floor 90%) |
| Formalization map | 795 claims (`docs/FORMALIZATION_MAP.md`) |
| Agda bridge | `agda/` (`--cubical --safe`), Agda 2.8.0, cubical `v0.9` |
<!-- /facts -->

---

## 2. Set up

```bash
git clone https://github.com/docxology/Lean_Scripture
cd Lean_Scripture
```

**Lean.** Install [elan](https://github.com/leanprover/elan); it reads `lean/lean-toolchain`.

```bash
cd lean && lake build          # compiles everything and runs the kernel gates (Scripture.Audit.Check)
```

**Python**, with uv and the lockfile:

```bash
uv sync --locked --extra dev
```

```bash
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

**Pinned upstream caches** go in the gitignored `.cache/` (about 550 MB):

```bash
uv run --locked --extra dev python scripts/corpora.py fetch        # every shard's sources, lock-verified
```

```bash
uv run --locked --extra dev python scripts/menger_certs.py fetch   # the pinned isnād dataset
```

**Agda**, needed only for the bridge. The pins (release archive digest and cubical commit) are in `data/toolchain.yaml`:

```bash
python3 scripts/agda_check.py --agda /path/to/agda --cubical /path/to/cubical
```

**Rendering** uses a separate checkout of [docxology/template](https://github.com/docxology/template), with pandoc, a XeLaTeX distribution that includes `fvextra`, and the DejaVu fonts. The link name in `projects/working/` must equal the project checkout's basename:

```bash
ln -s "$(realpath ../Lean_Scripture)" /path/to/template/projects/working/Lean_Scripture
```

```bash
uv run --locked --extra dev python scripts/figures.py                   # figures first
```

```bash
uv run --locked --extra dev python scripts/manuscript_vars.py --inject  # resolved copy for the HTML (see §5)
```

```bash
cd /path/to/template && uv run --locked python scripts/pipeline/stage_03_render.py --project working/Lean_Scripture
```

```bash
cd /path/to/template && uv run --locked python scripts/pipeline/stage_04_validate.py --project working/Lean_Scripture
```

```bash
rm -rf output/manuscript    # the injected copy; never leave it stale
```

The PDF goes to `output/pdf/Lean_Scripture_combined.pdf`. `output/` is gitignored and holds the figures, PDF, HTML and reports.

---

## 3. Repository map

```
lean/Scripture/          registered modules; directories = traditions:
  Core/ (Corpus, Provenance, Logic, Calendar)  Biblical/ (+ Theology/, Theology/Notes/ = the Benzmüller port,
  Generated/)  Talmudic/  Judaic/  Islamic/ (+ Generated/)  Vedic/  NavyaNyaya/  Buddhist/  Jain/  Chinese/
  Christian/  Stoic/  Sikh/  Oral/  Generated/ (accepted Gate-4 round)  Audit/ (Layers, Gate, Check)
lean/Reports/            Stats.lean, Export.lean, Ledger.lean: printers run with `lake env lean`, not part of the library
src/                     Python logic (no theorem content); scripts/ are thin wrappers
data/                    evidence.json, stats/, gate4/, corpus/ (sample + shards/), upstream/ (pins, lock, vendored
                         CC BY 4.0 sources with notices), domain_facts.yaml, formalism_claim_ledger.yaml, toolchain.yaml
docs/                    AXIOM_LEDGER, FORMALIZATION_MAP, PREMISES, CITATION_AUDIT, FINDINGS (generated or audited)
docs/manuscript/         00–09, S01, S02, 99 + GA1–GA3 (graphical abstracts), config.yaml, preamble.md,
                         manuscript_vars.yaml (generated), references.bib
agda/                    Cubical Agda: NavyaNyaya/ bridge + PandayGhosh/ port; Everything.agda
.github/workflows/       ci.yml (main gates) + agda.yml (bridge)
```

### Scripts and generated files (never hand-edit a generated file)

| Script | Writes | Check |
|---|---|---|
| `scripts/ingest.py` | `data/corpus/` sample, `lean/.../Generated/Sample.lean` | `--check` |
| `scripts/corpora.py fetch\|build\|check` | `data/corpus/shards/*`, `data/upstream/sources.lock.json` | `check` |
| `scripts/apparatus_gen.py` | `lean/Scripture/Biblical/Generated/ApparatusJohn.lean`, `data/stats/apparatus.json` | `--check` |
| `scripts/menger_certs.py fetch` / (none) | `lean/Scripture/Islamic/Generated/IsnadCerts.lean`, `data/stats/menger.json` | `--check` |
| `scripts/mis_certs.py`, `scripts/corpus_flow.py` | `lean/Scripture/Islamic/Generated/{IsnadMIS,CorpusFlow}.lean`, `data/stats/{mis,corpus_flow}.json` | `--check` |
| `scripts/notes_port_check.py --write` | `lean/Scripture/Biblical/Theology/Notes/*.lean`, `data/stats/notes_port.json` | `--check`, `--lean` |
| `scripts/gate4_log.py [--set llm|llm2]`, `scripts/gate4_loop.py` | `data/gate4/**/log.jsonl`, `summary.json` | `--check` |
| `scripts/axiom_ledger.py` | `docs/AXIOM_LEDGER.md` | `--check` |
| `scripts/formalization_map.py` | `docs/FORMALIZATION_MAP.md` (from `CLAIMS` in `src/formalization_map.py`) | `--check` |
| `scripts/stats.py` | `data/stats/{declarations,domain}.jsonl`, `summary.json` (runs `Reports/Stats.lean` and `Export.lean`) | `--check` |
| `scripts/readings.py` | `docs/readings.html` from Lean exports and reviewed source notes | `--check` |
| `scripts/evidence.py [--with-tests]` | `data/evidence.json` (measured; `--with-tests` adds pytest and coverage) | `--check` |
| `scripts/refresh_hydrated_manuscript.py` | `docs/manuscript/hydrated/` after injection | `--check` regenerates independently in a temporary directory |
| `scripts/manuscript_vars.py` | `docs/manuscript/manuscript_vars.yaml`, `data/formalism_claim_ledger.yaml`; `--inject` writes `output/manuscript/` | `--check` (also lints literal numbers) |
| `scripts/doc_facts.py` | the generated fact blocks in `README.md`, `docs/FINDINGS.md` and this file | `--check` |
| `scripts/release_stats.py` | `data/stats/releases.json` (every earlier release tag, read with git plumbing) | `--check` |
| `scripts/figures.py` | `output/figures/*` + `figure_registry.json` (not committed) | none |
| `scripts/check_layers.py` | nothing (Gate 0 source mirror, PREMISES sync) | itself |
| `scripts/build_manifest.py` | `MANIFEST_SHA256.txt` | `--check` |
| `scripts/check_candidate.py <file>` | nothing (Gate 4, one candidate) | itself |
| `scripts/agda_check.py` | nothing | itself |

---

## 4. Invariants (enforced by `lake build` and CI)

1. **Layers.** Every module under `lean/Scripture/` except `Audit/` is registered in `Layers.lean`. An import never climbs a layer.
2. **Axioms.**
   - L0–L3 may use only `propext`, `Quot.sound` and `Classical.choice`.
   - L4 may also use the registered axiom.
   - `sorryAx` is allowed nowhere: the allowance list is empty and the gate fails the build on any occurrence.
   - A new premise is a **hypothesis or class binder**, never an `axiom`. The Benzmüller port turned every source axiom into a class.
3. **Adding a module.** Do all four steps:
   - Register it in `Layers.lean`.
   - Import it in both `lean/Scripture/Audit/Check.lean` and `lean/Scripture.lean`.
   - Add claims to `CLAIMS` in `src/formalization_map.py`.
   - Regenerate (§6).
4. **Numbers.** Every measured number in the paper is a `{{…}}` placeholder that resolves from `manuscript_vars.yaml`, which `src/manuscript_vars.py` builds from data only. Reference constants (verse, sūtra, year, theorem numbers) are literals but must be registered in `data/domain_facts.yaml` with the Lean declaration or bib key that backs them. `manuscript_vars.py --check` fails on a measured literal. The counts in `README.md`, `docs/FINDINGS.md` and this file sit in generated fact blocks (`scripts/doc_facts.py`): edit a block's template in its HTML comment, never its rendered text.
5. **Tests.** No mocks; the real `lake` is used. Coverage of `src/` must be at least 90%. The figure-registry test requires every registered `fig:` label to appear in the manuscript.

---

## 5. Manuscript conventions (template-specific)

- **Formalisms** use the template's formalism blocks: `::: {.theorem #thm:x title="\texttt{Lean.name}"}` … `:::`, likewise `.proposition`, `.definition`, `.corollary`, `.example`, `.axiom` and `.claim`. Reference them as `[@thm:x]`, never "Theorem [@thm:x]", which prints "Theorem Theorem n". Every label must appear in `data/formalism_claim_ledger.yaml`, which is generated; Stage 04 otherwise rejects the paper.
- **Equations** use `\begin{equation}\label{eq:…}` … `\end{equation}`, numbered within sections. The template's MathJax has no AMS tags, so the HTML is unnumbered; cite the enclosing formalism, not the equation.
- **No pandoc-crossref** is installed. `[@fig:…]` and `[@eq:…]` render as "[?]", so write "shown below" or name the figure instead.
- **Graphical abstracts** are set by `config.yaml` → `paper.frontmatter`. Each file must be exactly `# Heading {.unnumbered .unlisted}` followed by one `![caption](../../output/figures/x.png){#fig:label width=…}`, and must fit one page.
- **The cover** is set by `paper.cover.image: output/figures/cover.png` and needs a non-empty `alt`. It is generated by `fig_cover` in `src/figures.py`. The cover prints the concept DOI from `publication.doi`.
- **Links and margins** are set in `docs/manuscript/preamble.md`: 1.5 cm margins and uniform red links.
- **HTML ignores `manuscript_vars.yaml`.** Run `scripts/manuscript_vars.py --inject` before Stage 03, then delete `output/manuscript/`.
- **Dotted `\texttt` in math** (for example `\texttt{Blob.verify\_sound}`) is rewritten by the template into a macro that fails in math mode. Use undotted names in math.
- **Floats in data YAML** are registered by Stage 04 with only 6 significant digits. In strict table rows, put identifiers such as arXiv ids in code spans.
- **Stage 04 scans** `data/**/*.json` and `data/**/*.yaml` as evidence.
- **Build named targets while a module is half-written.** The library glob compiles everything under `lean/Scripture/`; use `lake build Scripture.Audit.Check` or `lake env lean <file>` until the module compiles.

---

## 6. Full regeneration and verification (in this order)

```bash
(cd lean && lake build)                                         # gates
uv run --locked python scripts/axiom_ledger.py
uv run --locked python scripts/check_layers.py
uv run --locked python scripts/formalization_map.py
uv run --locked python scripts/stats.py
uv run --locked --extra dev python scripts/readings.py
# Tests check these generated files before they can supply fresh Python counts.
uv run --locked --extra dev python scripts/evidence.py
uv run --locked --extra dev python scripts/manuscript_vars.py
uv run --locked --extra dev python scripts/doc_facts.py
uv run --locked --extra dev python scripts/evidence.py --with-tests
uv run --locked --extra dev python scripts/manuscript_vars.py --inject
uv run --locked --extra dev python scripts/refresh_hydrated_manuscript.py
uv run --locked --extra dev python scripts/doc_facts.py
uv run --locked python scripts/release_stats.py
uv run --locked --extra dev python scripts/figures.py
# Stage any newly added source and data files first. The manifest uses git ls-files.
uv run --locked python scripts/build_manifest.py
```

Then run the drift checks CI runs (listed in [`README.md`](README.md#lean-and-python)), render and validate (§2). Any change to `src/candidate_gate.py` requires `gate4_log.py`, `gate4_log.py --set llm`, `gate4_log.py --set llm2` and `gate4_loop.py` to be rerun.

---

## 7. Contributing

- Work on a branch and open a pull request against `main`; CI (`build-and-audit`, `cubical-bridge`) must pass.
- Lean and Agda builds are memory-hungry. Run at most one package-wide `lake build` at a time, and never while another process is writing modules.
- A release bumps `pyproject.toml`, `CITATION.cff`, `docs/manuscript/config.yaml` (`paper.version` and the `publication` block) and `CHANGELOG.md` together, then regenerates (§6). The concept DOI stays fixed; each release gets a new version DOI on Zenodo.

---

## 8. Upstream sources

- GRETIL and CText are not reachable from the build environment, so the Sanskrit shards come from a GitHub mirror of GRETIL's TEI files, and the Lunyu stands in for CText.
- The van Berkel et al. paper behind LPr⁺ and LKu⁺ (*Journal of Logic, Language and Information*) is vendored at `data/upstream/jlli2023/` (CC BY 4.0) with the fetch command in its notice, so nothing needs downloading.

---

## 9. Open work

| Item | State |
|---|---|
| **GbMDL syntactic cut elimination** | Rank-zero cut elimination, the Lellmann–Pattinson saturated variant with its full case matrix, and the exact reduction of the rank step to a residual family are proved. Open: a uniform reduct at the residual's four census shapes (the tail disciplines and sibling closures); the fold's deficit discipline is reduced, not decided. The paper's roadmap table lists the modules (`GbMDLEssRows`, `GbMDLFoldConstr`, `GbMDLCandList` and their predecessors). |
| **Pāṇini** | The vārttika, 8.2.36 ff., 8.4.4 ff., 8.4.59, word-internal sandhi and non-adjacent-trigger ṇatva are done (`Tripadi3`, `SandhiInternal`, `Tripadi.natvaAux`). Rules 8.3.60–63 and accent wait for a licensed accented pāṭha. |
| **Kanseki Repository** (Mozi, Daodejing, Zhouyi) | Out of scope: no Kanseki repository states a license, so no source text may be vendored. China's scriptural coverage is carried by the Lunyu, Mengzi, Daxue, Zhongyong and Shijing shards. |
| **Bhagavad Gītā** | The GRETIL mirror has it only interleaved with commentary. |
| **Calendars** | An observational visibility model needs a pinned observational dataset; the structural band is mechanized in `HijriSchemes`. |
| **Gate 4** | More iterated proposer-sees-verdicts rounds; the harness is `scripts/gate4_loop.py` with its logs in `data/gate4/`. |
| **HTML equation numbers** | Would need AMS tags in the template's MathJax, a template-side change. |

---

## 10. Facts that need care when writing about them

- **Panday & Ghosh** (arXiv:2605.12548) is licensed CC BY-NC-ND 4.0. The Agda port (`agda/PandayGhosh/`) was written from the theorem statements only.
  - Six of its fifteen numbered theorems (6.1, 7.1, 7.2, 8.1, 11.1, 14.4) fail **as stated under the closest well-formed reading**, and each is given a counterexample and a corrected version.
  - Phrase this as a finding about the statements, not about the program.
- **Oppenheimer & Zalta (2011):** the simplified argument needs **only their Premise 2**, and Premise 1 alone does not suffice (`Biblical/Theology/Anselm.lean`). Secondary sources confirm this; the 2011 full text was not read.
- **SBLGNT apparatus rule:** NIV and NA27 are cited only where they differ from NA28. The rule is sourced from the SBLGNT introduction as reproduced by ebible.org, and from Logos's notes. The pinned repository does not contain the introduction.
- **Licenses** (indexed in [`../NOTICE.md`](../NOTICE.md)):
  - GRETIL-derived shards (Ṛgveda, Mūlamadhyamakakārikā, Yogasūtra, Kaṭha Upaniṣad) are **CC BY-NC-SA 4.0**, each noticed in `data/corpus/shards/NOTICE.md`.
  - The Qurʾān shard is Tanzil, verbatim only, with no NFC normalization.
  - The Muhaddithat isnād data states no license, so only derived ids and certificates are committed.
  - The Benzmüller (2026) sources (arXiv:2609.26806 ancillary files) are CC BY 4.0 and vendored with a notice.
- **Gödel's original axioms** are proved inconsistent axiom-free, in plain K (`Biblical/Theology/GodelOriginal.lean`), with Benzmüller & Woltzenlogel Paleo (IJCAI 2016) as the source.
