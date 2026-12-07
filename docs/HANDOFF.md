# Lean_Scripture — agent handoff

Written 2026-12-05 for an agent who will sync the repository and carry the work on. Read this file first, then `AGENTS.md` (the invariants) and `TODO.md` (the open items). Everything below was true at `main` = `e86adc8aefbd30cb3a04246f3b227fcae1932618` (merge of PR #5).

**Release note (2026-12-07, `v0.2.0`).** This handoff was written at `e86adc8`; the §1 snapshot below is preserved as a historical record at that commit and is intentionally left un-updated. The repository has since moved on — the current release is `v0.2.1`. For live counts (registered modules, declarations audited, theorems, claims, test results), read [`README.md`](../README.md), the *At a glance* table in [`FINDINGS.md`](FINDINGS.md), and `data/evidence.json`; all of these are measured from data by the §6 pipeline rather than hand-maintained.

---

## 1. Snapshot

| Item | Value |
|---|---|
| Repository | `github.com/docxology/Lean_Scripture` (private). Lowercase `docxology/lean_scripture` also resolves. |
| Default branch | `main` @ `e86adc8` (see the history note below) |
| Merged PRs | #1 scaffold, #2 statistics and figures, #3 roadmap round, #4 round 4, #5 round 5 (cover, graphical abstracts, numbered formalisms, injected variables, 15 corpora, 20 Lean modules). None are open. |
| Working branch convention | `claude/elegant-galileo-u0bp71`. It holds this handoff commit on top of `main`. Restart it from `main` before new work. |
| Lean | `leanprover/lean4:v4.35.0`. No Mathlib and no dependencies. |
| Registered modules | 97 (L0 9 · L1 15 · L2 7 · L3 13 · L4 53) in `lean/Scripture/Audit/Layers.lean` |
| Gate output | `Gate 0 ok: 97 registered modules` · `Gates 2–3 ok: 11032 declarations audited; sorryAx confined to [Scripture.Biblical.Theology.Eschatology.revelation_22_20]` |
| Lean size | 101 files, 18,358 lines, 1,108 authored theorems, 79 examples |
| Trusted extras | One registered axiom (`Scripture.Biblical.Theology.Creation.fiat_creation`) and one tracked `sorry` (`revelation_22_20`). Nothing else is allowed. |
| Corpora | 23 pinned shards, 96,267 content addresses (97,454 source units) |
| Python | 186 tests pass, 98.9% branch coverage of `src/` (floor 90%) |
| Formalization map | 176 claims (`docs/FORMALIZATION_MAP.md`) |
| Manuscript | 59-page PDF. Theorem 1–42, Proposition 1–35, Definition 1–16, numbered equations. 505 injected variables, 100 formalism labels. Template Stage 04 passes 9/9 checks. |
| Agda bridge | `agda/` (`--cubical --safe`), Agda 2.8.0, cubical `v0.9` @ `b150186d2544e7efeddd31e5d14a8b9ecbb100f7` |

**History note.** After PR #5 merged as `5aaf27f`, `main` was rewritten on the owner's side to `e86adc8`. The rewrite has the same 44 commits, messages and tree, but new hashes, so the old and new histories share no ancestor.
- A clone made before the rewrite must be reset: `git fetch origin && git checkout -B main origin/main`.
- Rebuild any branch by cherry-picking its own commits onto the new `main`. Merging across the two histories fails with "no history in common".

---

## 2. Sync and set up

```bash
git clone https://github.com/docxology/Lean_Scripture lean_scripture
cd lean_scripture
git checkout main && git pull
git checkout -B claude/elegant-galileo-u0bp71 origin/main   # or your own branch name
```

Lean: install elan, then let it read `lean/lean-toolchain`. In the previous container `elan self-update` failed, so the v4.35.0 toolchain was installed from its release tarball. Put elan on `PATH` in every command, because writing to `~/.bashrc` was refused:

```bash
export PATH=$HOME/.elan/bin:$PATH
cd lean && lake build          # compiles everything and runs the kernel gates (Scripture.Audit.Check)
```

Python, with uv and the lockfile:

```bash
uv sync --locked --extra dev
uv run --locked --extra dev pytest tests/ --cov=src --cov-fail-under=90
```

The warning `UV_NATIVE_TLS … deprecated` is harmless.

Pinned upstream caches go in the gitignored `.cache/`, which is about 554 MB:

```bash
uv run --locked --extra dev python scripts/corpora.py fetch        # 23 shards' sources, lock-verified
uv run --locked --extra dev python scripts/menger_certs.py fetch   # muhaddithat/isnad-datasets @ e7946d13
```

Agda, needed only for the bridge. The pins are in `data/toolchain.yaml`:

```bash
curl -L -o agda.tar.xz https://github.com/agda/agda/releases/download/v2.8.0/Agda-v2.8.0-linux.tar.xz
echo "824081b8dcbe431289a50ac6bd83e451f390c51c3884ac7a8c4a5c0df2632faf  agda.tar.xz" | sha256sum -c
git clone --depth 1 --branch v0.9 https://github.com/agda/cubical cubical-v0.9   # must be commit b150186…
python3 scripts/agda_check.py --agda /path/to/agda --cubical /path/to/cubical-v0.9
```

Rendering uses the docxology template, a separate checkout. In the previous container it was at `/home/user/docxology/template` @ `24f4cd1`.

```bash
# TinyTeX on PATH (previous container: /root/.TinyTeX/bin/x86_64-linux; fvextra was installed into texmf-local)
export PATH=/root/.TinyTeX/bin/x86_64-linux:$HOME/.elan/bin:$PATH
# the symlink name must equal the project checkout's basename
ln -s "$(realpath ../lean_scripture)" /path/to/template/projects/working/lean_scripture
cd /path/to/lean_scripture && uv run --locked --extra dev python scripts/manuscript_vars.py --inject   # REQUIRED first (see §5)
cd /path/to/template
uv run --locked python scripts/pipeline/stage_03_render.py   --project working/lean_scripture
uv run --locked python scripts/pipeline/stage_04_validate.py --project working/lean_scripture
rm -rf /path/to/lean_scripture/output/manuscript    # the injected copy; never leave it stale
```

The PDF goes to `output/pdf/lean_scripture_combined.pdf`. `output/` is gitignored and holds the figures, PDF, HTML and reports.

---

## 3. Repository map

```
lean/Scripture/          97 registered modules; directories = traditions:
  Core/ (Corpus, Provenance, Logic, Calendar)  Biblical/ (+ Theology/, Theology/Notes/ = 30-module Benzmüller port,
  Generated/)  Talmudic/  Judaic/  Islamic/ (+ Generated/)  Vedic/  NavyaNyaya/  Buddhist/  Jain/  Chinese/
  Christian/  Stoic/  Sikh/  Oral/  Audit/ (Layers, Gate, Check)
lean/Reports/            Stats.lean, Export.lean, Ledger.lean — printers run with `lake env lean`, not part of the library
src/                     Python logic (no theorem content); scripts/ are thin wrappers
data/                    evidence.json, stats/, gate4/, corpus/ (sample + shards/), upstream/ (pins, lock,
                         benzmuller2026/ vendored CC BY 4.0), domain_facts.yaml, formalism_claim_ledger.yaml, toolchain.yaml
docs/                    AXIOM_LEDGER, FORMALIZATION_MAP, PREMISES, CITATION_AUDIT (generated or audited)
docs/manuscript/         00–09, S01, S02, 99 + GA1–GA3 (graphical abstracts), config.yaml, preamble.md,
                         manuscript_vars.yaml (generated), references.bib
agda/                    Cubical Agda: NavyaNyaya/ bridge + PandayGhosh/ port; Everything.agda
.github/workflows/       ci.yml (main gates) + agda.yml (bridge)
```

### Scripts and generated files (never hand-edit generated files)

| Script | Writes | Check |
|---|---|---|
| `scripts/ingest.py` | `data/corpus/` sample, `lean/.../Generated/Sample.lean` | `--check` |
| `scripts/corpora.py fetch\|build\|check` | `data/corpus/shards/*`, `data/upstream/sources.lock.json` | `check` |
| `scripts/apparatus_gen.py` | `lean/Scripture/Biblical/Generated/ApparatusJohn.lean`, `data/stats/apparatus.json` | `--check` |
| `scripts/menger_certs.py fetch` / (none) | `lean/Scripture/Islamic/Generated/IsnadCerts.lean`, `data/stats/menger.json` | `--check` |
| `scripts/notes_port_check.py --write` | `lean/Scripture/Biblical/Theology/Notes/*.lean`, `data/stats/notes_port.json` | `--check`, `--lean` |
| `scripts/gate4_log.py [--set llm]` | `data/gate4/{,llm/}log.jsonl`, `summary.json` | `--check` |
| `scripts/axiom_ledger.py` | `docs/AXIOM_LEDGER.md` | `--check` |
| `scripts/formalization_map.py` | `docs/FORMALIZATION_MAP.md` (from `CLAIMS` in `src/formalization_map.py`) | `--check` |
| `scripts/stats.py` | `data/stats/{declarations,domain}.jsonl`, `summary.json` (runs `Reports/Stats.lean` and `Export.lean`) | `--check` |
| `scripts/evidence.py [--with-tests]` | `data/evidence.json` (measured; `--with-tests` adds pytest and coverage) | `--check` |
| `scripts/manuscript_vars.py` | `docs/manuscript/manuscript_vars.yaml`, `data/formalism_claim_ledger.yaml`; `--inject` writes `output/manuscript/` | `--check` (also lints literal numbers) |
| `scripts/figures.py` | `output/figures/*` + `figure_registry.json` (not committed) | — |
| `scripts/check_layers.py` | — (Gate 0 source mirror, PREMISES sync) | itself |
| `scripts/build_manifest.py` | `MANIFEST_SHA256.txt` | — |
| `scripts/check_candidate.py <file>` | — (Gate 4, one candidate) | itself |
| `scripts/agda_check.py` | — | itself |

---

## 4. Invariants (enforced by `lake build` and CI)

1. **Layers.** Every module under `lean/Scripture/` except `Audit/` is registered in `Layers.lean`. An import never climbs a layer.
2. **Axioms.**
   - L0–L3 may use only `propext`, `Quot.sound` and `Classical.choice`.
   - L4 may also use the registered axiom.
   - `sorryAx` is allowed only in `revelation_22_20`.
   - A new premise is a **hypothesis or class binder**, never an `axiom`. The Benzmüller port turned all 159 of its axioms into classes.
3. **Adding a module.** Do all four steps:
   - Register it in `Layers.lean`.
   - Import it in both `lean/Scripture/Audit/Check.lean` and `lean/Scripture.lean`.
   - Add claims to `CLAIMS` in `src/formalization_map.py`.
   - Regenerate (§6).
4. **Manuscript numbers.** Every measured number is a `{{dotted.key}}` placeholder that resolves from `manuscript_vars.yaml`, which `src/manuscript_vars.py` builds from data only. Reference constants (verse, sūtra, year, theorem numbers) are literals but must be registered in `data/domain_facts.yaml` with the Lean declaration or bib key that backs them. `manuscript_vars.py --check` fails on a measured literal.
5. **Tests.** No mocks; the real `lake` is used. Coverage of `src/` must be at least 90%. The figure-registry test requires every registered `fig:` label to appear in the manuscript.

---

## 5. Manuscript conventions (template-specific; each one was learned by breaking it)

- **Formalisms** use the template's formalism blocks: `::: {.theorem #thm:x title="\texttt{Lean.name}"}` … `:::`, likewise `.proposition`, `.definition`, `.corollary`, `.example`, `.axiom` and `.claim`. Reference them as `[@thm:x]`, never "Theorem [@thm:x]", which prints "Theorem Theorem n". Every label must appear in `data/formalism_claim_ledger.yaml`, which is generated; Stage 04 otherwise rejects `[@thm:x]` as an unsupported citation.
- **Equations** use `\begin{equation}\label{eq:…}` … `\end{equation}`, numbered within sections. The template's MathJax has no AMS tags, so the HTML is unnumbered; cite the enclosing formalism, not the equation.
- **No pandoc-crossref** is installed. `[@fig:…]` and `[@eq:…]` render as "[?]", so write "shown below" or name the figure instead.
- **Graphical abstracts** are set by `config.yaml` → `paper.frontmatter: [GA1_…md, GA2_…md, GA3_…md]`. Each file must be exactly `# Heading {.unnumbered .unlisted}` followed by one `![caption](../../output/figures/x.png){#fig:label width=…}`, and must fit one page.
- **The cover** is set by `paper.cover.image: output/figures/cover.png` and needs a non-empty `alt`. It is generated by `fig_cover` in `src/figures.py`.
- **Links and margins** are set in `docs/manuscript/preamble.md`: 1.5 cm margins and uniform red links.
- **HTML ignores `manuscript_vars.yaml`.** Always run `scripts/manuscript_vars.py --inject` before Stage 03, then delete `output/manuscript/`.
- **Dotted `\texttt` in math** (e.g. `\texttt{Blob.verify\_sound}`) is rewritten by the template into a macro that fails in math mode. Use undotted names in math.
- **Floats in data YAML** are registered by Stage 04 with only 6 significant digits, so `2609.26806` becomes `2609.27`. In strict table rows, put identifiers such as arXiv ids in code spans.
- **Stage 04 scans** `data/**/*.json` and `data/**/*.yaml` as evidence.
- **Don't run `lake build` on the whole package while a module is half-written.** The library glob compiles everything under `lean/Scripture/`; build named targets instead (`lake build Scripture.Audit.Check`, `lake env lean <file>`).

---

## 6. Full regeneration and verification (in this order)

```bash
export PATH=$HOME/.elan/bin:$PATH
(cd lean && lake build)                                         # gates
uv run --locked python scripts/axiom_ledger.py
uv run --locked python scripts/check_layers.py
uv run --locked python scripts/formalization_map.py
uv run --locked python scripts/stats.py
uv run --locked --extra dev python scripts/evidence.py --with-tests
uv run --locked --extra dev python scripts/manuscript_vars.py
uv run --locked --extra dev python scripts/figures.py
uv run --locked python scripts/build_manifest.py
# drift checks (CI runs the same set):
for c in "axiom_ledger.py --check" "formalization_map.py --check" "stats.py --check" "evidence.py --check" \
         "check_layers.py" "ingest.py --check" "corpora.py check" "apparatus_gen.py --check" \
         "gate4_log.py --check" "gate4_log.py --set llm --check" "notes_port_check.py --check" \
         "notes_port_check.py --lean" "menger_certs.py --check" "manuscript_vars.py --check"; do
  uv run --locked --extra dev python scripts/$c || echo "FAILED: $c"; done
(cd lean && for f in ../data/corpus/shards/*.bin; do lake exe scripture-lookup verify "$f"; done)
```

After that, render and validate (§2). Any change to `src/candidate_gate.py` requires `gate4_log.py` and `gate4_log.py --set llm` to be rerun.

---

## 7. Git, PR and session conventions

- Push only to the working branch, then open a **draft** PR with `gh api repos/docxology/Lean_Scripture/pulls -X POST -f head=<branch> -f base=main -F draft=true …`. The GraphQL `gh pr` commands are unavailable; use REST `gh api`. To mark a PR ready, call `POST …/pulls/{n}/ccr/ready_for_review`. To merge, call `PUT …/pulls/{n}/merge -f merge_method=merge`, and only when the user asks.
- Commit messages end with the Co-Authored-By and Claude-Session trailers the harness supplies. Put no model identifiers in commits, PRs or code.
- A **stop hook** demands that every change be committed and pushed whenever the agent stops. During parallel work, label such commits "WIP snapshot …" and replace them with the integrated version. `main`'s history contains such WIP commits from rounds 4 and 5.
- **Memory is shared.** An OOM kill happened when about 6 workers ran Lean or Agda at once. Run at most one Lean process per worker, and never run a package-wide `lake build` while others are writing modules.
- CI on `main` has been green for every merged PR. The jobs are `build-and-audit` (`ci.yml`), `cubical-bridge` (`agda.yml`) and GitGuardian.

---

## 8. Network and environment

- **Reachable:**
  - public GitHub over git through the proxy (clone, ls-remote);
  - `arxiv.org` (e-print sources);
  - `storage.googleapis.com/sefaria-export/...`;
  - package registries.

  `api.github.com` REST works only for repos in the session's scope.
- **Allowed in the cloud environment `daf-stack`:** `openproblems.space`, `arxiv.org`, `export.arxiv.org`, `api.openalex.org`, `journals.plos.org`, `repositum.tuwien.at` and `data.mendeley.com`. The user approved adding the last two. Even so, the session's auto-mode safety classifier refused `curl` to them, twice, the second time despite the user's explicit "download the PDF here". The WebFetch tool cannot resolve them either.
  - **To unblock:** have the user switch the permission mode to *Accept edits*, so that a download becomes an approvable prompt, or upload the files.
  - **Do not** work around a refusal.
- **Blocked:** GRETIL, CText, Springer, crossref, dblp, ijcai.org, sblgnt.com, ebible.org, logos.com, kanripo.org, ISI Chennai, Hugging Face.

---

## 9. Open work, with the specifics needed to do it

| Item | State / exact pointers |
|---|---|
| **LKu / LPr** (Mīmāṃsā deontic logics) | Paper: van Berkel, Ciabattoni, Freschi, Gulisano, Olszewski, "Deontic Paradoxes in Mīmāṃsā Logics: There and Back Again", *JLLI* (2022/23). The open PDF is at `https://repositum.tuwien.at/bitstream/20.500.12708/135848/1/van%20Berkel-2022-Journal%20of%20Logic%2c%20Language%20and%20Information-vor.pdf`. Build on `lean/Scripture/Vedic/BMDL.lean` and `GbMDL.lean`, which already have soundness, completeness, cut admissibility and decidability for bMDL. Do not write axioms from memory. |
| **Multi-IsnadSet** | Mendeley dataset `gzprcr93zn` v2: two Excel files with 7,748 and 77,797 records, 2,092 narrators (Farooqi et al., *Data in Brief* 54:110439). The loader hook is `chains_from_records` in `src/menger_certs.py`; the schema is documented there. Lean certificates are capped at about 30 vertices, because larger graphs exhausted memory in `decide`. Certify per-hadith bundles. |
| Whole-corpus Menger value | The 106-vertex Muhaddithat graph has corroboration 13 by max-flow only, not kernel-certified. That would need a non-`decide` certificate check, e.g. a checked flow decomposition. |
| GbMDL | Remaining: syntactic cut elimination and the EXPTIME bound. |
| Pāṇini | Remaining: the vārttika making 8.4.45 obligatory before nasal suffixes; 8.2.36 ff., 8.2.66 ff., 8.4.4 ff., 8.4.59, 8.4.62; internal sandhi beyond book 8. See `Vedic/Tripadi.lean` and `Tripadi2.lean`; Tripadi's 9-sūtra traces are fixed by existing theorems. |
| Kanseki Repository (Mozi, Daodejing, Zhouyi) | Blocked: none of its repos states a licence, and kanripo.org is unreachable. |
| Bhagavad Gītā | Skipped: the GRETIL mirror (`sanskrit-texts/gretil-corpus`) has it only interleaved with commentary. |
| Calendars | Possible extensions: observed calendars, Hebrew month lengths, other tabular Hijri schemes, Piṅgala's saṅkhyā and adhvan. |
| Gate 4 | Iterated loops in which the proposer sees the verdicts. The blind single-shot run is in `data/gate4/llm/`: 8 accepted, 2 rejected. |
| Tradition depth check | Nothing tests that each shard's locus depth equals `Tradition.unitDepth` in `lean/Scripture/Core/Corpus/Tradition.lean`. It was checked by hand in round 5; add a test. |
| HTML equation numbers | Would need the template's MathJax to enable AMS tags, which is a template-side change. |

---

## 10. Facts that need care when writing about them

- **Panday & Ghosh** (arXiv:2605.12548) is licensed CC BY-NC-ND 4.0. The Agda port (`agda/PandayGhosh/`) was written from the theorem statements only.
  - Six of its 15 numbered theorems (6.1, 7.1, 7.2, 8.1, 11.1, 14.4) fail **as stated under the closest well-formed reading**, and each is given a counterexample and a corrected version.
  - Phrase this as a finding about the statements, not about the programme.
- **Oppenheimer & Zalta (2011):** the simplified argument needs **only their Premise 2**, and Premise 1 alone does not suffice (`Biblical/Theology/Anselm.lean`). Secondary sources confirm this; the 2011 full text was not read.
- **SBLGNT apparatus rule:** NIV and NA27 are cited only where they differ from NA28. The rule is sourced from the SBLGNT introduction as reproduced by ebible.org, and from Logos's notes, read through search extracts. The pinned repo does not contain the introduction.
- **Licences:**
  - GRETIL-derived shards (Ṛgveda, Mūlamadhyamakakārikā, Yogasūtra, Kaṭha Upaniṣad) are **CC BY-NC-SA**, and each is noticed in `data/corpus/shards/NOTICE.md`.
  - The Qurʾān shard is Tanzil, verbatim only, with no NFC normalisation.
  - The Muhaddithat isnād data states no licence, so only derived ids and certificates are committed.
  - The Benzmüller (2026) sources (arXiv:2609.26806 ancillary files) are CC BY 4.0 and vendored with a NOTICE.
- **Gödel's original axioms** are proved inconsistent axiom-free, in plain K (`Biblical/Theology/GodelOriginal.lean`), with Benzmüller & Woltzenlogel Paleo (IJCAI 2016) as the source.

---

## 11. First moves for the next agent

1. Clone, set up (§2), and run §6 end to end on `main`. Expect everything green and 186 tests passing.
2. Decide with the user how to unblock LKu/LPr and Multi-IsnadSet (§8). They are the two highest-value blocked items.
3. Otherwise pick from §9, using parallel workers with strict file ownership. Integrate in this order: register modules, then claims, then manuscript (with placeholders, formalisms and domain facts), then the §6 pipeline, render and validate, draft PR, CI, and merge only on the user's instruction.
