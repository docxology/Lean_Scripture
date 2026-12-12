# Lean_Scripture — agent handoff

Written 2026-12-05, refreshed 2026-12-08 (release v0.2.2) for an agent who will sync the repository and carry the work on. Read this file first, then `AGENTS.md` (the invariants) and `TODO.md` (the open items).

**Release note (2026-12-08, `v0.2.2`).** The handoff was originally written at `e86adc8` (merge of PR #5) and preserved as a historical record through `v0.2.1`. As of `v0.2.2` the §1 snapshot below is refreshed at each release and reflects `main` @ `d584920` (merge of PR #27); the full release history lives in [`CHANGELOG.md`](../CHANGELOG.md). For live counts read [`README.md`](../README.md), the *At a glance* table in [`FINDINGS.md`](FINDINGS.md), and `data/evidence.json`; all of these are measured from data by the §6 pipeline rather than hand-maintained.

---

## 1. Snapshot

| Item | Value |
|---|---|
| Repository | `github.com/docxology/Lean_Scripture` (private). Lowercase `docxology/lean_scripture` also resolves. |
| Default branch | `main` @ `d584920` (merge of PR #27) |
| Merged PRs | #1–#6 (scaffold through agent handoff), #7–#19 (roadmap rounds 6–13 and releases), #20–#22 (LKu⁺ canonical path: Lindenbaum, canonical frame, release v0.2.1), #23 (canonical-model machinery), #24 (roadmap closures: Tripadi3, HebrewMonths, PingalaSankhya, GbMDLCutSynth, Gate-4 iterated round, vendored JLLI paper), #25 (release v0.2.2), #26 (canonical-machinery figures + the completeness-path section), #27 (HijriSchemes + SandhiInternal). None are open. |
| Working branch convention | one branch per round, e.g. `claude/roadmap-closures`, `claude/canonical-figures`, `claude/calendar-sandhi-closures`. Create it from `origin/main` and restart per round. |
| Lean | `leanprover/lean4:v4.35.0`. No Mathlib and no dependencies. |
| Registered modules | 113 (L0 9 · L1 22 · L2 9 · L3 20 · L4 53) in `lean/Scripture/Audit/Layers.lean` |
| Gate output | `Gate 0 ok: 113 registered modules` · `Gates 2–3 ok: 15057 declarations audited; no sorryAx` |
| Lean size | 117 files, 29,838 lines, 1,434 authored theorems, 81 examples |
| Trusted extras | One registered axiom (`Scripture.Biblical.Theology.Creation.fiat_creation`). Zero `sorry`s since v0.2.3 — the eschaton is carried as an explicit hypothesis (`Promise.witnessed`). Nothing else is allowed. |
| Corpora | 23 pinned shards, 96,267 content addresses (97,454 source units) |
| Python | 253 tests pass, 98.6% branch coverage of `src/` (floor 90%) |
| Formalization map | 257 claims (`docs/FORMALIZATION_MAP.md`) |
| Manuscript | Figures 1–30 all data-generated (including the canonical-machinery trio, `calendar_patterns` and `novel_findings`); the LKu⁺ completeness path has its own section (05, `#sec:lku-completeness`); the introduction enumerates the six novel findings with their certifications. Stage 04 passes 9/9. |
| Agda bridge | `agda/` (`--cubical --safe`), Agda 2.8.0, cubical `v0.9` @ `b150186d2544e7efeddd31e5d14a8b9ecbb100f7` |
| Release | `v0.2.3` (the zero-sorry round) · `v0.2.4` (the cover/GA redesign + the liturgical month-indexing) · `v0.2.5` (the loop round 3) · `v0.2.6` (the loop round 4 + `fig:loop-trajectory`) · `v0.2.7` (the loop round 5 + `fig:loop-convergence`) · `v0.2.8` (the loop round 6 + `fig:coverage-matrix`) · `v0.2.9` (the loop round 7 + `fig:release-ladder`) · `v0.2.10` follows: the loop round 8 (all fourteen candidates converged, both accepted first-pass) + `fig:panday-ghosh` + the roadmap's blocked items resolved to terminal states. |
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
   - `sorryAx` is allowed nowhere: the allowance list is empty and the gate fails the build on any occurrence (since v0.2.3; the eschaton is a hypothesis).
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
         "gate4_log.py --check" "gate4_log.py --set llm --check" "gate4_log.py --set llm2 --check" "notes_port_check.py --check" \
  uv run --locked --extra dev python scripts/$c || echo "FAILED: $c"; done
(cd lean && for f in ../data/corpus/shards/*.bin; do lake exe scripture-lookup verify "$f"; done)
```

After that, render and validate (§2). Any change to `src/candidate_gate.py` requires `gate4_log.py` and `gate4_log.py --set llm` to be rerun.

---

## 7. Git, PR and session conventions

- Push only to the working branch, then open a PR with `gh api repos/docxology/Lean_Scripture/pulls -X POST -f head=<branch> -f base=main -f draft=false …`. The GraphQL `gh pr` commands are unavailable; use REST `gh api`. REST-created PRs may still register as drafts and `POST …/pulls/{n}/ccr/ready_for_review` 404s — the working route is the GraphQL mutation `markPullRequestReadyForReview` with the PR's `node_id`. To merge, call `PUT …/pulls/{n}/merge -f merge_method=merge`, and only when the user asks.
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
- **`repositum.tuwien.at` is unblocked on the owner's Mac** (plain `curl` works there; the cloud session's classifier was the blocker, not the host). The paper is vendored at `data/upstream/jlli2023/` (CC BY 4.0) with the fetch command in its NOTICE — nothing needs downloading.
  - **Do not** work around a refusal.
- **Blocked:** GRETIL, CText, Springer, crossref, dblp, ijcai.org, sblgnt.com, ebible.org, logos.com, kanripo.org, ISI Chennai, Hugging Face.

---

## 9. Open work, with the specifics needed to do it

| Item | State / exact pointers |
|---|---|
| **The `inter` condition (issue #12's last piece)** | **Closed** (`LKuInter.lean`, kernel-checked, no sorries): the `dia`-witness the standard proof wants is derivable from (AP1)+(AP3O) (`dia_and_mem_of_ob_top`), so the condition's nonemptiness premise is redundant (`inter_hyp_redundant`); the condition holds on the full canonical world set (`canonNo_inter`) and on the generated submodel (`classFrame_inter`). Bonus: (AP6)'s `◊(φ∧ψ)` conjunct is redundant as a premise. **The completeness chain closes in `LKuCompleteness.lean`**: all eight class-frame transfers (`classFrame_LKuFrame`), the truth lemma, and `completeness` (`Valid φ → Deriv φ`) — kernel-checked, no sorries, axiom profile `[propext, Classical.choice, Quot.sound]`. |
| GbMDL | Rank-zero syntactic cut elimination is proved (`GbMDLMulticut.gderiv_rank_zero_cut`); `GbMDLCutVariant` reduces the 4/4 principal clash, `GbMDLCutRank` closes the TDer-reified base and all obligation-rule principal clashes and kernel-refutes both candidate closing principles — the cumulative permutative route is provably closed. **The Lellmann–Pattinson saturated variant is built (`GbMDLSatVariant.lean`)**: `SDer` with non-cumulative premises, derivability-equivalent (`deriv_iff`) and sound. **Its full rank-step case matrix is proved (`GbMDLCutElim.lean`, zero sorries)**: `cutElim_all : ∀ k, CutElim k` closes every rule pair. **The SatStep link is characterized (`GbMDLSatStep.lean`)**: `satStep_syntactic` — `SatStep` ≡ cut elimination; the local route kernel-refuted; the `SatCl` endgame syntactic. **The nested shapes and the input side characterized (`GbMDLNestedCut.lean`, `GbMDLInput.lean`)**: the sibling-side characterization, the c=b position kernel-obstructed in both directions, the input side exactly single-cut admissibility. **The frontier attacked (`GbMDLCbB.lean`, `GbMDLInputSat.lean`)**: nested merge reducts close unconditionally under `TraceOK`; every commutation is kernel-proven component-lossy; the passive/essential dichotomy deletes every cut passive in a premise; the `→R` splice is a theorem for passive premises; the support closure plus rule relocation carry the input side; and `gderiv_of_badCutFree` eliminates unconditionally on the closed-cut class. **The step side's bookkeeping closes and the promotion boundary is kernel-checked (`GbMDLNonRoot.lean`, `GbMDLPromote.lean`)**: the descent into non-root cuts is unconditional (`erase_first_passive`), the five principal clashes carry their components (the six trace lemmas), the promotion of context-carrying children is built relative to the weakening datum `CtxLe` and its unconditional version is kernel-refuted. **The two shapes close on their own terms (`GbMDLDeepUse.lean`, `GbMDLOpenCut.lean`)**: the deep-use case matrix `RectLeft`/`RectRight` deletes every non-copying row outright and the copying rows exactly under passivity, with the `4` row closing by deletion (`deep_left_sFour`) and the three obstructed rows kernel-named (the merged commutant loses the conjured component); the descent `erase_first_deep` carries the invariant; on the relocation side the class `Settled` (closed cuts or rebuilt pairs of smaller weight) carries the measured endgame and the variant-level open cut is settled through its rebuild (`settled_sderOpenCut`), with the exact residual `CutResidual` and the dichotomy `settled_or_residual`; `badCutFree_openCut` corrects the `Der`-level reading (the class transports; it must live over `SDer`). **The frontier closes from below on the deletion class; the right residual is corrected; the residual is floored (`GbMDLInnermost.lean`, `GbMDLImpRSplice.lean`, `GbMDLCutResidual.lean`)**: the deletion route with all three measures at once (`EraseData`, twenty `*_sharp` rows) and the innermost-first size induction (`allDel_reduce`, `allDel_step`, `gderiv_of_allDel` — syntactic cut elimination on the class, exact boundary `not_delCut_iff`, the c=b witness eliminated: a residual of the commuting proof, not of the cut); the literal `ImpRSplice` kernel-refuted (`impRSplice_false`, `not_spliceBody_of_countervaluation`) and repaired as `ImpRSpliceGen` (sufficient for the `→R` row, passive and leaf cases closed); the residual floored (`cutResidual_weight_ge_nine`), the lower-bound certificate (`cutResidual_lower_bound`), and empty on `DerBounded 7` (`cutResidual_not_derBounded`, `settled_of_derBounded`). **The step reduces exactly to the residual; the weight-nine stripe is empty (`GbMDLFullElim.lean`, `GbMDLCutStripe.lean`)**: the full rank step is an exact equivalent reduction — `(∀k, SatClSStep k) ↔ (∀k, ResidualCut k)` — assembled by strong induction on size (`satClSStep_of_cutDeletion`), every non-copied row closed at maximal rank with no class hypothesis (`cutDeletion_of_left_sImpR`, the dual `→L`, the box and modal rows, both contractions), the deletion-class row carried (`cutDeletion_of_delCut`), the endforms composed on the residual (`gderiv_cut_elimination_of_residualCut`), and the unconditional endgame labelled as the semantic route (`gderiv_cut_elimination_semantic`); every cut of weight at most nine is settled (`settled_of_weight_le_nine`), the residual floor moves to ten (`cutResidual_weight_ge_ten`), and the ladder rung is proved once in general form (`cutResidual_weight_ge_of_stripe`). **The splice route narrows; the ladder gains its fourth rung on the closable family (`GbMDLResidual.lean`, `GbMDLStripeFour.lean`)**: the residual's `→R` row reduces to a shared-context splice — sufficient for the row (`spliceStep_of_sharedSplice`) and kernel-refuted as a uniform condition (`not_sharedSplice`, the spliced derivant an undecidable atom-to-atom sequent) while the instance's own row still reducts (`sharedSpliceCounter_reduct`) — and a leaf premise supplies exactly the weakening datum its last rule needs: every cut with premise-weight sum at most four is settled or in the named `Obstructed` family (`settled_or_obstructed_of_premise_sum_le_four` — the two-two pair plus the three `⊥`-head shapes, kernel-inhabited with a non-closed conclusion), and on the closable family every residual weighs at least eleven (`cutResidual_weight_ge_eleven_of_not_obstructed`). **The bottom heads settle; the root-use row narrows to one rank step (`GbMDLStripeFive.lean`, `GbMDLResidualRoot.lean`)**: a weight-≤2 premise is a unary rule over a leaf and the leaf rebuilds at a smaller context (`refitRight`/`refitLeft`) — the three `⊥`-head shapes settle by stripping the injected `⊥` from the premise tails and re-firing the root at the cut's own conclusion (`settled_of_sCut_botImpL`, `settled_of_sCut_botT`, `settled_of_sCut_botImpR`), the two-two pair settles whenever the cut formula is redundant in a conclusion context (`settled_of_pairTwoTwo_of_cut_redundant`), the family shrinks to `ObstructedFive` — exactly the two-two pairs with the cut formula in neither context (`obstructedFive_iff`) — with the rung restated on it (`settled_or_obstructedFive_of_premise_sum_le_four`), a residual of weight at most ten forcing premise weights two and two (`cutResidual_weights_at_ten_five`), and the open cut's rebuild kernel-checked a genuine cut-free reduct (`openCut_reduct_cutfree`); the root-use `→R` row (`RootImpRRow`) closes its whole matrix around three folds (`rootImpRRow_of_folds`) — the escape reduct when `x → y` is already in the right context (`rowReduct_of_mem_right`), the cut-root fold, or the direct reduct — with the fold at the parent's principal always available (`impRFold_self`), the escape classes (`⊤`, `p → p`) theorems, the escape re-firing present at the parent's own rank with the full tail (`escapeReduct_at_succ`), and the inhabited implication-free instance (`rootImpR_instance`) showing the escape principal may not exist. **The escape fold is not a rank problem; the rungs stop at weight three (`GbMDLEscapeFold.lean`, `GbMDLCutFold.lean`, `GbMDLStripeSix.lean`)**: erasure reaches the `→R` premise transitively and trims the cut formula out at the row's own rank (`impRFold_of_notUses`) while the escape construction is rank-inadequate by a lower bound (`escapeCut_scrk_eq`) — the exact residual is `DeepUseFold`, an escape principal whose right premise essentially uses the cut formula, with an inhabited kernel-checked instance (`inst_row_instance`); the `→L`-at-`a` root is a theorem at rank `k` (`rowReduct_R_sImpL_root`), the cut-root fold is exactly its two premise obligations (`cutFold_iff_premises`, the cut-on-`a` route costing exactly `k+1`, its closure ingredient kernel-shown independent of the row's data — `cf_no_left_closure`), and the row rests exactly on the two parent-shaped folds (`rootImpRRow_of_residualFolds`); the redundant-free family at atom cut formulas is exactly `Settled` ∪ `HardShape` (`atom_case`) and `HardShape` contains a kernel-checked weight-ten residual (`hard_cutResidual`) — the unconditional rung at weight sum four is false, not merely unclaimed, with the foreign-tail obstruction kernel-checked (`no_cutfree_avoidAllBut_hardΔ`). **The deep-use fold is valid unconditionally; the cut-root fold closes at its own rank in two shapes; the hard-shape split is proper and tail-sensitive (`GbMDLDeepUseFold.lean`, `GbMDLCutRoot.lean`, `GbMDLStripeSeven.lean`)**: the deep-use fold's sequent is valid with no rank, no deletion hypothesis and no component (`sValid_escapeFold`), validity lifts to a cut-free saturated derivation at rank zero (`sder_cutfree_of_sValid`), the fold closes at the empty component at every rank (`deepUseFold_nil`) and at the cut formula in the left context for every component (`impRFold_of_mem_left`), and the root-use `→R` row reduces exactly to the cut-root obligation and the deep-use residual (`rootImpRRow_of_cutFold_deepUseResidual`) — the remaining content is the `S`-avoiding tail discipline `NoCopyAll S`, kernel-checked strictly stronger than derivability (`not_noCopyDerivable_distinguished`); the cut-root fold holds at rank `k` when the inner cut is passive in the cut formula (`cutFold_of_passive`) and when the inner formula is the outer one (`cutFold_of_inner_eq`), with the exact dichotomy fold-or-essential-use (`cutFold_or_essential`), the ingredient implied whenever `c ∈ sub a` (`cutFold_succ_of_sub`), and both fold premises always cut-free at rank zero (`foldPremises_rank_zero`); inside the hard shape the exact cut-node criterion is `hardShape_settled_iff`, every member is settled or residual-shaped (`hardShape_settled_or_residual`), and the split is proper and tail-sensitive (`same_conclusion_split`: the redundant-tail member settles by a weight-three reconstruction, `red_settled`, while every tail-minimal member is a kernel-checked residual, `hardShapeMin_cutResidual`). `fig:elimination` draws the architecture. **The residual is exactly the input-side target transfer; the essential shape narrows to one closure; the hard-shape split is decidable (`GbMDLDeepUseTransfer.lean`, `GbMDLCutEssential.lean`, `GbMDLLeafSeq.lean`)**: the deep-use residual is equivalent to the rank-parameterized target transfer on the inhabited `→R` row shapes (`deepUseFoldResidual_iff_targetTransfer`), the rank-zero transfer at every inhabited shape implies it (`deepUseFoldResidual_of_rankZeroOnInhabited`), the missing converse is exactly the rank drop (`TargetRankDrop`), and the data-free transfer premise is kernel-refuted at the fold's own target (`not_foldTransferAtAllTargets`) — valid and cut-free derivable, yet carrying no rank-zero `S`-avoiding derivation (`not_noCopyDerivable_refutedSegment`), so every residual instance there needs a positive-cut-rank premise (`scrk_pos_of_refutedTarget_instance`); the cut-root obligation is exactly its essential restriction (`cutFoldObligation_iff_essential`), the contraction side closes at rank `k` (`cutFold_of_mem_left`), the `→L`-root shape closes at rank `k` under the right-premise tail closure (`foldLeft_of_sImpL_root`/`foldRight_of_sImpL_root`) and unconditionally when `c ∈ sub a` (`cutFold_of_both_sImpL_roots_of_mem_sub`, improving the successor-rank result to the row's own rank), that closure is independent of the row data (`es_no_q_closure`), and the canonical cut route is pinned at exactly `k+1` (`scrk_cut_route_eq_of_rank_succ`); on the atom-only fragment the hard-shape split is decided structurally — identity completeness (`exists_cutfree_atomic_iff`), the leaf no-go (`no_cutfree_of_atom_tail`), and the tail-alphabet criterion (`settled_iff_tail_or_leaf`: settled iff an explicit tail carries a principal or a leaf sequent is initial) — a bounded search, hence decidable (`settled_decidable`), with the redundant tail settled (`red_settled_leaf`), the exposed-principal member settled (`self_settled`), and the tail-minimal member a residual (`hard_cutResidual_leaf`). `fig:elimination` draws the architecture. **The rank drop is the cut-elimination step; the essential shape is its two branches; the leaf criterion is sharp (`GbMDLTargetRank.lean`, `GbMDLEssentialRoot.lean`, `GbMDLLeafSeq2.lean`)**: the rank drop follows from the component-carrying cut-elimination step (`targetRankDrop_of_satClSStep`) and, with the carried input closure, yields the deep-use residual exactly (`deepUseFoldResidual_of_satClSStep_of_inputSatCl`); unconditionally it holds when the component is disjoint from the target's subformula universe (`foldTargetTransfer_drop_of_avoid_univ`), at the empty component (`foldTargetTransfer_drop_nil`), and at the bottom and initial leaf targets, while every counterexample must have positive rank and meet that universe (`exists_mem_univ_of_not_foldTargetTransfer_zero`); the `→L`-root shape's fold at rank `k` is exactly its two branch obligations — tail-disciplined derivations of `x :: Γ ⊢ y :: c :: Δ` and `x :: c :: Γ ⊢ y :: Δ` avoiding `sub c ∪ sub a ∪ S` (`foldLeft_of_leftBranch`/`foldRight_of_rightBranch`, closed converse `leftBranch_of_foldLeft_closed`) — the branch sequents are necessary in every root shape (`leftTail_of_cutFold`), the row supplies the tail closure on `sub a` (`noCopy_Q_of_mem_sub_a`) so the off-universe closure suffices and `sub c ⊆ sub a` implies it, the root-use census proves a root use of an implication occurs only at `→L` or `→R` (`usesRoot_sImpL_mem`, `usesRoot_sImpR_mem`, the `usesBelow_of_uses_*` rows), and the frontier instance satisfies both branches while failing the old closure (`es_frontier`); identity completeness and the leaf criterion extend exactly one implication layer — the left principal over the one-implication fragment with atomic `Γ` (`exists_cutfree_frag1_iff`, `exists_cutfree_imp_right_iff`, `no_cutfree_leaf_imp`, `settled_iff_tail_or_leaf_frag1`) — and the criterion is false beyond, by a kernel-checked counterexample over a self-implicational left context settling with no principal tail and neither leaf derivable (`frag1_left_context_breaks_criterion`). `fig:elimination` draws the architecture. **The branches decompose; the dual branch is free; the leaf criterion widens with decidability (`GbMDLBranchBuild.lean`, `GbMDLDeepBranch.lean`, `GbMDLLeafSeq3.lean`)**: the two branch obligations are exactly their derivational core — validity of the branch sequent, cut-free and saturated at rank zero on every inhabited row (`leftBranchCore_nil_iff_sValid`) — plus the two tail-closure groups over `sub c` and `sub a` (`leftBranch_content`); six context shapes close the branch pair and hence the cut-root fold at rank `k` for every component (`cutFold_of_bot_mem`, `cutFold_of_atom_mem`, `cutFold_of_atom_right_mem`, `cutFold_of_sT_bot_mem`, `cutFold_of_atom_eq`, `cutFold_of_selfImp_mem` — the last re-deriving the frontier instance with no `Uses` hypothesis), every route through `Q` costs exactly the off-`sub a` closure (`cutFold_of_q_closure`), the rank-zero refutation rejects a branch only in a shape no row inhabits (`not_leftBranch_distinguished` + `not_satClS_distinguished`), and the mutual cut of the two branches pays `rank c` (`scrk_cut_branches_ge`); dually the escape branch is the row's own premise — free, but the uniform branch-to-fold construction is the cut on `a` itself, of rank exactly `k+1` — while the root-use shapes are theorems at the row's own rank (`impRFold_of_sImpL_root` via the component cuts on `x`, `y`; `impRFold_of_sImpR_root`; packaged as `impRFold_of_usesRoot`), the ranked deep-use residual is exactly its strictly-deep part (`rankedDeepUseFoldResidual_iff_rankedStrict`), the row follows from it plus the `Cut`-root obligation (`rootImpRRow_of_cutFold_rankedStrict`), and the residual is a theorem unconditionally wherever `S` avoids the target universe (`impRFold_of_avoid_univ`, every failure meeting that universe — `exists_mem_univ_of_not_impRFold`); the disciplined implication leaf closes exactly when `⊥ ∈ Γ`, the cut atom sits in `Γ`, or `atom u ∈ Γ` with `atom u` already in an explicit tail (`exists_cutfree_singleton_imp_disciplined_iff`), the criterion extends to both principals in the one-implication fragment with a decidable split (`settled_iff_tail_or_leaf_frag2`, `settled_decidable_frag2`), and settled is exactly the existence of a disciplined cut-free reconstruction of smaller weight for arbitrary contexts (`settled_iff_disciplined_cutfree`), collapsing over atomic `Γ` and verified against both the settled counterexample (`sq_satisfies_widened_criterion`) and the canonical residual (`hard_cutResidual_leaf_frag2`). `fig:elimination` draws the architecture. **The strictly-deep surface is inhabited; the Q-free census grows by twelve families; the criterion gains its closed form (`GbMDLStrictDeep.lean`, `GbMDLQFree.lean`, `GbMDLLeafSeq4.lean`)**: a kernel-checked instance satisfies the strictly-deep residual's whole hypothesis list with a fold-positive witness (`sd_strictDeepInhabited`, `inst_impRFold`, `inst_rowReduct`), the root census is complete — a strictly-deep use descends through one of eight non-leaf rule forms, cut roots never root-using, boxed roots carrying deep uses with no passivity (`deepUse_root_shape`, the eight root iffs) — so no root-level decomposition closes the residual, and the only located refuting edge is the refuted transfer target, where strictly-deep row data would refute the residual (`rankedStrictDeep_forbids_refuted`) while the cut-elimination step plus the carried input closure refute that inhabitation (`not_row_at_refuted_of_satClSStep_of_inputSatCl`) — an exact open dichotomy; twelve new shape families close the cut-root fold Q-free (shared atoms, conclusion implications with atomic consequents, box shapes, the double implication modulo one avoidance condition, five right-principal families, the atomic inner formula, the `x = c`/`y = c` degeneracies), composed into fifteen fold theorems including the mixed passive shapes, with the branch pair implying the fold under no closure hypothesis (`cutFold_of_branchPair_no_closure`) and the off-universe closure pinned exactly — determined on `sub a`, equal to the full `sub c` closure, sufficient, not necessary, and not a function of the row's shape data (`offSub_boundary`, `offSub_closure_independent`); the closed form `CutFree T Γ Δ k` — a budget-indexed cut-free search with one constructor per root rule and the discipline compiled into the contexts — characterizes exactly the cut-free derivations whose tails lie in the alphabet (`cutFree_iff_deriv_le`, both directions including the previously open completeness direction `cutFree_complete`), the criterion over one-implication contexts becomes settled iff a tail principal, a leaf test, or the bounded search (`settled_iff_tail_or_leaf_or_cutFree`), the settled counterexample satisfies the new disjunct while failing the other three (`sq_criterion_only_cutFree`), the canonical residual fails it (`hard_cutResidual_leaf_cutFree`), and the split is decidable (`settled_decidable_frag1`). `fig:elimination` draws the architecture. **The refuted edge is eliminated; the branch gains its closed form; the compound stripe closes (`GbMDLRefutedEdge.lean`, `GbMDLBranchGeneral.lean`, `GbMDLGenShape.lean`)**: no strictly-deep row data sits at the refuted transfer target (`not_strictDeepInhabited_refuted`) — in fact no use of the cut formula at all, the only possible use being an implication-left node along a cut spine whose saturation forces its premise tail into the singleton escape context, unsound in the one-world all-atoms-false frame (`not_uses_row_shape`, `false_of_sder_esc_left`) — so the residual's only located refuting edge is eliminated (`refuted_edge_eliminated`) and the strictly-deep residual survives at that candidate with no known counterexample anywhere, pinned to `SatClSStep` and `InputSatClUniform`; the branch is exactly the rule-by-rule recursion `BranchClosed` over the forbidden alphabet with canonical tails and a rank-bounded cut constructor (`leftBranch_iff_branchClosed`, `branchClosed_sound`, `branchClosed_complete`), the cut-free transplant is a decidable-per-budget sufficient criterion composing to the fold (`leftBranch_of_allowedCutFree`, `cutFold_of_allowedCutFree`, `branchCriterionDecidable`), and validity alone is kernel-refuted as sufficient (`validity_not_sufficient`); every Q-free family is generic in the inner formula, the compound census adds seventeen fresh shapes with the freshness condition forced by the inner implication's tail discipline, the coverage folds compose with the essential dichotomy (`compound_census_coverage`), and the next weight band closes — every cut with premise-weight sum at most four and a compound inner formula is settled (`settled_of_premise_sum_le_four_of_nonAtom`), every residual of weight at most ten has an atom cut formula (`cutResidual_atom_of_weight_le_ten`), and a compound-headed residual weighs at least eleven (`cutResidual_weight_ge_eleven_of_nonAtom`), with the frontier instance inhabiting the passive box-atom shape (`gbMDLGenShape_frontier_instance`). `fig:elimination` draws the architecture. **The residual is exactly the frontier cut; the alphabet closure is refuted; the essential compound shape is inhabited (`GbMDLEndgame.lean`, `GbMDLBranchDecide.lean`, `GbMDLEssCompound.lean`)**: the cut-elimination step for all ranks is exactly the frontier cut (`satClSStep_all_iff_frontierCut`) — the implication and box principal rows are theorems at every rank and component (`cutDeletion_of_principal_impR`, `cutDeletion_of_principal_box`), every root-pair instance at an implication or a box is one of those two rows (`principalPair_reduct`), the obligation-monotonicity row closes under the boxed-context tail discipline (`cutDeletion_of_principal_mon`), both contraction rows and the whole deletion class are theorems, and the disjoint-universe fragment is settled unconditionally at every rank (`satClSStep_of_avoid_univ`); the naive alphabet closure for the branch recursion is kernel-refuted at rank zero by a cut-free branch-shaped instance (`not_alphabet_closure`, `alphabet_closure_false` — the forbidden alphabet is contravariant in the canonical tails), so decidability of the exact criterion requires a finite bound on the cut candidates, while over the settled fragment the exact rank-zero criterion is a shared atom or a bottom on the left, decidable (`branchClosed_zero_atom_iff`, `branchClosed_zero_atom_decidable`, and both branches at rank zero); the essential compound shape is **inhabited with the fold true in both root shapes** (`mr_instance`, `lr_instance`, `essCompound_inhabited` — one with the off-universe closure failing via the branch closed form), a new closed route emerges on the right-root side by re-firing the outer right-implication (`cutFold_of_mem_right_of_mem_sub`, `cutFold_of_mem_right_of_offSub`), and the residual is the left-root shape with no route data plus the deep essential uses. `fig:elimination` draws the architecture. **The obligation-root pairs close unconditionally; the copying rows resolve to two disciplines; every branch is finitely bounded (`GbMDLObligationPairs.lean`, `GbMDLCopyRows.lean`, `GbMDLBranchBound.lean`)**: all three obligation-root pairs — `Mon`/`Mon` including the tail-meeting case, `Mon`/`D₁`, `Mon`/`D₂` in all principal configurations — are theorems at every rank and component with no tail hypothesis (`obligationRootPair_reduct`; `cutDeletion_of_principal_mon_mon`/`-mon_d1`/`-mon_d2`): the boxed-context tail discipline was an artifact of the canonical merged construction, not of the rows — re-merging the premises at their own tails and re-firing the right root at the cut's own conclusion passes the component from the parent's no-copy obligation — while the discipline itself is kernel-shown not determined by the row data (`tailDiscipline_not_determined`), and the cut-elimination step for all ranks is now equivalent to the frontier with the obligation pairs removed (`satClSStep_all_iff_frontierMinusObligation`); the five live-use copying rows resolve to their exact content (`leftCopyRow_census`) — the three re-firing rows conditional on the residual at their strictly-smaller inner cuts plus the tail avoidance at the commutant (kernel-shown not implied: `leftImpL_commutation_obstructed` and its two siblings), the two nested-cut rows conditional on the sibling subformula closure at the grown component — a component deficit, not a rank step (`leftCut_sibling_needed`, `rightCut_sibling_necessary`) — and all five closed unconditionally on the disjoint-universe fragment, the rows self-similar descent steps with no new cut formula; every branch admits a finite candidate list of cut formulas of rank at most the budget (`branchClosed_iff_exists_branchClosedA`), with the exact derivational content (`branchClosedA_iff_deriv`) and, on the settled fragments, the bound landed with no candidates at all — both branches at rank zero decidable through the bounded recursion (`branchClosed_zero_atom_decidable`, `leftBranch_zero_atom_bounded_decidable`) — while the uniform subformula candidate list is kernel-shown not implied (a cut-ful escape instance whose cut formula leaves the end sequent's universe, `not_cutsWithin_alphabet_freshW`). `fig:elimination` draws the architecture. **The discipline threads the induction; the sibling closure has two supply routes; the left-root transport fails at the inner tails (`GbMDLStrengthened.lean`, `GbMDLSibling.lean`, `GbMDLEssLeftRoot.lean`)**: the cut-elimination step strengthened with the tail discipline on both hypothesis and conclusion sides (`SatClSStepTail`) closes the node-size induction with the five disciplined rows consuming the strengthened hypothesis (`cutStepUpTo_all_of_frontierTail`), the component-carrying step for all ranks is exactly the strengthened frontier (`satClSStep_all_iff_frontierTail`), and where the invariant breaks is kernel-checked — the component grows by the cut formula's subformulas while the cut formula sits at the head of the premise context, so the discipline cannot be pushed through the cut rule (`seqAvoid_premise_left_impossible`/`_right_impossible`), with an inhabited row exhibiting the failing discipline (`refireRow_discipline_not_implied`); the nested-cut rows' sibling closure is supplied on exactly two routes — from the row data when the inner cut formula sits in the outer's subformulas (`leftCut_sibling_of_mem_sub`), and under the trace certificate where the closure holds because the inner formula is a cut formula (`leftCut_sibling_of_trace`) — with a family lower bound: the canonical nested reduct is saturated iff the sibling closure holds and every cut on the inner formula over a merge against the sibling requires it (`leftCutComm_satCl_iff_sibling_of_row`, `bCutMerge_satCl_imp_sibling_left`), while no global lower bound exists (both witnesses' obligations hold by cut-free derivations); the left-root transport fails at exactly the inner formula's subformulas outside the outer's at the right premise's premise — no congruence or compression repairs it — while new erasure and weakening routes compose (`cutFold_of_passive_y`, `cutFold_of_passive_x`, `cutFold_of_mem_y`) and the implication-left cell is inhabited with the closure failing and the fold true (`rl_instance`). `fig:elimination` draws the architecture. Remaining: the disciplines at the failing rows, the left-root residual's branch obligations, and the branch termination argument. |
| Pāṇini | The vārttika, 8.2.36 ff., 8.4.4 ff., 8.4.59, word-internal sandhi and non-adjacent-trigger ṇatva are done (`Tripadi3`, `SandhiInternal`, `Tripadi.natvaAux`). 8.3.60–63 and accent are closed as out of scope until the accented pāṭha and traditional commentaries are vendored with stated licences. |
| Kanseki Repository (Mozi, Daodejing, Zhouyi) | Closed as out of scope: no Kanseki repo states a licence, so no source text may be vendored; China's scriptural coverage is carried by the Lunyu, Mengzi, Daxue, Zhongyong and Shijing shards (licences in `data/corpus/shards/NOTICE.md`). |
| Bhagavad Gītā | Skipped: the GRETIL mirror (`sanskrit-texts/gretil-corpus`) has it only interleaved with commentary. |
| Calendars | A physically calibrated visibility model is closed as out of scope — no pinned observational dataset certifies it; the structural band is mechanized in `HijriSchemes`. The liturgical month-indexing is mechanized in `Core/Calendar/HebrewMonths` (`liturgicalLengths_sum`, `nisan_always_full`, `nisan_leap_shift`, `monthStarts_last`). |
| Gate 4 | More iterated proposer-sees-verdicts rounds; the harness and the logged exemplars are in `data/gate4/llm2/` and `scripts/gate4_loop.py`. |
| Tradition depth check | Done: `tests/test_tradition_depth.py` checks that each shard's locus depth equals `Tradition.unitDepth`. |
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

1. Clone, set up (§2), and run §6 end to end on `main`. Expect everything green and 256 tests passing.
2. GbMDL's remaining work is two kernel-checked shapes: the essential deep-use cut (used in both premises — the merge-based principal-clash bookkeeping plus the right-side conjuring leak `permuteR_sImpR_tail_leak`) and the open cut (`GbMDLInputSat.relocation_gap`: `⊢ p→p` against itself admits no `Discharge` although the sequent has a `SatCl` derivation — needs context-carrying promotion and an open-cut shape analysis). Everything else is mechanized, including the unconditional class endgame `gderiv_of_badCutFree`. LKu⁺ and LPr⁺ completeness are closed. Do not close either shape by assumption.
3. Otherwise pick from §9, using parallel workers with strict file ownership. Integrate in this order: register modules, then claims, then manuscript (with placeholders, formalisms and domain facts), then the §6 pipeline, render and validate, PR, CI, and merge only on the user's instruction.
