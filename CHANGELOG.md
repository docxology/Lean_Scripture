# Changelog

All notable changes to this project are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); the versioning follows
[Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [0.2.1] — 2026-12-07

Incremental release carrying issue #11. No Lean module, declaration, theorem,
corpus or claim count changed, and the kernel invariants of §4 of `HANDOFF.md`
are unchanged from `0.2.0`; this release adds verification tooling only.

### Added

- **Gate 4 revision loops** (issue #11). A revision-loop harness
  (`src/gate4_loop.py`, with the thin CLI `scripts/gate4_loop.py`) drives a
  candidate through successive Gate 4 revisions, recording per-round convergence
  and a per-round summary. The demonstration committed under `data/gate4/loop/`
  genuinely converges rather than passing by construction: round 1 is rejected on
  a real citation error — its anchor quote is absent from the pinned
  `mishnah_berakhot` shard — and round 2 corrects the anchor against the pinned
  corpus and is accepted. A CI check and a unit-test suite for the new module
  accompany it.

### Kernel invariants (unchanged)

The registered axiom (`Scripture.Biblical.Theology.Creation.fiat_creation`), the
tracked sorry (`revelation_22_20`), the layer registration and the audited
declaration count are unchanged from `0.2.0`.

## [0.2.0] — 2026-12-07

First tagged and published release. `0.1.0` was the initial packaging version
and was never tagged or published; `0.2.0` is the first live release and cuts
from the verified `main` state.

### Added

- **Hijri calendar parameterisation** (issue #9). A `Scheme` structure
  parameterises the leap-pattern offset and the epoch. The offset-independent
  structural theorems — `daysBefore_split`, `yearLength`, `cycle` (30 years =
  10631 days for every offset) and `isLeap_periodic` — are proved generically.
  The Friday, Thursday and rotated schemes are instantiated; the Thursday-epoch
  anchor (1 Muḥarram 1 AH = Thursday 15 July 622 Julian, JDN 1948439) is
  verified by `decide`, not assumed. The closed-form inverse is documented as
  offset-14-specific rather than claimed generically.
- **Pingala row numbering.** `rowNo` with the mutual-inverse pair
  `rowNo_nasta` / `rowNo_uddista`, closing the 1-based row-numbering gap.
- **Pingala base-case verifications.** `matraWords_zero`, `matraWords_one`,
  `fib_small`, `matra_count_small`, and the meru boundary corollary
  `meru_beyond_diagonal`.
- **Hebrew month-gap arithmetic.** `conj_gap_identity` and
  `conjunction_gaps_month_sized`: consecutive mean conjunctions are always 29
  or 30 days apart (the ḥaser / kesidrah dichotomy).
- **Formalization map** extended to 207 claims, each registered against a real
  compiled declaration.
- **Roadmap issues #8–#17** scoping the remaining open work by tier.

### Changed

- Documentation synced to measured state: README, `docs/FINDINGS.md` and
  `docs/README.md` declaration / theorem / claim / test counts regenerated from
  `data/evidence.json`.
- Manuscript: a JDN shared-axis architecture note, a Hijri parameterisation
  note, and honest rescoping of the Pingala and calendar prose.

### Fixed

- CI `stats.py --check` staleness: `data/stats/declarations.jsonl` and
  `summary.json` regenerated so the kernel-gate audit matches the Lean sources.

### Kernel invariants (unchanged)

- 103 registered modules; exactly one registered axiom (`fiat_creation`);
  exactly one tracked `sorry` (`revelation_22_20`); zero unapproved axioms.

## [0.1.0] — initial packaging (never tagged)

Initial five-layer Lean 4 formalisation: corpus shards, statistics, figures and
the manuscript pipeline. Never tagged or published; superseded by `0.2.0`.
