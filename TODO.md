# TODO

The roadmap follows the paper's limits-and-future-work section (`docs/manuscript/09_limits_and_future_work.md`). What is delivered is summarized in [`docs/FINDINGS.md`](docs/FINDINGS.md) and itemized, release by release, in [`CHANGELOG.md`](CHANGELOG.md). This file lists what is open and what blocks it.

## Open

- [ ] **GbMDL syntactic cut elimination.** Rank-zero elimination, the Lellmann–Pattinson saturated variant with its full case matrix, and the exact reduction of the rank step to the residual are proved. Open: a uniform reduct at the residual's four census shapes (the tail disciplines and sibling closures). The fold's deficit discipline is reduced, not decided. The latest modules are `GbMDLEssRows`, `GbMDLFoldConstr` and `GbMDLCandList`.
- [ ] **Gate 4.** More iterated proposer-sees-verdicts rounds (`scripts/gate4_loop.py`, logs in `data/gate4/`).
- [ ] **HTML equation numbers.** Needs AMS tags in the template's MathJax, a change on the template side.

## Blocked by access or licensing

- [ ] **Pāṇini 8.3.60–63 and accent.** Wait for a licensed, accented pāṭha and the traditional commentaries.
- [ ] **Kanseki Repository texts** (Mozi, Daodejing, Zhouyi). No Kanseki repository states a license, so no source text may be vendored. China's scriptural coverage is carried by the Lunyu, Mengzi, Daxue, Zhongyong and Shijing shards.
- [ ] **Bhagavad Gītā.** The GRETIL mirror holds it only interleaved with commentary.
- [ ] **Observed calendars.** A physically calibrated visibility model needs a pinned observational dataset; the structural band is mechanized in `HijriSchemes`.
- [ ] **Panday–Ghosh soundness and faithfulness.** The paper's theorems refer to semantics it does not define, so they cannot be stated.
