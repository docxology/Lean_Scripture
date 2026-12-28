# `docs/` — technical index

## Lean package (`../lean/`)

| Path | Layer | Role / headline declarations |
|---|---|---|
| `Scripture/Core/Corpus/Tradition.lean` | L0 | `Tradition`, canons, `unitDepth` |
| `Scripture/Core/Corpus/Locus.lean` | L0 | `Locus T`, `WellFormed`, `mk?_wellFormed` |
| `Scripture/Core/Corpus/PartialIso.lean` | L0 | `PartialIso`, `trans`, `symm`, `alignment_tac` |
| `Scripture/Core/Corpus/SHA256.lean` | L0 | pure-Lean SHA-256, FIPS vectors (`#guard_msgs`) |
| `Scripture/Core/Corpus/Blob.lean` | L0 | `SCRB` reader, `lookup` (`@[implemented_by]`), `verify`, `strictlySorted_nodup` |
| `Scripture/Core/Corpus/Generated/Sample.lean` | L0 | generated metadata; `uids_nodup`, `all_wellFormed` |
| `Scripture/Core/Corpus/LookupMain.lean` | L0 | `scripture-lookup` executable |
| `Scripture/Biblical/Versification.lean` | L0 | `psalms`, `malachi`, `joel`; `psalms_bijective_count` |
| `Scripture/Biblical/Morphology.lean` | L1 | OSHB AST; `parse_print`, `print_injective` |
| `Scripture/Vedic/Panini.lean` | L1 | sandhi; `rewrite_total`, `step_decreases`, `derive_normal` |
| `Scripture/Islamic/Tajwid.lean` | L1 | `partition_exact`, `classes_disjoint` |
| `Scripture/Chinese/Yijing.lean` | L1 | ℤ₂⁶; `nuclear_two_steps`, `reversal_symmetric_count` |
| `Scripture/Oral/Ifa.lean` | L1 | ℤ₂⁸; `meji_count`, `index_injective` |
| `Scripture/Core/Provenance/Graph.lean` | L2 | `CriticalGraph`, `RankCert.no_cycle` |
| `Scripture/Core/Provenance/Corroboration.lean` | L2 | `disjoint_le_cut`, `bottleneck`, `grade` |
| `Scripture/Biblical/Apparatus.lean` | L2 | `pericopeAdulterae`, `commaJohanneum` |
| `Scripture/Islamic/Isnad.lean` | L2 | `chainVerdict`, `classify`, `intentions_corroboration_le_one` |
| `Scripture/Core/Logic/Horn.lean` | L3 | `close_closed`, `close_least`, `close_add_comm`, `toDFA` |
| `Scripture/Core/Logic/Consequence.lean` | L3 | `complete`, `verdict`, `separating_model` and premise omission |
| `Scripture/Core/Logic/Support.lean` | L3 | `supported_iff`, `blocks_iff_hits`, `pair_swap`, `within_iff` |
| [Comparative readings](READINGS.md) | L4 | Gītā, Udāna, SN, Daodejing, Yoga, Jain path, Avot, Romans, Deuteronomy, Qurʾān, Analects, Euclid and Yasna |
| `Scripture/Core/Logic/Argumentation.lean` | L3 | `acyclic_unique_stable` |
| `Scripture/Core/Logic/Deontic.lean` | L3 | SDL, `Obl`, `best_exists`, `obl_D` |
| `Scripture/Islamic/Fiqh.lean` | L3 | prayer chapter, purity automaton, `illa_is_intoxication` |
| `Scripture/Biblical/Levitical.lean` | L3 | `LeviticalM`, `strange_fire_untypable` |
| `Scripture/Talmudic/Sugya.lean` | L3 | `oddLoop_no_stable`, `evenLoop_two_stable`, `stamped_unique` |
| `Scripture/Vedic/Mimamsa.lean` | L3 | `sdl_syena_collapse`, `syena_consistent`, `syena_violation` |
| `Scripture/Core/Logic/Modal.lean` | L4 | `scott_T3`, `scott_modal_collapse`, `anderson_T3`, `anderson_avoids_collapse` |
| `Scripture/Core/Logic/FDE.lean` | L4 | `explosion_fails`, `k3_submatrix`, `fifth_value_changes_logic` |
| `Scripture/Core/Logic/Syadvada.lean` | L4 | `seven`, `bhanga_surjective`, `not_compositional` |
| `Scripture/Core/Logic/Intensional.lean` | L4 | `uip`, `routes_distinct` |
| `Scripture/Buddhist/Catuskoti.lean` | L4 | `sunya_sunya_consistent` |
| `Scripture/Jain/Saptabhangi.lean` | L4 | `pot_all_three` |
| `Scripture/NavyaNyaya/Padartha.lean` | L4 | `coextension_without_identity`, `delimitor_matters`, `double_absence` |
| `Scripture/NavyaNyaya/Vyapti.lean` | L4 | `vyapti_asymmetric`, `kevalanvayi_vyatireka_vacuous` |
| `Scripture/Chinese/Mohist.lean` | L4 | `ride_monotone`, `robber_case`, `love_antitone` |
| `Scripture/Biblical/Theology/Ontological.lean` | L4 | doctrinal restatements with premises visible |
| `Scripture/Biblical/Theology/Trinity.lean` | L4 | `naive_identity_collapse`, `one_God`, `opposed_relations_need_filioque` |
| `Scripture/Biblical/Theology/Creation.lean` | L4 | **axiom** `fiat_creation`, `exNihilo_satisfiable` |
| `Scripture/Biblical/Theology/Eschatology.lean` | L4 | hypothesis `Promise.witnessed`; `promise_not_forced`, `promise_consistent` |
| `Scripture/Audit/*.lean` | — | registry, gates, check |
| `Reports/{Ledger,Stats,Export}.lean` | — | report printers run with `lake env lean` (ledger, per-declaration statistics, domain exports) |

## Python (`../src/`)

| Module | Role |
|---|---|
| `lake_orchestrator.py` | `run_lake`, `run_lake_build`, `check_file` (exit 127 without Lake) |
| `corpus_ingest.py` | NFC, SHA-256, uid64, `SCRB` packing, manifest and Lean stub |
| `axiom_ledger.py` | parse `#scripture_ledger`, render `AXIOM_LEDGER.md` |
| `premises.py` | Lean ↔ `PREMISES.md` sync, source-level layer DAG |
| `candidate_gate.py` | Gate 4 (kernel-anchored acceptance) |
| `formalization_map.py` | `CLAIMS` → `file:line` anchors |
| `evidence.py` | measured facts for the manuscript (`data/evidence.json`) |
| `stats.py` | parse `Reports/Stats.lean` and `Reports/Export.lean`; quantiles, Spearman ρ, axiom profiles, domain census (`data/stats/`) |
| `figures.py` | the matplotlib publication figures and `figure_registry.json` from `data/stats/` |
| `manifest.py` | `MANIFEST_SHA256.txt` |
