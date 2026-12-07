# Findings

A structured synthesis of what is formally established, by tradition. Point-in-time snapshot; regenerate the
underlying numbers with `scripts/stats.py` and read claim-by-claim detail in [`FORMALIZATION_MAP.md`](FORMALIZATION_MAP.md).
Every theorem named here is kernel-checked under the gates in §4 of `HANDOFF.md`; nothing is asserted without a
proof the elaborator accepts.

## At a glance

| Measure | Value |
| --- | --- |
| Registered Lean modules | 103 (L0 9 · L1 16 · L2 9 · L3 16 · L4 53) |
| Declarations audited by the kernel gates | 14,499 |
| Authored theorems | 1,225 |
| Registered axiom | 1 (`Scripture.Biblical.Theology.Creation.fiat_creation`) |
| Tracked `sorry` | 1 (`revelation_22_20`) |
| Pinned corpora | 23 shards, 96,267 content addresses |
| Formalization-map claims | 207 |
| Publication figures | 26, all computed from the Lean exports and generated summaries |
| Python test suite | 253 passing, 98.5 % branch coverage of `src/` |

## Findings by tradition

Counts are authored (non-generated) theorems per registered module; flagships are the results a reader should know first.

| Tradition | Modules | Thms | Flagship certified result |
| --- | ---: | ---: | --- |
| **Biblical** | 42 | 387 | The Benzmüller (2026) 30-theory dataset ported with all 159 of its axioms made explicit hypotheses; Gödel's *original* inconsistency proved axiom-free; the SBLGNT apparatus of John with its edition-agreement rule sourced. |
| **Vedic** | 10 | 312 | The Mīmāṃsā deontic family — bMDL, the cut-free sequent calculus GbMDL (sound, complete, decidable, semantic cut, explicit finite-model property and an EXPTIME bound), and LPr⁺/LKu⁺ (Prābhākara/Kumārila) with soundness; plus Pāṇinian sandhi and Piṅgala's prosody. |
| **Core** | 20 | 144 | The shared engines: corpus provenance (`Blob.verify_sound`, SHA-256-locked), the exact Menger corroboration checker (`ExactCert.maximal`), the Julian-day-number and calendar bases, and the argumentation/CF2/deontic/Horn cores. |
| **Islamic** | 9 | 99 | Kernel-certified isnād corroboration on two real datasets — Muhaddithat Networks (33 exact Menger certificates) and Multi-IsnadSet (14,155 reconstructed sanad chains over 7,748 Ṣaḥīḥ Muslim hadiths, 400 kernel-checked certificates) — plus a whole-corpus corroboration of 13 by checked flow decomposition; exact farāʾiḍ shares after ʿawl and radd. |
| **Talmudic** | 3 | 49 | Rabbi Ishmael's thirteen middot as the CF2 relation algebra (a 512-relation census) and the kinyan analysis of Kiddushin 1:3–5. |
| **Judaic** | 4 | 63 | The Hebrew calendar (Hillel II's lo ADU cycle, fourteen year types), the nineteen-year Metonic cycle, gematria/abjad/isopsephy under one place-value law, and Sefer Yetzirah. |
| **Chinese** | 3 | 39 | The Daxue (Great Learning), Mohist *móu* reasoning, and nuclear-hexagram dynamics in the Yijing (every hexagram reaching an attractor in two steps). |
| **Buddhist** | 3 | 34 | Paṭiccasamuppāda (dependent origination), the tetralemma (Catuṣkoṭi), and Dignāga's wheel of reasons (Hetucakra). |
| **Jain** | 2 | 28 | Sevenfold predication (*syādvāda*) shown non-compositional: the component bhaṅgas fix the compound for exactly 35 of 49 pairs. |
| **Christian** | 2 | 20 | The Easter computus (always 22 March–25 April, always a Sunday) and Greek isopsephy under the shared letter-numeral law. |
| **Navya-Nyāya** | 2 | 18 | Padārtha and vyāpti, with a Cubical Agda bridge; the Panday–Ghosh port finds 6 of 15 theorems false as stated and gives corrections. |
| **Stoic** | 1 | 14 | The five indemonstrable syllogisms (Alexandrian form) with their modes. |
| **Sikh** | 1 | 13 | The Mūl Mantar. |
| **Oral** | 1 | 5 | The Ifá oral corpus, encoded from its divination verses. |

## Cross-cutting results

These are the methods that recur across traditions, and the load-bearing facts they certify.

- **Exact corroboration, not counted chains.** Menger's theorem turns "how many independent transmission routes"
  into a minimum vertex cut, and a node-split max-flow certificate pins each instance to an exact number the kernel
  checks. Applied to three real isnād graphs, including a whole-corpus value reached by a checked flow decomposition
  rather than by deciding a reachability closure that exhausts memory at that size.
- **Proof-theoretic completeness where it holds, and honest gaps where it does not.** GbMDL is sound, complete and
  decidable with semantic cut admissibility and an explicit exponential bound; syntactic cut elimination is recorded
  open behind a machine-checked blocker (`four_not_invertible`). LPr⁺/LKu⁺ carry soundness, with their completeness
  converse documented open rather than assumed.
- **Calendars as total computable functions.** Easter, the Hebrew year and the tabular Hijri scheme are certified as
  bijections or bounds over exported ranges, not sampled.
- **One source of truth for numbers.** Every measured quantity in the manuscript is injected from `data/` through
  template variables; a CI lint rejects a hard-coded measured literal, so a picture and a theorem cannot drift apart.

## Trust profile

The library stands on exactly one registered axiom and one tracked `sorry`, both named and both deliberate:

- `Scripture.Biblical.Theology.Creation.fiat_creation` — the single registered axiom, confined to L4 doctrine.
- `Scripture.Biblical.Theology.Eschatology.revelation_22_20` — the single tracked `sorry`.

Everything else reduces to `propext`, `Quot.sound` and `Classical.choice`. Gates 2–3 re-audit every declaration on
each build; a new premise enters only as a hypothesis or class binder, never as an axiom — which is how the Benzmüller
port turned 159 source axioms into explicit hypotheses.

## Open work

Tracked in [`../TODO.md`](../TODO.md) and the roadmap chapter. The largest remaining items are deliberate, not
oversights: syntactic cut elimination for GbMDL (blocker formalised), the LKu/LPr completeness converse (documented
open), Pāṇini's vārttikas and internal sandhi beyond book 8 (text access), Kanseki texts (no licence stated), Gate-4
iterated proposal loops, and further calendar schemes.