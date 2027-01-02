# Findings

A structured synthesis of what is formally established, by tradition. The numbers in the tables are generated from `data/` by `scripts/doc_facts.py`, and claim-by-claim detail is in [`FORMALIZATION_MAP.md`](FORMALIZATION_MAP.md). Every theorem named here is kernel-checked under the gates `lake build` runs; nothing is asserted without a proof the elaborator accepts.

## At a glance

<!-- facts
| Measure | Value |
| --- | --- |
| Registered Lean modules | {{lean.modules.n}} (L0 {{lean.per_layer.l0.modules}} · L1 {{lean.per_layer.l1.modules}} · L2 {{lean.per_layer.l2.modules}} · L3 {{lean.per_layer.l3.modules}} · L4 {{lean.per_layer.l4.modules}}) |
| Lines of Lean | {{lean.lines}} |
| Declarations audited by the kernel gates | {{lean.declarations}} |
| Named theorems | {{lean.theorems}} |
| Registered axiom | 1 (`Scripture.Biblical.Theology.Creation.fiat_creation`) |
| `sorry` | {{ledger.sorry}} |
| Pinned corpora | {{shards.count.n}} shards, {{shards.units}} stored rows, {{shards.distinct}} distinct addresses |
| [Interactive readings](READINGS.md) | {{trials.readings}} readings, {{trials.closures}} full closure trials and {{trials.stages}} bounded rounds |
| Formalization-map claims | {{fmap.claims}} |
| Bibliography entries | {{bib.entries}} |
| Python test suite | {{python.tests}} passing, {{python.coverage}} branch coverage of `src/` |
-->
| Measure | Value |
| --- | --- |
| Registered Lean modules | 193 (L0 9 · L1 22 · L2 9 · L3 85 · L4 68) |
| Lines of Lean | 91,559 |
| Declarations audited by the kernel gates | 22,298 |
| Named theorems | 4,287 |
| Registered axiom | 1 (`Scripture.Biblical.Theology.Creation.fiat_creation`) |
| `sorry` | 0 |
| Pinned corpora | 26 shards, 96,596 stored rows, 96,593 distinct addresses |
| [Interactive readings](READINGS.md) | 22 readings, 912 full closure trials and 156 bounded rounds |
| Formalization-map claims | 795 |
| Bibliography entries | 63 |
| Python test suite | 411 passing, 96.3% branch coverage of `src/` |
<!-- /facts -->

## Findings by tradition

Modules are registered modules under `Scripture.<Tradition>`; theorems are authored (not elaborator-generated) theorems in them. The flagship is the result a reader should know first.

<!-- facts
| Tradition | Modules | Theorems | Flagship certified result |
| --- | ---: | ---: | --- |
| **Greek** | {{trad.Greek.modules}} | {{trad.Greek.theorems}} | Euclid’s common notions via direct or mediated component equalities. Equal totals do not recover the summands. |
| **Zoroastrian** | {{trad.Zoroastrian.modules}} | {{trad.Zoroastrian.theorems}} | Two scopes for recall in Yasna 19.6. The readings agree when recall is established. |
| **Confucian** | {{trad.Confucian.modules}} | {{trad.Confucian.theorems}} | Parallel warnings in Analects 8.2 share a condition. |
| **Daoist** | {{trad.Daoist.modules}} | {{trad.Daoist.theorems}} | The four steps of Daodejing 42 reach the myriad things without a direct edge. |
| **Dharmic** | {{trad.Dharmic.modules}} | {{trad.Dharmic.theorems}} | The descent of Bhagavad Gītā 2.62–63 breaks between the two memory terms when the proposed link is removed. |
| **Yoga** | {{trad.Yoga.modules}} | {{trad.Yoga.theorems}} | In Yoga Sūtras 3.1–4, pairwise overlap among the objects of the practices can fail to give a common object. |
| **Vedic** | {{trad.Vedic.modules}} | {{trad.Vedic.theorems}} | The Mīmāṃsā deontic family: bMDL; the cut-free sequent calculus GbMDL (sound, complete, decidable, semantic cut admissibility, an explicit finite model property and an EXPTIME bound); and LPr⁺ and LKu⁺, the Prābhākara and Kumārila logics, sound and complete end to end. Also Pāṇinian sandhi, the tripādī and Piṅgala's prosody. |
| **Biblical** | {{trad.Biblical.modules}} | {{trad.Biblical.theorems}} | The Benzmüller (2026) {{notes.modules}}-theory dataset ported with all {{notes.axioms}} of its axioms made explicit hypotheses; Gödel's *original* inconsistency proved axiom-free; the SBLGNT apparatus of John with its edition-agreement rule sourced. |
| **Core** | {{trad.Core.modules}} | {{trad.Core.theorems}} | The shared engines: corpus provenance (`Blob.verify_sound`, SHA-256-locked), the exact Menger corroboration checker (`ExactCert.maximal`), the Julian-day-number and calendar bases, and the argumentation, CF2, deontic and Horn cores. |
| **Islamic** | {{trad.Islamic.modules}} | {{trad.Islamic.theorems}} | Kernel-certified isnād corroboration on two real datasets: Muhaddithat Networks ({{menger.certificates}} exact Menger certificates, and a whole-corpus corroboration of {{corpus_flow.corroboration}} by a checked flow decomposition) and Multi-IsnadSet ({{mis.chains}} reconstructed sanad chains over {{mis.hadiths}} Ṣaḥīḥ Muslim hadiths, {{mis.kernel_checked}} kernel-checked certificates); exact farāʾiḍ shares after ʿawl and radd. |
| **Judaic** | {{trad.Judaic.modules}} | {{trad.Judaic.theorems}} | The Hebrew calendar (Hillel II's *lo ADU* rule, {{dom.hebrew_years.year_types.words}} year types), the nineteen-year Metonic cycle, gematria, abjad and isopsephy under one place-value law, and Sefer Yetzirah. |
| **Talmudic** | {{trad.Talmudic.modules}} | {{trad.Talmudic.theorems}} | Rabbi Ishmael's middot and Talmudic dispute loops under CF2 (a census of all {{dom.af.frameworks}} three-argument frameworks), and the kinyan analysis of Kiddushin 1:3–5. |
| **Chinese** | {{trad.Chinese.modules}} | {{trad.Chinese.theorems}} | The Daxue (Great Learning), Mohist *móu* inference as monotonicity, and nuclear-hexagram dynamics in the Yijing (all {{dom.yijing.hexagrams}} hexagrams fall into {{dom.yijing.basins.words}} basins). |
| **Buddhist** | {{trad.Buddhist.modules}} | {{trad.Buddhist.theorems}} | Paṭiccasamuppāda (dependent origination), the tetralemma (catuṣkoṭi), and Dignāga's wheel of reasons (hetucakra). |
| **Jain** | {{trad.Jain.modules}} | {{trad.Jain.theorems}} | Sevenfold predication (*syādvāda*) shown not truth-functional: over two standpoints, in {{dom.syadvada.non_compositional}} of the {{dom.syadvada.classes}} classes of component bhaṅgas the compound is not determined. |
| **Christian** | {{trad.Christian.modules}} | {{trad.Christian.theorems}} | The Easter computus (always between 22 March and 25 April, always a Sunday) and Greek isopsephy under the shared letter-numeral law. |
| **Navya-Nyāya** | {{trad.NavyaNyaya.modules}} | {{trad.NavyaNyaya.theorems}} | Padārtha and vyāpti, with a Cubical Agda bridge; the Panday–Ghosh port finds six of fifteen theorems false as stated and gives corrections. |
| **Stoic** | {{trad.Stoic.modules}} | {{trad.Stoic.theorems}} | The five indemonstrable syllogisms (Alexandrian form) and Chrysippus's first *thema*. |
| **Sikh** | {{trad.Sikh.modules}} | {{trad.Sikh.theorems}} | The Mūl Mantar, its oneness a satisfiable but non-logical premise. |
| **Oral (Ifá)** | {{trad.Oral.modules}} | {{trad.Oral.theorems}} | The Ifá oral corpus as ℤ₂⁸, encoded from its divination verses. |
| **Gate 4 round** | {{trad.Generated.modules}} | {{trad.Generated.theorems}} | Proposals accepted in an iterated proposer round, revised against the gate's verdicts and logged in `data/gate4/llm2/`. |
-->
| Tradition | Modules | Theorems | Flagship certified result |
| --- | ---: | ---: | --- |
| **Greek** | 1 | 6 | Euclid’s common notions via direct or mediated component equalities. Equal totals do not recover the summands. |
| **Zoroastrian** | 1 | 6 | Two scopes for recall in Yasna 19.6. The readings agree when recall is established. |
| **Confucian** | 1 | 4 | Parallel warnings in Analects 8.2 share a condition. |
| **Daoist** | 1 | 3 | The four steps of Daodejing 42 reach the myriad things without a direct edge. |
| **Dharmic** | 1 | 4 | The descent of Bhagavad Gītā 2.62–63 breaks between the two memory terms when the proposed link is removed. |
| **Yoga** | 1 | 3 | In Yoga Sūtras 3.1–4, pairwise overlap among the objects of the practices can fail to give a common object. |
| **Vedic** | 79 | 3,190 | The Mīmāṃsā deontic family: bMDL; the cut-free sequent calculus GbMDL (sound, complete, decidable, semantic cut admissibility, an explicit finite model property and an EXPTIME bound); and LPr⁺ and LKu⁺, the Prābhākara and Kumārila logics, sound and complete end to end. Also Pāṇinian sandhi, the tripādī and Piṅgala's prosody. |
| **Biblical** | 43 | 396 | The Benzmüller (2026) 30-theory dataset ported with all 159 of its axioms made explicit hypotheses; Gödel's *original* inconsistency proved axiom-free; the SBLGNT apparatus of John with its edition-agreement rule sourced. |
| **Core** | 24 | 207 | The shared engines: corpus provenance (`Blob.verify_sound`, SHA-256-locked), the exact Menger corroboration checker (`ExactCert.maximal`), the Julian-day-number and calendar bases, and the argumentation, CF2, deontic and Horn cores. |
| **Islamic** | 11 | 137 | Kernel-certified isnād corroboration on two real datasets: Muhaddithat Networks (33 exact Menger certificates, and a whole-corpus corroboration of 13 by a checked flow decomposition) and Multi-IsnadSet (14,155 reconstructed sanad chains over 7,748 Ṣaḥīḥ Muslim hadiths, 400 kernel-checked certificates); exact farāʾiḍ shares after ʿawl and radd. |
| **Judaic** | 4 | 63 | The Hebrew calendar (Hillel II's *lo ADU* rule, fourteen year types), the nineteen-year Metonic cycle, gematria, abjad and isopsephy under one place-value law, and Sefer Yetzirah. |
| **Talmudic** | 4 | 53 | Rabbi Ishmael's middot and Talmudic dispute loops under CF2 (a census of all 512 three-argument frameworks), and the kinyan analysis of Kiddushin 1:3–5. |
| **Chinese** | 3 | 39 | The Daxue (Great Learning), Mohist *móu* inference as monotonicity, and nuclear-hexagram dynamics in the Yijing (all 64 hexagrams fall into four basins). |
| **Buddhist** | 4 | 42 | Paṭiccasamuppāda (dependent origination), the tetralemma (catuṣkoṭi), and Dignāga's wheel of reasons (hetucakra). |
| **Jain** | 4 | 37 | Sevenfold predication (*syādvāda*) shown not truth-functional: over two standpoints, in 7 of the 36 classes of component bhaṅgas the compound is not determined. |
| **Christian** | 3 | 23 | The Easter computus (always between 22 March and 25 April, always a Sunday) and Greek isopsephy under the shared letter-numeral law. |
| **Navya-Nyāya** | 2 | 18 | Padārtha and vyāpti, with a Cubical Agda bridge; the Panday–Ghosh port finds six of fifteen theorems false as stated and gives corrections. |
| **Stoic** | 1 | 14 | The five indemonstrable syllogisms (Alexandrian form) and Chrysippus's first *thema*. |
| **Sikh** | 2 | 18 | The Mūl Mantar, its oneness a satisfiable but non-logical premise. |
| **Oral (Ifá)** | 1 | 5 | The Ifá oral corpus as ℤ₂⁸, encoded from its divination verses. |
| **Gate 4 round** | 1 | 10 | Proposals accepted in an iterated proposer round, revised against the gate's verdicts and logged in `data/gate4/llm2/`. |
<!-- /facts -->

## Cross-cutting results

These are the methods that recur across traditions, and the load-bearing facts they certify.

- **Exact corroboration, not counted chains.** Menger's theorem turns "how many independent transmission routes" into a minimum vertex cut, and a node-split max-flow certificate pins each instance to an exact number the kernel checks. It is applied to real isnād graphs, including a whole-corpus value reached by a checked flow decomposition rather than by deciding a reachability closure that exhausts memory at that size.
- **Completeness where it holds, and exact boundaries where it is open.** GbMDL is sound, complete and decidable with semantic cut admissibility and an explicit exponential bound; LPr⁺ and LKu⁺ are complete end to end. Syntactic cut elimination for GbMDL is reduced to an exactly characterized residual; a uniform reduct at its four census shapes remains open, and the paper records it as open rather than assuming it.
- **Calendars as total computable functions.** Easter, the Hebrew year and the tabular Hijri scheme are certified as bijections or bounds over exported ranges, not sampled.
- **One source of truth for numbers.** Every measured quantity in the paper is injected from `data/` through template variables, and a lint rejects a hard-coded measured literal. The README and this file are generated the same way, so a figure, a sentence and a theorem cannot drift apart.

## Trust profile

The library stands on exactly one registered axiom and contains no `sorry`:

- `Scripture.Biblical.Theology.Creation.fiat_creation` is the single registered axiom, confined to Layer-4 doctrine.
- The eschatological promise (Revelation 22:20) enters as the explicit hypothesis `Promise.witnessed`. The kernel certifies its logical status instead of faking a proof: `promise_not_forced` shows it is not logically forced, and `promise_consistent` shows it is satisfiable.

Everything else reduces to `propext`, `Quot.sound` and `Classical.choice`. Gates 2–3 re-audit every declaration on each build; a new premise enters only as a hypothesis or class binder, never as an axiom. That is how the Benzmüller port turned the dataset's source axioms into explicit hypotheses.

## Open work

Tracked in [`../TODO.md`](../TODO.md) and the roadmap section of the paper. The largest remaining items are deliberate, not oversights: a uniform reduct for GbMDL's residual cut family, rules 8.3.60–63 and accent pending a licensed accented pāṭha, the Kanseki Repository texts (no license stated), observed calendars (no pinned observational dataset), and the soundness and faithfulness theorems of the Panday–Ghosh paper, which refer to undefined semantics.
