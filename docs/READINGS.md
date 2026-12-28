# Which premises matter?

Open [the interactive comparison](readings.html) in a browser from a local checkout. The file contains the trial results and needs no server. GitHub’s code viewer shows HTML as source. The [manuscript figures](manuscript/08_statistics_and_visualization.md) summarize the omissions and the single-fact trials for print.

## Three experiments to try

- **Remove a rule.** In the Gītā reading, omit the bridge from disordered memory to lapse of memory. Six facts remain forced, through disordered memory. Assigning false to the remaining three satisfies every retained rule. This gives a concrete counterexample to the claim that ruin must still follow.
- **Remove a starting fact.** In the Yoga reading, omit absorption on A while retaining absorption on B. All three practices still occur somewhere. No single object now has the full triple. The [general proof](../lean/Scripture/Yoga/Samyama.lean) goes further and constructs a case where each pair shares an object.
- **Start with one fact.** In the discourse on reeds, either fact suffices for the other. Now choose the experiment that omits the starting fact. The same two implications force neither fact. A cycle can transmit support but cannot supply its own starting point.

Each trial begins again with the full reading. The URL fragment records the reading, experiment and zero-based selection. A plus sign joins the premises of one rule. A filled dot means every model of the selected rules and starting facts contains that atom. An open dot means the atom can be false. Positive Horn rules also admit the all-true valuation, so an open dot never establishes a negation.

## Passages and editorial choices

Each row describes a proposed reading. Similar diagrams can encode different kinds of relation. The formalization makes no claim of doctrinal identity, historical influence or empirical causation.

| Passage | Reading and limitation | Source and proof |
|---|---|---|
| Bhagavad Gītā 2.62–63 | The two memory expressions get distinct atoms. A proposed one-way implication connects them. The first atom means dwelling on sense objects. | [Sanskrit text](https://sa.wikisource.org/w/index.php?oldid=408369) · [proof](../lean/Scripture/Dharmic/Gita.lean) |
| Udāna 1.3 and SN 12.1 | Arising and cessation run in the same order over different predicates. Inferring absence from absence would require additional necessity assumptions. | [Ud 1.3](../data/corpus/shards/udana.loci) · [SN 12.1](../data/corpus/shards/nidana.loci) · [proof](../lean/Scripture/Buddhist/DependentOrigination.lean) · [necessity and sufficiency](../lean/Scripture/Buddhist/Paticcasamuppada.lean) |
| SN 12.67 §7 | Name-and-form and consciousness support one another. This local pair rules out a strictly increasing rank for these edges. | [Pāli root](https://github.com/suttacentral/bilara-data/blob/f6d46478c00fe266557f4520d0ca6cf3af7a9f05/root/pli/ms/sutta/sn/sn12/sn12.67_root-pli-ms.json) · [proof](../lean/Scripture/Buddhist/DependentOrigination.lean) |
| Daodejing 42 | A term becomes reachable by following successive occurrences of 生. No direct Dao-to-myriad edge appears among those clauses. | [Wang Bi recension](https://zh.wikisource.org/w/index.php?oldid=14096719#四十二章) · [sample](../data/upstream/sample_corpus.json) · [proof](../lean/Scripture/Daoist/Generation.lean) |
| Yoga Sūtras 3.1–4 | Read *ekatra* as requiring concentration, meditation and absorption on a common object. The trial uses two possible objects. | [GRETIL loci](../data/corpus/shards/yogasutra.loci) · [proof](../lean/Scripture/Yoga/Samyama.lean) |
| Tattvārthasūtra 1.1 | The three jewels together define the path. Reaching the path atom says nothing about attainment of liberation. | [Sample](../data/upstream/sample_corpus.json) · [proof](../lean/Scripture/Jain/ThreeJewels.lean) |
| Mishnah Avot 3:17 | Both atoms name absences. The separate constructive result identifies the logical cost of a general upgrade to positive equivalence. | [Torat Emet loci](../data/corpus/shards/mishnah_avot.loci) · [proof](../lean/Scripture/Talmudic/Flour.lean) |
| Romans 5:3–4 | Carry the repeated verb into the elliptical clauses of verse 4. The direction supports hope from affliction without entailing the converse. | [SBLGNT loci](../data/corpus/shards/sblgnt.loci) · [proof](../lean/Scripture/Christian/Romans.lean) |

The [Nidānasaṃyutta selection](../data/corpus/shards/nidana.loci) includes SN 12.1, 12.2, 12.15, 12.20, 12.23 and 12.67. It is a selection of complete root files, with headings omitted and body segments joined by section. Paths use the book code, ordinal within this selection and section. Display references retain the canonical discourse number. To add these pins to a pre-existing complete cache, run `python scripts/corpora.py fetch --only nidana` in the project environment. Use a full fetch on a fresh checkout.

[Reading notes](../data/readings.yaml) bind local witnesses by locus and content address. The page generator verifies the digest prefix against the actual blob. It embeds selected public-domain sample and Pāli material. Other witnesses retain the [terms of their editions](../data/corpus/shards/NOTICE.md). The Gītā reading uses glosses and an external locator. No Gītā edition has been added as a shard.

## What Lean checks

[Consequence.lean](../lean/Scripture/Core/Logic/Consequence.lean) connects the [existing Horn closure](../lean/Scripture/Core/Logic/Horn.lean) to two independent specifications. One describes truth in all models. The other describes finite proof trees with supplied facts as leaves. The theorems `complete` and `verdict` connect all three. The theorem `separating_model` gives an explicit model when a query fails. The proof of `failure_persists` extends that conclusion to any further subset of the remaining rules and facts.

The [Lean export](../lean/Reports/Export.lean) evaluates each reading, every individual rule omission, every individual starting-fact omission and every possible singleton start. The HTML only selects those rows. [Independent tests](../tests/test_readings.py) enumerate Boolean valuations and intersect the models for every trial. Text selection, atom labels and interpretive choices remain editorial.

After changing the definitions, build Lean and regenerate the statistics before running `python scripts/readings.py`. Use `python scripts/readings.py --check` to verify the committed page. The [handoff](HANDOFF.md) covers the remaining evidence and manifest steps.
