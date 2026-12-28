# Which premises matter?

Open [the interactive comparison](readings.html) in a browser from a local checkout. The file contains the trial results and needs no server. GitHub’s code viewer shows HTML as source. The [manuscript figures](manuscript/08_statistics_and_visualization.md) summarize the omissions and the single-fact trials for print.

## Compare two readings on the same reports

Start with **Japjī 20**. The checkboxes supply water and a stained understanding. The pooled control joins them. The matched rule needs water and dust, soap and cloth, or devotion to the Name and a stained understanding. Add dust and the two verdicts agree. **Switch reading** changes the rules while retaining the reports. Expand **Explore differences** to jump to any minimal disagreement.

The four bars count all input subsets for their pair. A subset counts once even if it admits several proofs. “A only” means A forces the goal and B admits a model without it. It says nothing about the truth of that goal outside the exercise. The [comparison library](../lean/Scripture/Core/Logic/Comparison.lean) also checks a stronger relation for each direction, allowing arbitrary inputs and every atom as goal. [Audit and reproduction](READINGS_AUDIT.md).

| Pair | What changes | Source and proof |
|---|---|---|
| Japjī, stanza 20 | Match each treatment with its own condition, then intentionally pool the images. The local lines retain editorial pause marks. | [Ang 4](https://www.srigranth.org/servlet/gurbani.gurbani?Action=Page&Param=4&g=1&h=1&k=1&p=1&r=1&t=1) · [Shabad OS loci](../data/corpus/shards/japji.loci) · [Lean](../lean/Scripture/Sikh/Cleansing.lean) |
| Laws of Hammurabi §§196–199 | Retain or remove the injured person’s status in the one-mina clause. A separate typed table covers both injuries and three historical categories. | [Johns, 1903](https://www.gutenberg.org/ebooks/17150) · [loci](../data/corpus/shards/hammurabi.loci) · [Lean](../lean/Scripture/Mesopotamian/Remedies.lean) |
| Tattvārthasūtra 1.1–3 | Contrast the alternative origins of right vision with a control that requires both. The sample contains the Sanskrit root texts, without the modern commentary. | [1.2](https://www.wisdomlib.org/jainism/book/tattvartha-sutra-with-commentary/d/doc1084585.html) · [1.3](https://www.wisdomlib.org/jainism/book/tattvartha-sutra-with-commentary/d/doc1084586.html) · [Lean](../lean/Scripture/Jain/Origins.lean) |
| Yasna 19.6 | Attach recall locally or across all alternatives in the English rendering. | [Mills](https://avesta.org/yasna/) · [Lean](../lean/Scripture/Zoroastrian/Recitation.lean) |

For an existing upstream cache, run `python scripts/corpora.py fetch --only hammurabi`. For an offline copy of [the pinned ASCII edition](https://www.gutenberg.org/files/17150/17150.txt), append `--from-file /path/to/17150.txt`. The digest is checked before the cache is replaced. The numbered clauses are 1–65 and 100–282. The unnumbered editorial notice and epilogue are excluded.

## From one omission to all combinations

Choose **Deuteronomy 19:15**, then **Choose starting facts**. Clear any one witness. Each of the three pairs still meets the modeled threshold. Clear a second witness and the threshold fails. Repeating one report cannot supply a second identity. A test restricted to one omission at a time would miss the dependency.

The two lists below the table run additional trials. A **minimal sufficient set** keeps exactly the indicated facts. A **minimal blocking set** removes exactly the indicated facts. Minimal means no proper subset works. A larger set can still be minimal. In **Analects 8.2**, removing the common condition stops all warnings. Removing all four traits does too. Each of the four is necessary for that second removal to succeed.

- **Choose starting facts** covers the complete power set of the listed inputs, including no facts. It keeps every rule. Select a combination under the table to jump directly to it.
- **Omit two rules** removes an unordered pair. Both numbers refer to the original list, before either deletion. The other rules and all starting facts remain.
- **Follow the derivation** starts at round zero. A new round may use only facts from the preceding round. A blank result at a deadline says the proof has not reached that atom yet. Only the final least model has the countermodel guarantee.
- **Start with one fact** also allows intermediate atoms and the goal as inputs. These do not have to be among the reading’s usual starting facts.

In Euclid, supply just the four comparisons with shared standards. Both component equalities follow, then the equality of totals. Now start with the total alone. The converse fails mathematically too, as the [explicit example](../lean/Scripture/Greek/CommonNotions.lean) shows.

For the two Yasna readings, retain only **Undertone then aloud**. Local recall permits the promise, shared recall does not. Add **Mental recall** and switch readings using the same two facts. The [agreement proof](../lean/Scripture/Zoroastrian/Recitation.lean) covers every goal whenever recall is supplied. The two versions model the scope of one English translation.

## Three experiments to try

- **Remove a rule.** In the Gītā reading, omit the bridge from disordered memory to lapse of memory. Six facts remain forced, through disordered memory. Assigning false to the remaining three satisfies every retained rule. This gives a concrete counterexample to the claim that ruin must still follow.
- **Remove a starting fact.** In the Yoga reading, omit absorption on A while retaining absorption on B. All three practices still occur somewhere. No single object now has the full triple. The [general proof](../lean/Scripture/Yoga/Samyama.lean) goes further and constructs a case where each pair shares an object.
- **Start with one fact.** In the discourse on reeds, either fact suffices for the other. Now choose the experiment that omits the starting fact. The same two implications force neither fact. A cycle can transmit support but cannot supply its own starting point.

Each trial begins again with the full reading. The URL fragment records the reading, experiment and zero-based selection. The symbol ∧ joins premises that must hold together. A filled dot means every model of the selected rules and starting facts contains that atom. An open dot means the atom can be false. Positive Horn rules also admit the all-true valuation, so an open dot never establishes a negation.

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
| Deuteronomy 19:15 | Count distinct witnesses to one matter. The named cases leave a choice between an exact list and a lower bound beyond three. The explorer uses only three slots. | [OSHB loci](../data/corpus/shards/oshb.loci) · [proof](../lean/Scripture/Biblical/Witnesses.lean) |
| Qurʾān 5:89 | Three primary alternatives and a separate conditional fast. A missing report of performance does not prove inability. The two starting sets exercise the same rules. | [Tanzil loci](../data/corpus/shards/quran.loci) · [proof](../lean/Scripture/Islamic/Oath.lean) |
| Analects 8.2 | Four parallel warnings share an explicit lack of ritual propriety. Their last step is an editorial grouping of outcomes. | [Lunyu loci](../data/corpus/shards/lunyu.loci) · [proof](../lean/Scripture/Confucian/Ritual.lean) |
| Euclid, Elements I | A comparison with mathematical reasoning. Common notions one and two license direct and mediated routes to equal totals. The numerical example uses natural numbers. | [Heiberg text](https://github.com/vodhash/one-page-papers/blob/6bad4cef7cacd746f671a24e9ac37aa1b220355c/papers/mathematics/euclid-elements-i/text.md#L63-L65) · [loci](../data/corpus/shards/elements.loci) · [proof](../lean/Scripture/Greek/CommonNotions.lean) |
| Yasna 19.6 | Compare two possible scopes of mental recall in Mills. The performance atoms preserve order and assume intact recitation. Section 7 addresses omissions. | [Mills, SBE 31, p. 261](https://commons.wikimedia.org/wiki/File:Sacred_Books_of_the_East_-_Volume_31.djvu) · [parallel edition](https://avesta.org/yasna/) · [proof](../lean/Scripture/Zoroastrian/Recitation.lean) |

The new Greek shard contains the opening sections of Book I in Heiberg order. Paths begin with 1 for definitions, 2 for postulates or 3 for common notions, then give the item number. Editorial brackets survive even when a bracketed stretch spans several entries. It does not contain the later propositions. Add these files to an existing cache with `python scripts/corpora.py fetch --only elements`. The separate sample includes the first two common notions and an English excerpt of Yasna 19.6.

The [Nidānasaṃyutta selection](../data/corpus/shards/nidana.loci) includes SN 12.1, 12.2, 12.15, 12.20, 12.23 and 12.67. It is a selection of complete root files, with headings omitted and body segments joined by section. Paths use the book code, ordinal within this selection and section. Display references retain the canonical discourse number. To add these pins to a pre-existing complete cache, run `python scripts/corpora.py fetch --only nidana` in the project environment. Use a full fetch on a fresh checkout.

[Reading notes](../data/readings.yaml) bind local witnesses by locus and content address. The page generator verifies the digest prefix against the actual blob. It embeds selected public-domain sample and Pāli material. Other witnesses retain the [terms of their editions](../data/corpus/shards/NOTICE.md). The Gītā reading uses glosses and an external locator. No Gītā edition has been added as a shard.

## What Lean checks

[Consequence.lean](../lean/Scripture/Core/Logic/Consequence.lean) connects the [existing Horn closure](../lean/Scripture/Core/Logic/Horn.lean) to two independent specifications. One describes truth in all models. The other describes finite proof trees with supplied facts as leaves. The theorems `complete` and `verdict` connect all three. The theorem `separating_model` gives an explicit model when a query fails. The proof of `failure_persists` extends that conclusion to any further subset of the remaining rules and facts.

[Support.lean](../lean/Scripture/Core/Logic/Support.lean) proves that the sublist enumeration covers every selection. `prune` reduces any success to a minimal one. The theorem `blocks_iff_hits` states that a set of removed facts blocks the goal exactly when it intersects every minimal support. `within_iff` gives the separate meaning of intermediate rounds. Each trial links to the relevant general proof. The related passage theorem is contextual and may address a different starting set.

The [Lean export](../lean/Reports/Export.lean) evaluates each reading, every individual rule omission, every individual starting-fact omission and every possible singleton start, along with all starting subsets, rule pairs, minimal supports, minimal cuts and bounded rounds. The HTML only selects those rows. [Independent tests](../tests/test_readings.py) enumerate Boolean valuations and intersect the models for every trial. Text selection, atom labels and interpretive choices remain editorial.

After changing the definitions, build Lean and regenerate the statistics before running `python scripts/readings.py`. Use `python scripts/readings.py --check` to verify the committed page. The [handoff](HANDOFF.md) covers the remaining evidence and manifest steps.
