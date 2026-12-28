# Audit of the comparative readings

This review started from `46969654403db92093f0c500285f681ca8de06c2`. It covers the corpus reader, comparative interpretations, Lean export, browser and manuscript. It does not adjudicate the translations, historical relationships or doctrinal truth. The [reading guide](READINGS.md) records the interpretive choices.

## Findings and regression cases

| Observation | Why it matters | Resolution and evidence |
|---|---|---|
| Summing each shard’s address count overstates the size of the union. The three addresses at [Iti 103:4–6](../data/corpus/shards/itivuttaka.loci#L623-L625) recur at [Snp 3.12:5–7](../data/corpus/shards/suttanipata.loci#L825-L827). | A shared payload adds a storage row in another shard without adding a new address. A numeric path alone can also name different passages in different shards. | The [shard index](../data/corpus/shards/index.json) now reports both totals. The builder compares the actual text at shared addresses. An independent test computes the union from all [locus tables](../data/corpus/shards/). Lookups retain the shard name. |
| A static passage theorem could be labeled as the proof of a different trial. The Romans proof of hope assumes the full chain, even while a user is deleting a link. | A correct theorem could appear to certify the opposite result. A misspelled namespace could also match a short theorem name. | The explorer distinguishes a related passage theorem from the applicable general theorem. It checks the exact declaration, kind and source module against the compiled inventory. See [the generator](../scripts/readings.py) and [negative tests](../tests/test_readings.py). |
| Header checks alone permitted truncated payloads or extra bytes. Unchecked duplicate locations and editorial fields could discard evidence or replace computed results. | A plausible display could diverge from its source. | [Blob tests](../tests/test_corpus_ingest.py) exercise malformed tables, offsets, ordering, UTF-8 and payload identities. [Shard tests](../tests/test_corpus_shards.py) reject duplicate positions and reference names. The page generator rejects duplicate note keys and fields outside its editorial schema. |
| In the first draft of pair deletion, removing a lower rule before a higher one shifted the latter's position. | The ordered pair of zero-based indices 2 and 0 in the conditional fast case could discard the fourth rule, even though the first and third were selected. The ascending export never used that order. | The revised [operator](../lean/Scripture/Core/Logic/Support.lean) deletes the higher index first. `pair_swap` and `pair_same` prove symmetry and idempotence. [The concrete regression](../lean/Scripture/Islamic/Oath.lean) checks reversed, repeated and goal-changing pairs. |

## What the tests establish

The table of complete closures is checked against the intersection of all Boolean models of the retained rules and facts. The tests enumerate every supplied-fact subset, compare each unordered pair of removed rules and recover every minimal sufficient and blocking set independently. They compare early rounds with a separate shortest-proof calculation that relaxes rule heights in reverse order.

The intermediate stages have a different contract. Before saturation, an atom missing from a row can still appear later. Only a completed closure can serve as the displayed countermodel. The [proof of the depth bound](../lean/Scripture/Core/Logic/Support.lean) relates synchronous forward chaining to bounded derivability.

A typed atom or content address cannot establish that an English gloss captures its source. The positive rules do not enforce mutually exclusive alternatives. The witness slots stand for distinct identities by construction. The explorer enumerates combinations of the declared starting facts with all rules fixed, or removes one or two rules with the starting facts fixed. It does not enumerate arbitrary simultaneous edits to facts and rules.

## Reproduce

From a built checkout with the pinned source cache, run the following commands in the project environment.

```bash
(cd lean && lake build)
python scripts/corpora.py check
python scripts/stats.py --check
python scripts/readings.py --check
python -m pytest tests/test_readings.py tests/test_corpus_ingest.py tests/test_corpus_shards.py
python scripts/evidence.py --check
```

The [handoff](HANDOFF.md) gives the full regeneration sequence. In the [interactive comparison](readings.html), try the two readings of Yasna 19.6. With the same facts selected, compare the results after withdrawing recall.
