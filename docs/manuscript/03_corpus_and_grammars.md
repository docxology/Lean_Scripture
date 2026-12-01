# Corpora and grammars (Layers 0–1) {#sec:corpus}

## Loci indexed by canon, with no privileged Bible

Every address is a `Locus T` indexed by a `Tradition` value. The index fixes both the canon and its unit system:

- `biblical .protestant66` and `biblical .tanakh` are different indices;
- `talmudic .bavli` addresses `[tractate, daf, amud]`;
- `vedic .rig` addresses `[maṇḍala, sūkta, ṛc]`.

::: {.definition #def:locus title="Locus"}
For a tradition $T$ with unit depth $d(T)$, a *locus* of $T$ is a path $(p_1,\dots,p_{d(T)})$ of positive naturals together with a 64-bit content id. The smart constructor `Locus.mk?` returns a locus exactly for well-formed paths (`Locus.mk?_wellFormed`), and loci of different traditions have different types even when their paths coincide.
:::

## A binary corpus contract that keeps text out of the elaborator

Elaborating each verse of a large corpus as a top-level definition exhausts the elaborator. The corpus contract therefore separates text from metadata.

1. **Ingestion.** `scripts/ingest.py` normalizes each unit to Unicode NFC and hashes it with SHA-256. The unit's `uid` is the first eight digest bytes, read big-endian. The texts go into a flat `SCRB` blob: a header, an index sorted by uid, and a payload.
2. **Metadata stub.** The ingester also writes a generated Lean module containing only metadata. The kernel checks three invariants on it, each by `rfl` or `decide`:
   - cardinality (`entries_length`);
   - strictly increasing uids, hence no collisions (`uids_strictly_sorted`, `uids_nodup`);
   - well-formed loci for every row (`all_wellFormed`).
3. **Lean-side SHA-256.** The library contains a dependency-free FIPS 180-4 SHA-256 (`Scripture.Core.Corpus.SHA256`). Build-time `#guard_msgs` tests check it against the FIPS vectors. The executable `scripture-lookup verify` re-hashes every payload in Lean and compares the result with the index. Two independent implementations (Python's `hashlib` and Lean) therefore agree on all {{corpus.sample_units}} sample units. The sample spans Hebrew, Arabic, IAST Sanskrit, Pāli, classical Chinese and English.
4. **Determinism.** CI regenerates the blob, manifest and stub and requires byte equality with the committed files (Gate 1).

The committed sample is deliberately small and in the public domain. It holds Genesis, John, Psalms and Malachi in the KJV, the consonantal Leningrad text of Genesis 1:1, a Mishnah incipit, unvocalized Qurʾān 1:1 and al-Bukhārī 1, Ṛgveda 1.1.1, Dhammapada 1, Tattvārthasūtra 1.1, and passages from the Daodejing, Mozi 45 and Yijing hexagram 1. Full corpora go through the same pipeline under their own licences and are not committed.

## Pinned upstream shards, rebuilt byte for byte

{{shards.count.Words}} larger corpora are fetched at pinned commits (or, for object storage, pinned by the SHA-256 of every file in `data/upstream/sources.lock.json`) and packed by `scripts/corpora.py` into one `SCRB` shard each. Each shard comes with a manifest and a locus table that maps every source reference to its content address.

{{shards.table}}

: The pinned-upstream shards, generated from `data/corpus/shards/index.json` and `data/upstream/sources.yaml`. The Hebrew Bible is the Westminster Leningrad Codex with the OSHB morphology [@oshb].

Together the shards hold {{shards.units}} distinct addresses for {{shards.source_units}} source units. A repeated verse is one text and therefore one address, and the locus table still resolves every reference. Normalization is a recorded decision, not a silent one. NFC changes the byte sequence of {{shards.by.oshb.nfc_changes}} of the {{shards.by.oshb.source_units}} Hebrew verses (combining marks are reordered, the text is canonically equivalent), and that normalization is applied. The Tanzil licence forbids changing the text, so the Qurʾān shard is verbatim, and the build records that NFC would have altered {{shards.by.quran.nfc_changes}} of its verses.

The shards are too large to elaborate, so their invariants are discharged by a checker whose soundness is a kernel theorem.

::: {.theorem #thm:verify-sound title="Checker soundness"}
For every byte array $b$, if `Blob.verify` accepts $b$ then the index uids of $b$ are pairwise distinct and every payload re-hashes to its own uid (`Blob.verify_sound`):

\begin{equation}
\label{eq:verify-sound}
\mathtt{verify}\ b = \mathtt{true} \implies \mathrm{Nodup}(\mathrm{uid}_1,\dots,\mathrm{uid}_n) \wedge \forall i \le n,\ \mathrm{uid64}(\mathrm{text}_i) = \mathrm{uid}_i .
\end{equation}
:::

CI fetches the pinned upstreams, rebuilds every shard byte for byte and runs the compiled checker of [@thm:verify-sound] over all of them. Each shard keeps its upstream licence, recorded in a notice next to the blobs. The Ṛgveda is CC BY-NC-SA, so that shard is non-commercial; its accent marks are dropped, as in GRETIL's own plain text. GRETIL and CText themselves are unreachable from the build environment, so the Ṛgveda comes from a GitHub mirror of GRETIL's TEI files. The Kanseki Repository's classical Chinese texts were not sharded, because none of their repositories states a licence; the Lunyu stands in for CText.

`Blob.lookup` shows the `@[implemented_by]` pattern. The kernel sees a linear-scan specification, while compiled code runs a binary search. Because `implemented_by` is a trusted compiler pragma, we do not claim it is verified. The `verify` executable re-checks the sample instead.

## Versification alignments as certified partial bijections

A `PartialIso α β` is a pair of partial maps with proofs that each inverts the other wherever it is defined. Partial isomorphisms compose (`PartialIso.trans`) and reverse (`symm`).

::: {.proposition #prop:psalms title="Psalm numbering"}
The certified Masoretic → Septuagint psalm map is a partial bijection defined on exactly {{dom.psalms.aligned}} of the {{dom.psalms.total}} Masoretic psalms; it refuses the two merges (MT 9–10, 114–115) and the two splits (MT 116, 147) (`psalms_bijective_count`).
:::

Three classical versification divergences are certified:

- **Psalms, MT ↔ LXX/Vulgate.** The certified map covers exactly the one-to-one ranges and refuses merges and splits:
  - MT 9–10 → LXX 9 and MT 114–115 → LXX 113 are merges;
  - MT 116 → LXX 114–115 and MT 147 → LXX 146–147 are splits.

  Hence `psalms_bijective_count`: exactly 144 of 150 psalms align. Psalm 23 is LXX 22 (`psalm23_is_lxx22`).
- **Malachi.** English 4:1–6 = Hebrew 3:19–24 (`elijah_verse`: English 4:5 ↦ Hebrew 3:23).
- **Joel.** English 2:28–32 = Hebrew 3:1–5, and English 3 = Hebrew 4 (`spirit_poured`).

A reusable tactic, `alignment_tac`, discharges the inverse obligations. It splits every branch of the range conditions and closes the arithmetic with `omega`.

## Hebrew and Aramaic morphology with a round-trip theorem

Open Scriptures Hebrew Bible tags such as `HVqp3ms` (Hebrew, verb, qal, perfect, third person, masculine, singular) or `HR/Ncfsa` (a preposition prefix, then a feminine singular absolute common noun) get a typed abstract syntax, a printer and a parser [@oshb].

::: {.theorem #thm:parse-print title="Morphology round trip"}
For every well-formed analysis $m$, parsing its printed code returns $m$ (`parse_print`):

\begin{equation}
\label{eq:parse-print}
\forall m,\ \mathrm{WellFormed}(m) \implies \mathtt{parse}(\mathtt{print}(m)) = \mathtt{some}\ m .
\end{equation}
:::

::: {.corollary #cor:print-injective title="Codes are unambiguous"}
Distinct well-formed analyses never share a code (`print_injective`).
:::

The proof is compositional. Each one-character field code has a proven inverse, each segment parses from the front of the stream (`parseSeg_toChars`), and a fuel argument handles `/`-separated sequences. The abstract syntax covers the full OSHB tag set: all 27 Hebrew and 26 Aramaic stems (`Stem.ofCode_code`), every verb-form letter, nouns, proper names, adjectives, pronouns, particles, prepositions with and without the article, and the suffix types. Optional fields absent from a code are typed `none` and printed as OSHB's placeholder.

Coverage is measured, not asserted, and [@thm:parse-print] is what makes the measurement meaningful. `Reports/Export.lean` runs the verified parser over every distinct morphology code in the committed `oshb` shard. All {{dom.oshb.codes}} codes ({{dom.oshb.hebrew_codes}} Hebrew, {{dom.oshb.aramaic_codes}} Aramaic), covering all {{dom.oshb.tokens}} tagged words of the codex, parse, print back to the identical string, and pass the well-formedness check. The same run counts {{dom.oshb.verb_tokens}} verbal forms in {{dom.oshb.stems_attested}} attested stems, of which the qal accounts for {{dom.oshb.stems.hebrew_qal}} (see *Statistics and visualizations*).

## Pāṇinian vowel sandhi: total, terminating and priority-ordered

Five sūtras of *Aṣṭādhyāyī* 6.1 are applied with Pāṇini's exception-first (*apavāda*) priority:

1. 6.1.101 *akaḥ savarṇe dīrghaḥ* (homorganic vowels merge into the long vowel);
2. 6.1.88 *vṛddhir eci* (vṛddhi before *e/ai/o/au*);
3. 6.1.87 *ād guṇaḥ* (guṇa after *a/ā*);
4. 6.1.77 *iko yaṇ aci* (*i/u/ṛ* become semivowels before a vowel);
5. 6.1.78 *eco 'yavāyāvaḥ* (*e/ai/o/au* become *ay/āy/av/āv* before a vowel).

::: {.theorem #thm:sandhi title="Vowel sandhi is total, terminating and normalizing"}
Let $w(v)=2$ for a simple vowel and $3$ for a diphthong. Then (i) every vowel junction has a rewrite (`rewrite_total`); (ii) every sūtra step strictly lowers the weight of the junction, checked over all 144 junctions (`step_decreases`); and (iii) every derivation ends in a hiatus-free normal form (`derive_normal`).
:::

The termination argument of [@thm:sandhi] is therefore a finite, auditable computation. The following derivations are checked by `decide`:

- *deva + indra → devendra*;
- *mahā + ṛṣi → maharṣi*;
- *iti + api → ityapi*;
- *su + āgatam → svāgatam*;
- *vidyā + ālaya → vidyālaya*;
- *kavi + indra → kavīndra*;
- *deva + aiśvarya → devaiśvarya*;
- *ne + anam → nayanam*;
- *po + anam → pavanam*.

Rule priority is observable: for *i + i*, 6.1.101 pre-empts 6.1.77, and for *a + e*, 6.1.88 pre-empts 6.1.87.

## The tripādī in sūtra order: retroflexion, assimilation, accent and optional forms

`Scripture.Vedic.Tripadi` continues into the last three quarters of book 8, where rules apply strictly in sūtra order. It models {{sutras.tripadi.words}} sūtras over a phoneme stream with pada and compound boundaries:

- 8.3.34 *visarjanīyasya saḥ* (visarga to *s* before a voiceless consonant);
- 8.4.1–2 *raṣābhyāṃ no ṇaḥ samānapade* and *aṭkupvāṅnumvyavāye 'pi* (retroflexion of *n* after *r*, *ṛ* or *ṣ* in the same pada, across vowels, *h y v r*, velars, labials, *ā* and *num*), with 8.4.37 *padāntasya* (never at pada end);
- 8.4.40 *stoḥ ścunā ścuḥ* and 8.4.41 *ṣṭunā ṣṭuḥ* (palatal and retroflex contact assimilation), with 8.4.44 *śāt* (no palatalization after *ś*);
- 6.1.158 *anudāttaṃ padam ekavarjam* and 8.4.66 *udāttād anudāttasya svaritaḥ* (one udātta per pada; svarita after it).

Every derivation returns the trace of sūtras that fired. *rāmaḥ ca* passes through 8.3.34 and then 8.4.40 to *rāmaś ca* (`ramas_ca`). Feeding the vowel-sandhi output *rāma + ina* into the tripādī yields *rāmeṇa*, so 6.1.87 feeds ṇatva (`ramena`). Blocking is checked as well: *arcanā*, *darśana* and *rathena* keep their dental *n*, and *praśna* keeps its *n* only because of 8.4.44 (`prasna_without_8_4_44` shows the form the pass would produce without it). Four results hold for every input, not just the examples.

::: {.theorem #thm:natva title="Invariants of ṇatva and accent"}
For every phoneme stream: (i) ṇatva changes nothing but *n* to *ṇ* (`natva_neutral`); (ii) without an *r*, *ṛ* or *ṣ* trigger it is the identity (`natva_untriggered`); (iii) it never rewrites the final phoneme, which is 8.4.37 (`natva_padanta`); and (iv) a pada accented by 6.1.158 and 8.4.66 keeps exactly one udātta (`accent_one_udatta`), as in Ṛgveda 1.1.1 *agním īḷe* (`agnim_ile`).
:::

In this module the name *rāmāyaṇa* is given as one unit; pracaya and the lexical placement of the accent, which is input, are not modelled. The rules it leaves out are added next. `Scripture.Vedic.Tripadi2` extends the fragment to {{sutras.tripadi_all.n}} sūtras without changing the base pipeline, whose traces the theorems above fix:

- word-final sandhi: 8.2.30 *coḥ kuḥ*, 8.2.39 *jhalāṃ jaśo 'nte*, 8.3.23 *mo 'nusvāraḥ*, 8.4.55 *khari ca*;
- the visarga before sibilants, velars and labials (8.3.35–37);
- ṇatva across the members of a name (8.4.3), blocked by a *g* in the prior member, as in *ṛgayana* (`rgayana`);
- the blockers 8.4.42–43 (`madhulit_tarati`);
- the optional 8.4.45, 8.4.56 and 8.4.63.

Optional rules return *sets* of forms: *tat śivaḥ* yields both *tac śivaḥ* and *tac chivaḥ* (`tac_chivah`).

::: {.theorem #thm:optional title="Optional rules extend, never replace, the obligatory derivation"}
For every rule list and every input: not applying an optional rule is always one of its outcomes (`mem_optScan_self`), and the form produced by the obligatory rules alone is always among the derived forms (`obligatory_mem_derive`). Outside names, the 8.4.3-aware ṇatva coincides with that of 8.4.1–2 (`natvaC_nonsamjna`).
:::

The vārttika that makes 8.4.45 obligatory before nasal suffixes (*ṣaṇṇām*) is not modelled. All three modules are fragments. Porting the roughly 4,000 sūtras [@kiparsky2009architecture] is future work, and they are its template.

## Tajwīd: a decidable partition for *nūn sākinah* and *tanwīn*

The four treatments of an unvowelled *nūn* are decidable predicates over Arabic code points:

- *iẓhār* before the six throat letters;
- *idghām* before *yarmalūn*: with *ghunnah* before *yāʾ*, *nūn*, *mīm*, *wāw*, without it before *lām* and *rāʾ*;
- *iqlāb* before *bāʾ*;
- *ikhfāʾ* before the other fifteen letters.

::: {.proposition #prop:tajwid title="The nūn sākinah partition"}
The four classes have sizes 6 + 6 + 1 + 15 (`class_sizes`), are pairwise disjoint, and together are a permutation of the 28 consonants (`partition_exact`).
:::

A stream scanner classifies junctions in vocalized text, as in *min rabbihim*, *min baʿdi* and *anʿamta*.

## Yijing and Ifá as binary hypercubes

A hexagram is an element of ℤ₂⁶. If the bottom line is taken as the most significant bit, Shao Yong's *Xiantian* order is binary counting, the correspondence Leibniz recognized. The Fu Xi trigram order is binary 7 to 0 (`fuxi_order_binary`).

::: {.proposition #prop:hexagrams title="Hexagram symmetries and nuclear dynamics"}
Over all 64 hexagrams: complement and reversal are commuting involutions; exactly 8 hexagrams are reversal-symmetric (`reversal_symmetric_count`); and the nuclear-hexagram map sends every hexagram into {Qian, Kun, Jiji, Weiji} within two steps, with Qian and Kun fixed and Jiji ↔ Weiji a 2-cycle (`nuclear_two_steps`).
:::

Ifá's 256 *odù* are ℤ₂⁸. Exactly 16 are principal (*méjì*) and 240 are combinations, and the indexing is a bijection onto `Fin 256`. We deliberately fix no lineage-specific seniority order.

## Sefer Yetzirah: the alphabet's classes and its 231 gates

`Scripture.Judaic.SeferYetzirah` checks the combinatorics of *Sefer Yetzirah*, not its cosmology.

::: {.proposition #prop:yetzirah-classes title="Mothers, doubles and simples"}
The 22 letters split into 3 mothers (א מ ש), 7 doubles (ב ג ד כ פ ר ת) and 12 simples, and each letter lies in exactly one class (`partition_counts`, `class_unique`).
:::

The "231 gates" are the unordered pairs of letters, and their count is an instance of a general theorem.

::: {.theorem #thm:gates title="The gates"}
For every list of $n$ elements, twice the number of its unordered pairs is $n(n-1)$ (`pairs_length_mul`), and for a list without repeats every pair joins two distinct elements (`pairs_distinct`). Hence the alphabet has 231 gates, each joining two distinct letters (`gates_231`, `gates_distinct`).
:::

::: {.proposition #prop:yetzirah-involutions title="Doubles, contraries and mothers"}
Switching a double between its hard and soft articulation is an involution without fixed points, giving 14 articulations (`toggle_involutive`, `articulations_14`); the book's seven contrary pairs, from wisdom and folly to grace and ugliness, form the same structure on 14 qualities (`contrary_involutive`, `contrary_ne`); and the three mothers correspond one-to-one to air, water and fire (`mother_element_bijective`).
:::

Which double carries which contrary pair differs between recensions and is not modelled.

