# Corpora and grammars (Layers 0–1) {#sec:corpus}

## Canon-parametric loci

Every address is a `Locus T` indexed by a `Tradition` value. The index fixes both the canon and its unit system:

- `biblical .protestant66` and `biblical .tanakh` are different indices;
- `talmudic .bavli` addresses `[tractate, daf, amud]`;
- `vedic .rig` addresses `[maṇḍala, sūkta, ṛc]`.

A smart constructor accepts only paths of the tradition's depth with positive components (`Locus.mk?_wellFormed`).

## The binary corpus contract

Elaborating each verse of a large corpus as a top-level definition exhausts the elaborator. The corpus contract therefore separates text from metadata.

1. **Ingestion.** `scripts/ingest.py` normalizes each unit to Unicode NFC and hashes it with SHA-256. The unit's `uid` is the first eight digest bytes, read big-endian. The texts go into a flat `SCRB` blob: a header, an index sorted by uid, and a payload.
2. **Metadata stub.** The ingester also writes a generated Lean module containing only metadata. The kernel checks three invariants on it, each by `rfl` or `decide`:
   - cardinality (`entries_length`);
   - strictly increasing uids, hence no collisions (`uids_strictly_sorted`, `uids_nodup`);
   - well-formed loci for every row (`all_wellFormed`).
3. **Lean-side SHA-256.** The library contains a dependency-free FIPS 180-4 SHA-256 (`Scripture.Core.Corpus.SHA256`). Build-time `#guard_msgs` tests check it against the FIPS vectors. The executable `scripture-lookup verify` re-hashes every payload in Lean and compares the result with the index. Two independent implementations (Python's `hashlib` and Lean) therefore agree on all 17 sample units. The sample spans Hebrew, Arabic, IAST Sanskrit, Pāli, classical Chinese and English.
4. **Determinism.** CI regenerates the blob, manifest and stub and requires byte equality with the committed files (Gate 1).

The committed sample is deliberately small and in the public domain. It holds Genesis, John, Psalms and Malachi in the KJV, the consonantal Leningrad text of Genesis 1:1, a Mishnah incipit, unvocalized Qurʾān 1:1 and al-Bukhārī 1, Ṛgveda 1.1.1, Dhammapada 1, Tattvārthasūtra 1.1, and passages from the Daodejing, Mozi 45 and Yijing hexagram 1. Full corpora go through the same pipeline under their own licences and are not committed.

`Blob.lookup` shows the `@[implemented_by]` pattern. The kernel sees a linear-scan specification, while compiled code runs a binary search. Because `implemented_by` is a trusted compiler pragma, we do not claim it is verified. The `verify` executable re-checks the sample instead.

## Certified alignments

A `PartialIso α β` is a pair of partial maps with proofs that each inverts the other wherever it is defined. Partial isomorphisms compose (`PartialIso.trans`) and reverse (`symm`). Three classical versification divergences are certified:

- **Psalms, MT ↔ LXX/Vulgate.** The certified map covers exactly the one-to-one ranges and refuses merges and splits:
  - MT 9–10 → LXX 9 and MT 114–115 → LXX 113 are merges;
  - MT 116 → LXX 114–115 and MT 147 → LXX 146–147 are splits.

  Hence `psalms_bijective_count`: exactly 144 of 150 psalms align. Psalm 23 is LXX 22 (`psalm23_is_lxx22`).
- **Malachi.** English 4:1–6 = Hebrew 3:19–24 (`elijah_verse`: English 4:5 ↦ Hebrew 3:23).
- **Joel.** English 2:28–32 = Hebrew 3:1–5, and English 3 = Hebrew 4 (`spirit_poured`).

A reusable tactic, `alignment_tac`, discharges the inverse obligations. It splits every branch of the range conditions and closes the arithmetic with `omega`.

## Hebrew morphology

Open Scriptures Hebrew Bible tags such as `HVqp3ms` (Hebrew, verb, qal, perfect, third person, masculine, singular) or `HR/Ncfsa` (a preposition prefix, then a feminine singular absolute common noun) get a typed abstract syntax, a printer and a parser [@oshb]. The main theorem is the round trip:

$$\forall m,\ \mathtt{parse}(\mathtt{print}(m)) = \mathtt{some}\ m \qquad (\texttt{parse\_print}),$$

and hence `print_injective`: distinct analyses never share a code. The proof is compositional. Each one-character field code has a proven inverse, each segment parses from the front of the stream (`parseSeg_toChars`), and a fuel argument handles `/`-separated sequences. Coverage includes the seven major stems, all eleven verb-form letters, nouns, adjectives, pronouns, particles and suffixes. Rarer stems are *rejected* rather than mis-tagged (`parse "HVop3ms" = none`). The Genesis 1:1 tags are kernel-checked regression examples.

## Pāṇinian vowel sandhi

Five sūtras of *Aṣṭādhyāyī* 6.1 are applied with Pāṇini's exception-first (*apavāda*) priority:

1. 6.1.101 *akaḥ savarṇe dīrghaḥ* (homorganic vowels merge into the long vowel);
2. 6.1.88 *vṛddhir eci* (vṛddhi before *e/ai/o/au*);
3. 6.1.87 *ād guṇaḥ* (guṇa after *a/ā*);
4. 6.1.77 *iko yaṇ aci* (*i/u/ṛ* become semivowels before a vowel);
5. 6.1.78 *eco 'yavāyāvaḥ* (*e/ai/o/au* become *ay/āy/av/āv* before a vowel).

The rewrite system is **total** on vowel junctions (`rewrite_total`) and **terminating**. Termination uses a phonological weight: 2 for a simple vowel, 3 for a diphthong. A kernel-checked table of all 144 vowel junctions shows that every sūtra strictly lowers the weight (`step_decreases`). The termination argument itself is therefore a finite, auditable computation. Every derivation ends in a hiatus-free normal form (`derive_normal`). The following derivations are checked by `decide`:

- *deva + indra → devendra*;
- *mahā + ṛṣi → maharṣi*;
- *iti + api → ityapi*;
- *su + āgatam → svāgatam*;
- *vidyā + ālaya → vidyālaya*;
- *kavi + indra → kavīndra*;
- *deva + aiśvarya → devaiśvarya*;
- *ne + anam → nayanam*;
- *po + anam → pavanam*.

Rule priority is observable: for *i + i*, 6.1.101 pre-empts 6.1.77, and for *a + e*, 6.1.88 pre-empts 6.1.87. This is a fragment. Porting the roughly 4,000 sūtras [@kiparsky2009architecture] is future work, and this module is its template.

## Tajwīd: *nūn sākinah* and *tanwīn*

The four treatments of an unvowelled *nūn* are decidable predicates over Arabic code points:

- *iẓhār* before the six throat letters;
- *idghām* before *yarmalūn*: with *ghunnah* before *yāʾ*, *nūn*, *mīm*, *wāw*, without it before *lām* and *rāʾ*;
- *iqlāb* before *bāʾ*;
- *ikhfāʾ* before the other fifteen letters.

The kernel proves that the classes have sizes 6 + 6 + 1 + 15 (`class_sizes`), are pairwise disjoint, and together are a permutation of the 28 consonants (`partition_exact`). A stream scanner classifies junctions in vocalized text, as in *min rabbihim*, *min baʿdi* and *anʿamta*.

## Combinatorial corpora: Yijing and Ifá

A hexagram is an element of ℤ₂⁶. If the bottom line is taken as the most significant bit, Shao Yong's *Xiantian* order is binary counting, the correspondence Leibniz recognized. The Fu Xi trigram order is binary 7 to 0 (`fuxi_order_binary`). The following are checked over all 64 hexagrams:

- complement and reversal are commuting involutions;
- exactly 8 hexagrams are reversal-symmetric (`reversal_symmetric_count`);
- the nuclear-hexagram map sends every hexagram into {Qian, Kun, Jiji, Weiji} within two steps. Qian and Kun are fixed, and Jiji ↔ Weiji form a 2-cycle (`nuclear_two_steps`).

Ifá's 256 *odù* are ℤ₂⁸. Exactly 16 are principal (*méjì*) and 240 are combinations, and the indexing is a bijection onto `Fin 256`. We deliberately fix no lineage-specific seniority order.
