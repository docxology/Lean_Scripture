# Corpora and grammars (Layers 0–1) {#sec:corpus}

## Loci indexed by canon, with no privileged Bible

Every address is a `Locus T` indexed by a `Tradition` value. The index fixes both the canon and its unit system:

- `biblical .protestant66` and `biblical .tanakh` are different indices;
- `talmudic .bavli` addresses `[tractate, daf, amud]`;
- `vedic .rig` addresses `[maṇḍala, sūkta, ṛc]`.
- `mesopotamian .hammurabi` addresses `[section]` with the printed number preserved.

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
3. **Lean-side SHA-256.** The library contains a dependency-free FIPS 180-4 SHA-256 (`Scripture.Core.Corpus.SHA256`). Build-time `#guard_msgs` tests check it against the FIPS vectors. The executable `scripture-lookup verify` re-hashes every payload in Lean and compares the result with the index. Two independent implementations (Python's `hashlib` and Lean) therefore agree on all 23 sample units. The sample spans Hebrew, Arabic, IAST Sanskrit, Pāli, classical Chinese and English.
4. **Determinism.** CI regenerates the blob, manifest and stub and requires byte equality with the committed files (Gate 1).

The committed sample is deliberately small and in the public domain. It holds Genesis, John, Psalms and Malachi in the KJV, the consonantal Leningrad text of Genesis 1:1, a Mishnah incipit, unvocalized Qurʾān 1:1 and al-Bukhārī 1, Ṛgveda 1.1.1, Dhammapada 1, Tattvārthasūtra 1.1, and passages from the Daodejing, Mozi 45 and Yijing hexagram 1. Full corpora go through the same pipeline under their own licenses and are not committed.

## Pinned upstream shards, rebuilt byte for byte

Twenty-six larger corpora are fetched at pinned commits (or, for object storage, pinned by the SHA-256 of every file in `data/upstream/sources.lock.json`) and packed by `scripts/corpora.py` into one `SCRB` shard each. Each shard comes with a manifest and a locus table that maps every source reference to its content address.

| Shard | Upstream | Tradition | Source units | Content addresses |
|---|---|---|---:|---:|
| `oshb` | Westminster Leningrad Codex with OSHB morphology | `biblical/tanakh` | 23,213 | 22,932 |
| `sblgnt` | SBL Greek New Testament (text and apparatus) | `biblical/protestant66` | 7,939 | 7,925 |
| `dhp` | Dhammapada (Mahasangiti root text) | `buddhist/paliTipitaka` | 423 | 423 |
| `nidana` | Nidānasaṃyutta selection (SN 12.1, 2, 15, 20, 23 and 67, Mahāsaṅgīti root) | `buddhist/paliTipitaka` | 44 | 44 |
| `mishnah_berakhot` | Mishnah Berakhot (Torat Emet 357, via Sefaria export) | `talmudic/mishnah` | 57 | 57 |
| `quran` | The Qur'an, Tanzil simple text (Hafs), verbatim | `quranic/hafs` | 6,236 | 6,057 |
| `rigveda` | Rgveda-Samhita (ed. Aufrecht; data entry van Nooten & Holland; GRETIL TEI) | `vedic/rig` | 10,552 | 10,439 |
| `mishnah_kiddushin` | Mishnah Kiddushin (Torat Emet 357, via Sefaria export) | `talmudic/mishnah` | 47 | 47 |
| `lunyu` | Lunyu (Analects), chinese-poetry edition | `chinese/lunyu` | 512 | 512 |
| `mengzi` | Mengzi (Mencius), chinese-poetry edition | `chinese/mengzi` | 690 | 686 |
| `daxue` | Daxue (Great Learning), chinese-poetry edition | `chinese/daxue` | 16 | 16 |
| `zhongyong` | Zhongyong (Doctrine of the Mean), chinese-poetry edition | `chinese/zhongyong` | 39 | 39 |
| `shijing` | Shijing (Classic of Poetry), chinese-poetry edition | `chinese/shijing` | 1,319 | 1,316 |
| `udana` | Udana (Mahasangiti root text) | `buddhist/paliTipitaka` | 667 | 562 |
| `itivuttaka` | Itivuttaka (Mahasangiti root text) | `buddhist/paliTipitaka` | 711 | 493 |
| `suttanipata` | Sutta Nipata (Mahasangiti root text) | `buddhist/paliTipitaka` | 1,294 | 1,285 |
| `mishnah_avot` | Pirkei Avot (Torat Emet 357, via Sefaria export) | `talmudic/mishnah` | 108 | 108 |
| `mishnah_sanhedrin` | Mishnah Sanhedrin (Torat Emet 357, via Sefaria export) | `talmudic/mishnah` | 71 | 71 |
| `mmk` | Nagarjuna, Mulamadhyamakakarika (GRETIL TEI) | `buddhist/sanskrit` | 448 | 448 |
| `yogasutra` | Patanjali, Yogasutra (GRETIL TEI) | `darsana/yoga` | 195 | 195 |
| `katha_upanishad` | Katha Upanisad (GRETIL TEI) | `vedic/upanisad` | 119 | 119 |
| `book_of_mormon` | The Book of Mormon (bcbooks, bom-4) | `restoration/bookOfMormon` | 6,604 | 6,598 |
| `japji` | Japji Sahib (Guru Granth Sahib, angs 1-8; Shabad OS database) | `sikh/guruGranthSahib` | 385 | 366 |
| `vulgate_clementine` | Clementine Vulgate (Scrollmapper) | `biblical/catholic73` | 35,809 | 35,573 |
| `hammurabi` | Laws of Hammurabi, numbered sections in C. H. W. Johns (1903) | `mesopotamian/hammurabi` | 248 | 248 |
| `elements` | Euclid, Elements I (Heiberg 1883), definitions, postulates and common notions | `greek/elements` | 37 | 37 |
| **Sum of shards** | | | **97,783** | **96,596** |

: The pinned-upstream shards, generated from `data/corpus/shards/index.json` and `data/upstream/sources.yaml`. The Hebrew Bible is the Westminster Leningrad Codex with the OSHB morphology [@oshb].

The 97,783 source loci occupy 96,596 stored rows across the shards. The union contains 96,593 distinct addresses. The difference of 3 comes from rows shared between the Itivuttaka and Suttanipāta. The inventory counts a shared address once per shard. Repeated texts within a shard retain every source reference in its locus table. Paths are local to the named shard. Normalization is a recorded decision, not a silent one. NFC changes the byte sequence of 23,011 of the 23,213 Hebrew verses (combining marks are reordered, the text is canonically equivalent), and that normalization is applied. The Tanzil license forbids changing the text, so the Qurʾān shard is verbatim, and the build records that NFC would have altered 5,657 of its verses.

The edition names in the table identify witnesses. For instance, the Sefaria export records the Hebrew version in its metadata [@toratemet357]. The Euclid selection follows the order of the Greek edition [@heiberg1883].

The Laws of Hammurabi add 248 numbered sections from Johns’s English edition [@johns1903]. The ingester joins wrapped lines within a section, retains the gap announced by the editor and preserves the fragmentary opening after it. An absent number receives no text and no address. Resolving by position in the file would silently shift every citation after the gap. In the parallel Sikh example the identifiers give the page, line and segment in the Shabad OS export [@shabadosjapji]. Its editorial pauses are retained.

The shards are too large to elaborate, so their invariants are discharged by a checker whose soundness is a kernel theorem.

::: {.theorem #thm:verify-sound title="Checker soundness"}
For every byte array $b$, if `Blob.verify` accepts $b$ then the index uids of $b$ are pairwise distinct and every payload re-hashes to its own uid (`Blob.verify_sound`):

\begin{equation}
\label{eq:verify-sound}
\mathtt{verify}\ b = \mathtt{true} \implies \mathrm{Nodup}(\mathrm{uid}_1,\dots,\mathrm{uid}_n) \wedge \forall i \le n,\ \mathrm{uid64}(\mathrm{text}_i) = \mathrm{uid}_i .
\end{equation}
:::

CI fetches the pinned upstreams, rebuilds every shard byte for byte and runs the compiled checker of [@thm:verify-sound] over all of them. Each shard keeps its upstream license, recorded in a notice next to the blobs. The Ṛgveda is CC BY-NC-SA, so that shard is non-commercial; its accent marks are dropped, as in GRETIL's own plain text. GRETIL and CText themselves are unreachable from the build environment, so the Ṛgveda comes from a GitHub mirror of GRETIL's TEI files. The Kanseki Repository's classical Chinese texts were not sharded, because none of their repositories states a license; the Lunyu stands in for CText.

`Blob.lookup` shows the `@[implemented_by]` pattern. The kernel sees a linear-scan specification, while compiled code runs a binary search. Because `implemented_by` is a trusted compiler pragma, we do not claim it is verified. The `verify` executable re-checks the sample instead.

## Versification alignments as certified partial bijections

A `PartialIso α β` is a pair of partial maps with proofs that each inverts the other wherever it is defined. Partial isomorphisms compose (`PartialIso.trans`) and reverse (`symm`).

::: {.proposition #prop:psalms title="Psalm numbering"}
The certified Masoretic → Septuagint psalm map is a partial bijection defined on exactly 144 of the 150 Masoretic psalms; it refuses the two merges (MT 9–10, 114–115) and the two splits (MT 116, 147) (`psalms_bijective_count`).
:::

Three classical versification divergences are certified:

- **Psalms, MT ↔ LXX/Vulgate.** The certified map covers exactly the one-to-one ranges and refuses merges and splits:
  - MT 9–10 → LXX 9 and MT 114–115 → LXX 113 are merges;
  - MT 116 → LXX 114–115 and MT 147 → LXX 146–147 are splits.

  Hence `psalms_bijective_count`: exactly 144 of 150 psalms align. Psalm 23 is LXX 22 (`psalm23_is_lxx22`).
- **Malachi.** English 4:1–6 = Hebrew 3:19–24 (`elijah_verse`: English 4:5 ↦ Hebrew 3:23).
- **Joel.** English 2:28–32 = Hebrew 3:1–5, and English 3 = Hebrew 4 (`spirit_poured`).

A reusable tactic, `alignment_tac`, discharges the inverse obligations. It splits every branch of the range conditions and closes the arithmetic with `omega`.

## Three calendars on one day axis

Liturgical time is a corpus coordinate too. `Scripture.Core.Calendar.JDN` puts every calendar on the integer Julian Day Number, with weekdays numbered from Sunday, and proves the Gregorian and Julian conversions additive in the day field (`gregorian_add_day`, `julian_add_day`); the Gregorian reform is the step from Julian 4 October 1582 to Gregorian 15 October 1582, a Thursday to a Friday (`reform_1582`).

::: {.theorem #thm:easter title="Easter is a Sunday between 22 March and 25 April"}
For every year, the anonymous Gregorian algorithm (Meeus–Jones–Butcher), stated exactly as printed, returns a date between 22 March and 25 April (`gregorianEaster_range`) that is a Sunday by the independent Julian-Day weekday (`gregorianEaster_sunday`); the same holds for Meeus's Julian algorithm in Julian reckoning (`julianEaster_range`, `julianEaster_sunday`).
:::

The heart of the proof is a modular identity: the algorithm's Sunday letter cancels its epact against the weekday of 22 March, for every century and every year within it (`sunday_core`). It is proved for all years, not enumerated. Gauss's formulation, with its two exceptional rules, agrees with the anonymous one for every year from 1583 to 4099, checked by the kernel (`gauss_agrees`). The module reproduces the extremes, 22 March in 1818 and 2285 and 25 April in 2038, and Orthodox Easter 2024, 22 April Julian, that is 5 May Gregorian (`gregorian_examples`, `julian_examples`).

`Scripture.Judaic.Calendar` encodes Hillel II's fixed calendar: the *molad* counted in *ḥalakim* (1080 to the hour), the 19-year cycle with leap years 3, 6, 8, 11, 14, 17 and 19, and the four postponements (*deḥiyyot*).

::: {.theorem #thm:hillel title="Lo ADU rosh and the fourteen keviyot"}
For every year: Rosh Hashanah never falls on Sunday, Wednesday or Friday (`lo_adu_rosh`); a common year has 353, 354 or 355 days and a leap year 383, 384 or 385, and the pair (weekday of the new year, year length) is always one of the 14 *keviyot* (`yearLength_mem`); and no two consecutive years are leap years (`no_consecutive_leaps`).
:::

The postponements GaTaRaD and BeTUTaKPaT exist precisely to exclude 356 and 382 days. The proof reduces every year to the weekday of its *molad* and its parts within the day, with the carry into the next year's *molad* made explicit, so that each case is a small linear problem. Each of the 14 *keviyot* occurs between AM 5701 and 5736 (`keviyot_attained`), and the kernel reproduces Rosh Hashanah 5785, Thursday 3 October 2024, and 5786, 23 September 2025 (`anchors`).

`Scripture.Islamic.Hijri` formalizes the tabular Hijri calendar, with the common 30-year scheme of eleven leap years (2, 5, 7, 10, 13, 16, 18, 21, 24, 26, 29) and the civil epoch, Friday 16 July 622 Julian, JDN 1948440 (`epoch_julian`).

::: {.theorem #thm:hijri title="The tabular Hijri calendar is a certified bijection"}
The closed-form conversions between Hijri dates and day counts are mutually inverse for every valid date and every day count (`fromDays_toDays`, `toDays_fromDays`); a year has 355 days exactly when it is a leap year and 354 otherwise (`yearLength`); and every 30 years add 10,631 days (`cycle`).
:::

The tabular arithmetic generalizes to a parameterised `Scheme` (leap-pattern offset and epoch): the cycle and leap-periodicity theorems hold for every offset, and the Thursday-epoch variant is certified by computation alongside the base scheme, whose closed-form inverse the offset-14 schemes inherit.

The three calendars share one time axis: each maps its dates to Julian Day Numbers through `Scripture.Core.Calendar.JDN`, so cross-calendar statements become equations between integers rather than separate conversion chains. The weekday function `(j + 1) % 7` and its periodicity lemma apply uniformly across all three systems.

The exported tables, plotted below, run the verified functions themselves. Over the 2,517 Gregorian years 1583–4099, Easter falls on thirty-five distinct dates, every day from 22 March to 25 April; the most frequent, 10 April, occurs in 102 years. Over the 1,000 Hebrew years AM 5001–6000, the new year falls on exactly four weekdays, Monday, Tuesday, Thursday and Saturday; 368 years are leap years, and all fourteen *keviyot* occur, from Thursday, 354 days (182 years) down to Thursday, 355 days (33 years).

![Easter dates (Gregorian and Julian, each in its own calendar) and Hebrew year types, computed by the verified calendar modules.](../../../output/figures/calendars.png){#fig:calendars width=100%}

![Month patterns and scheme variants of the fixed calendars: the six Hebrew month-length patterns, the three tabular Hijri variants' leap-year patterns, and the structural divergence band.](../../../output/figures/calendar_patterns.png){#fig:calendar-patterns width=100%}

The month structure inside the year is now mechanized too: `Scripture.Core.Calendar.HebrewMonths` proves that the *keviah* fixes the whole month pattern — ḥaser years close both Ḥeshvan and Kislev at 29, kesidrah years keep Ḥeshvan at 29 and Kislev at 30, shalem years open both at 30, and leap years carry Adar I (30) and Adar II (29) — so the month lengths sum to the year length for every year type, and every month is 29 or 30 days. The exported patterns in the top band of the figure are the Lean function's own outputs.

`Scripture.Islamic.HijriSchemes` adds tabular schemes beyond the common one: variants that move one or two leap years inside the 30-year cycle keep eleven leap years in every window (`movedOne_leap_in_window`, `movedTwo_leap_in_window`) yet are provably outside the stride-11 family (`movedOne_not_stride11`), each with the same certified epoch, 1 Muḥarram 1 AH = Julian 16 July 622. The middle band shows the three leap patterns side by side. For observed calendars the module takes the structural route: whatever decides visibility, an observed month start lies within a fixed band around the tabular start (`divergence_le`), tight at both ends (`observedStart_first`, `observedStart_last`) — the bottom band shows the k = 2 instance — rather than a physical moon-visibility model, which would need data no pin certifies.

The mean-conjunction arithmetic of the fixed table is proved — consecutive conjunctions are always a month apart (`conj_gap_identity`, `conjunction_gaps_month_sized`). The month-by-month indexing of the liturgical year is mechanized: the civil month lengths rotate to begin at Nisan as a certified permutation (`liturgicalLengths_sum`), Nisan is 30 days in every one of the six year types (`nisan_always_full`), a leap year shifts Nisan's civil position from seventh to eighth (`nisan_leap_shift`), and the running first-of-month counts fill the year exactly (`monthStarts_last`). What remains open is a physically calibrated visibility model for the observed calendar, which would need observational data no pin certifies.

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

Coverage is measured, not asserted, and [@thm:parse-print] is what makes the measurement meaningful. `Reports/Export.lean` runs the verified parser over every distinct morphology code in the committed `oshb` shard. All 3,464 codes (2,946 Hebrew, 518 Aramaic), covering all 306,774 tagged words of the codex, parse, print back to the identical string, and pass the well-formedness check. The same run counts 74,101 verbal forms in 42 attested stems, of which the qal accounts for 50,430 (see *Statistics and visualizations*).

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

`Scripture.Vedic.Tripadi` continues into the last three quarters of book 8, where rules apply strictly in sūtra order. It models nine sūtras over a phoneme stream with pada and compound boundaries:

- 8.3.34 *visarjanīyasya saḥ* (visarga to *s* before a voiceless consonant);
- 8.4.1–2 *raṣābhyāṃ no ṇaḥ samānapade* and *aṭkupvāṅnumvyavāye 'pi* (retroflexion of *n* after *r*, *ṛ* or *ṣ* in the same pada, across vowels, *h y v r*, velars, labials, *ā* and *num*), with 8.4.37 *padāntasya* (never at pada end);
- 8.4.40 *stoḥ ścunā ścuḥ* and 8.4.41 *ṣṭunā ṣṭuḥ* (palatal and retroflex contact assimilation), with 8.4.44 *śāt* (no palatalization after *ś*);
- 6.1.158 *anudāttaṃ padam ekavarjam* and 8.4.66 *udāttād anudāttasya svaritaḥ* (one udātta per pada; svarita after it).

Every derivation returns the trace of sūtras that fired. *rāmaḥ ca* passes through 8.3.34 and then 8.4.40 to *rāmaś ca* (`ramas_ca`). Feeding the vowel-sandhi output *rāma + ina* into the tripādī yields *rāmeṇa*, so 6.1.87 feeds ṇatva (`ramena`). Blocking is checked as well: *arcanā*, *darśana* and *rathena* keep their dental *n*, and *praśna* keeps its *n* only because of 8.4.44 (`prasna_without_8_4_44` shows the form the pass would produce without it). Four results hold for every input, not just the examples.

::: {.theorem #thm:natva title="Invariants of ṇatva and accent"}
For every phoneme stream: (i) ṇatva changes nothing but *n* to *ṇ* (`natva_neutral`); (ii) without an *r*, *ṛ* or *ṣ* trigger it is the identity (`natva_untriggered`); (iii) it never rewrites the final phoneme, which is 8.4.37 (`natva_padanta`); and (iv) a pada accented by 6.1.158 and 8.4.66 keeps exactly one udātta (`accent_one_udatta`), as in Ṛgveda 1.1.1 *agním īḷe* (`agnim_ile`).
:::

In this module the name *rāmāyaṇa* is given as one unit; pracaya and the lexical placement of the accent, which is input, are not modeled. The rules it leaves out are added next. `Scripture.Vedic.Tripadi2` extends the fragment to 22 sūtras without changing the base pipeline, whose traces the theorems above fix:

- word-final sandhi: 8.2.30 *coḥ kuḥ*, 8.2.39 *jhalāṃ jaśo 'nte*, 8.3.23 *mo 'nusvāraḥ*, 8.4.55 *khari ca*;
- the visarga before sibilants, velars and labials (8.3.35–37);
- ṇatva across the members of a name (8.4.3), blocked by a *g* in the prior member, as in *ṛgayana* (`rgayana`);
- the blockers 8.4.42–43 (`madhulit_tarati`);
- the optional 8.4.45, 8.4.56 and 8.4.63.

Optional rules return *sets* of forms: *tat śivaḥ* yields both *tac śivaḥ* and *tac chivaḥ* (`tac_chivah`).

::: {.theorem #thm:optional title="Optional rules extend, never replace, the obligatory derivation"}
For every rule list and every input: not applying an optional rule is always one of its outcomes (`mem_optScan_self`), and the form produced by the obligatory rules alone is always among the derived forms (`obligatory_mem_derive`). Outside names, the 8.4.3-aware ṇatva coincides with that of 8.4.1–2 (`natvaC_nonsamjna`).
:::

The vārttika that makes 8.4.45 obligatory before nasal suffixes (*ṣaṇṇām*) is not modeled. All three modules are fragments. Porting the roughly 4,000 sūtras [@kiparsky2009architecture] is future work, and they are its template.

## Piṅgala's prosody: binary counting, the meru and Fibonacci

`Scripture.Vedic.Pingala` formalizes the combinatorics of Piṅgala's *Chandaḥśāstra*. The *prastāra* enumerates the metres of $n$ heavy (*guru*) and light (*laghu*) syllables; *naṣṭa* recovers a pattern from its row and *uddiṣṭa* a row from its pattern.

::: {.theorem #thm:prastara title="The prastāra is binary counting"}
For every $n$, *naṣṭa* and *uddiṣṭa* are mutually inverse between rows $0,\dots,2^n-1$ and $n$-syllable patterns (`uddista_nasta`, `nasta_uddista`), so the *prastāra* lists each of the $2^n$ patterns exactly once (`mem_prastara`, `prastara_nodup`, `prastara_length`).
:::

::: {.theorem #thm:meru title="The meru and Hemacandra's count"}
The number of $n$-syllable patterns with $k$ heavy syllables is the $k$-th entry of the $n$-th row of the *meru-prastāra*, which follows Pascal's recurrence (`meru_count`), and each row sums to $2^n$ (`meru_row_sum`). Hemacandra's enumeration of the metres of $m$ morae is sound and complete for every $m$, and their number is the Fibonacci number $F_{m+1}$ (`matra_sound`, `matra_complete`, `matra_count`).
:::

The kernel lists the three-syllable *prastāra*, the fifth row of the *meru* (1, 5, 10, 10, 5, 1) and the first counts of metres by morae (1, 2, 3, 5, 8, 13, 21, 34) (`prastara_three`, `meru_five`, `matra_counts`). The base cases are also verified by computation: the zero-metre list is exactly `[[]]`, the one-metre list is exactly `[[laghu]]`, and Hemacandra's count at small arguments gives 1, 1, 2, 3, 5 metres for 0–4 morae (`matraWords_zero`, `matraWords_one`, `fib_small`, `matra_count_small`). Rows can also be numbered as in the text: `rowNo_nasta` and `rowNo_uddista` make the 1-based numbering mutually inverse with *naṣṭa*. The *gaṇa* names and the procedures *saṅkhyā* and *adhvan* remain unmodeled pending a critical edition of the relevant *Chandaḥśāstra* passages.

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

## Letter-numerals: gematria, abjad and isopsephy share one law

Three alphabetic numeral systems, the Hebrew (`Scripture.Judaic.Gematria`), the Arabic *abjad* (`Scripture.Islamic.Abjad`) and the Greek (`Scripture.Christian.Isopsephy`), are one construction.

::: {.definition #def:place-value title="Units, tens and hundreds"}
The letter at place $i$ (counting from 0) has value $v(i) = 10^{\lfloor i/9 \rfloor}\,(i \bmod 9 + 1)$, so the first nine letters are units, the next nine tens and the next nine hundreds (`placeValue`).
:::

::: {.theorem #thm:letter-numerals title="One law for three alphabets"}
All 22 Hebrew values follow $v$ (`value_place`); the 27 Greek numeral letters, with the archaic stigma (6), koppa (90) and sampi (900), follow $v$ (`greek_place`); the first 27 of the 28 *abjad* letters follow $v$ and the last is 1000 (`abjad_place`, `abjad_thousand`). The first 22 *abjad* values and the first 22 Greek values are exactly the Hebrew values (`abjad_hebrew`, `hebrew_prefix`), and each system is additive over concatenation (`hechrachi_append` and its counterparts).
:::

::: {.proposition #prop:atbash title="Atbash is an involution"}
Atbash, which exchanges the $i$-th and the $(21-i)$-th letters, is an involution on every character up to final forms, hence on every word (`atbash_atbash`, `atbash_atbash_word`); it maps Jeremiah's *ššk* to *bbl* (Jer 25:26, 51:41) and *lb qmy* to *kśdym* (Jer 51:1) (`jeremiah_atbash`).
:::

In consonantal transliteration the examples give *ʾḥd* = *ʾhbh* = 13, *yhwh* = 26 and *ʾlyʿzr* = 318 (Gen 14:14, as Nedarim 32a reads it) (`gematria_examples`), the *basmala* (*bsm allh alrḥmn alrḥym*) = 786 (`basmala`), and *iēsous* = 888 (`iesous`). Vowel points and cantillation count zero.

## Sefer Yetzirah: the alphabet's classes and its 231 gates

`Scripture.Judaic.SeferYetzirah` checks the combinatorics of *Sefer Yetzirah*, not its cosmology.

::: {.proposition #prop:yetzirah-classes title="Mothers, doubles and simples"}
The 22 letters split into 3 mothers (*ʾ m š*), 7 doubles (*b g d k p r t*) and 12 simples, and each letter lies in exactly one class (`partition_counts`, `class_unique`).
:::

The "231 gates" are the unordered pairs of letters, and their count is an instance of a general theorem.

::: {.theorem #thm:gates title="The gates"}
For every list of $n$ elements, twice the number of its unordered pairs is $n(n-1)$ (`pairs_length_mul`), and for a list without repeats every pair joins two distinct elements (`pairs_distinct`). Hence the alphabet has 231 gates, each joining two distinct letters (`gates_231`, `gates_distinct`).
:::

::: {.proposition #prop:yetzirah-involutions title="Doubles, contraries and mothers"}
Switching a double between its hard and soft articulation is an involution without fixed points, giving 14 articulations (`toggle_involutive`, `articulations_14`); the book's seven contrary pairs, from wisdom and folly to grace and ugliness, form the same structure on 14 qualities (`contrary_involutive`, `contrary_ne`); and the three mothers correspond one-to-one to air, water and fire (`mother_element_bijective`).
:::

Which double carries which contrary pair differs between recensions and is not modeled.

