# Formalization map

Specification claims → Lean declarations, with `file:line` anchors recomputed from
source by `scripts/formalization_map.py`. Do not edit by hand. CI regenerates this file
and fails on any difference.

| Layer | Tradition | Claim | Declaration | Anchor |
|---|---|---|---|---|
| L0 | All | Content uids are strictly ordered, hence collision-free | `uids_nodup` | [`lean/Scripture/Core/Corpus/Generated/Sample.lean:50`](../lean/Scripture/Core/Corpus/Generated/Sample.lean#L50) |
| L0 | All | Every generated row is a well-formed locus of its tradition | `all_wellFormed` | [`lean/Scripture/Core/Corpus/Generated/Sample.lean:54`](../lean/Scripture/Core/Corpus/Generated/Sample.lean#L54) |
| L0 | All | An accepted shard is collision-free and every payload re-hashes to its uid | `verify_sound` | [`lean/Scripture/Core/Corpus/Blob.lean:165`](../lean/Scripture/Core/Corpus/Blob.lean#L165) |
| L0 | All | Partial isomorphisms compose | `trans` | [`lean/Scripture/Core/Corpus/PartialIso.lean:41`](../lean/Scripture/Core/Corpus/PartialIso.lean#L41) |
| L0 | Biblical | MT↔LXX psalm numbering is a certified partial bijection (144 of 150 psalms align one-to-one) | `psalms_bijective_count` | [`lean/Scripture/Biblical/Versification.lean:77`](../lean/Scripture/Biblical/Versification.lean#L77) |
| L0 | Biblical | English Malachi 4:5 = Hebrew Malachi 3:23 | `elijah_verse` | [`lean/Scripture/Biblical/Versification.lean:119`](../lean/Scripture/Biblical/Versification.lean#L119) |
| L0 | All | JDN day arithmetic: adding n days adds n; March 32 is 1 April | `gregorian_overflow` | [`lean/Scripture/Core/Calendar/JDN.lean:75`](../lean/Scripture/Core/Calendar/JDN.lean#L75) |
| L0 | All | The 1582 reform: Julian 4 October + 1 = Gregorian 15 October | `reform_1582` | [`lean/Scripture/Core/Calendar/JDN.lean:86`](../lean/Scripture/Core/Calendar/JDN.lean#L86) |
| L1 | Biblical | OSHB morphology codes round-trip (parse ∘ print = some) | `parse_print` | [`lean/Scripture/Biblical/Morphology.lean:454`](../lean/Scripture/Biblical/Morphology.lean#L454) |
| L1 | Biblical | Distinct morphological analyses never share a code | `print_injective` | [`lean/Scripture/Biblical/Morphology.lean:459`](../lean/Scripture/Biblical/Morphology.lean#L459) |
| L1 | Biblical | Every Hebrew and Aramaic stem letter decodes back to its stem | `ofCode_code` | [`lean/Scripture/Biblical/Morphology.lean:119`](../lean/Scripture/Biblical/Morphology.lean#L119) |
| L1 | Vedic | Pāṇinian vowel sandhi covers every vowel junction | `rewrite_total` | [`lean/Scripture/Vedic/Panini.lean:127`](../lean/Scripture/Vedic/Panini.lean#L127) |
| L1 | Vedic | Every sandhi step strictly decreases a well-founded measure | `step_decreases` | [`lean/Scripture/Vedic/Panini.lean:172`](../lean/Scripture/Vedic/Panini.lean#L172) |
| L1 | Vedic | Every derivation ends in a hiatus-free normal form | `derive_normal` | [`lean/Scripture/Vedic/Panini.lean:217`](../lean/Scripture/Vedic/Panini.lean#L217) |
| L1 | Vedic | Tripādī ṇatva rewrites nothing but n ↦ ṇ | `natva_neutral` | [`lean/Scripture/Vedic/Tripadi.lean:262`](../lean/Scripture/Vedic/Tripadi.lean#L262) |
| L1 | Vedic | 8.4.37 padāntasya: the final phoneme is never retroflexed | `natva_padanta` | [`lean/Scripture/Vedic/Tripadi.lean:287`](../lean/Scripture/Vedic/Tripadi.lean#L287) |
| L1 | Vedic | 8.4.44 śāt blocks palatalization in praśna | `prasna_without_8_4_44` | [`lean/Scripture/Vedic/Tripadi.lean:409`](../lean/Scripture/Vedic/Tripadi.lean#L409) |
| L1 | Vedic | 8.3.34 feeds 8.4.40: rāmaḥ ca → rāmaś ca | `ramas_ca` | [`lean/Scripture/Vedic/Tripadi.lean:399`](../lean/Scripture/Vedic/Tripadi.lean#L399) |
| L1 | Vedic | 6.1.158 + 8.4.66 leave exactly one udātta per pada | `accent_one_udatta` | [`lean/Scripture/Vedic/Tripadi.lean:362`](../lean/Scripture/Vedic/Tripadi.lean#L362) |
| L1 | Christian | Gregorian Easter always falls between 22 March and 25 April | `gregorianEaster_range` | [`lean/Scripture/Christian/Computus.lean:136`](../lean/Scripture/Christian/Computus.lean#L136) |
| L1 | Christian | Gregorian Easter is always a Sunday (independent JDN weekday) | `gregorianEaster_sunday` | [`lean/Scripture/Christian/Computus.lean:173`](../lean/Scripture/Christian/Computus.lean#L173) |
| L1 | Christian | Julian (Orthodox) Easter is always a Sunday | `julianEaster_sunday` | [`lean/Scripture/Christian/Computus.lean:206`](../lean/Scripture/Christian/Computus.lean#L206) |
| L1 | Christian | Gauss's algorithm agrees with the anonymous algorithm, 1583–4099 | `gauss_agrees` | [`lean/Scripture/Christian/Computus.lean:245`](../lean/Scripture/Christian/Computus.lean#L245) |
| L1 | Judaic | Lo ADU rosh: Rosh Hashanah never falls on Sunday, Wednesday or Friday | `lo_adu_rosh` | [`lean/Scripture/Judaic/Calendar.lean:241`](../lean/Scripture/Judaic/Calendar.lean#L241) |
| L1 | Judaic | Every Hebrew year has 353–355 or 383–385 days and is one of 14 keviyot | `yearLength_mem` | [`lean/Scripture/Judaic/Calendar.lean:246`](../lean/Scripture/Judaic/Calendar.lean#L246) |
| L1 | Judaic | All 14 keviyot are attained | `keviyot_attained` | [`lean/Scripture/Judaic/Calendar.lean:266`](../lean/Scripture/Judaic/Calendar.lean#L266) |
| L1 | Judaic | The mean lunation is 29 whole days plus 13753 parts | `lunation_parts` | [`lean/Scripture/Judaic/Calendar.lean:286`](../lean/Scripture/Judaic/Calendar.lean#L286) |
| L1 | Judaic | A lunation's remainder crosses into a 30-day month exactly past 25920 − 13753 parts | `lunation_carry` | [`lean/Scripture/Judaic/Calendar.lean:291`](../lean/Scripture/Judaic/Calendar.lean#L291) |
| L1 | Judaic | Day gaps between consecutive conjunctions decompose as 29 plus the crossing indicator | `conj_gap_identity` | [`lean/Scripture/Judaic/Calendar.lean:299`](../lean/Scripture/Judaic/Calendar.lean#L299) |
| L1 | Judaic | Every conjunction gap is a month: 29 or 30 days | `conjunction_gaps_month_sized` | [`lean/Scripture/Judaic/Calendar.lean:314`](../lean/Scripture/Judaic/Calendar.lean#L314) |
| L1 | Judaic | The leap-year rule is 19-periodic: LeapJ (j + 19) = LeapJ j | `leap_period` | [`lean/Scripture/Judaic/Cycle.lean:46`](../lean/Scripture/Judaic/Cycle.lean#L46) |
| L1 | Judaic | Every window of 19 consecutive years contains exactly 7 leap years | `leap_count_cycle` | [`lean/Scripture/Judaic/Cycle.lean:75`](../lean/Scripture/Judaic/Cycle.lean#L75) |
| L1 | Judaic | The leap years of the first cycle are AM years 3, 6, 8, 11, 14, 17, 19 | `leap_years_cycle` | [`lean/Scripture/Judaic/Cycle.lean:85`](../lean/Scripture/Judaic/Cycle.lean#L85) |
| L1 | Judaic | Nineteen years contain exactly 235 months (12 × 19 + 7): the Metonic count | `months_cycle` | [`lean/Scripture/Judaic/Cycle.lean:93`](../lean/Scripture/Judaic/Cycle.lean#L93) |
| L1 | Judaic | Per 19-year cycle the molad advances by 765433 × 235 parts = 6939 days 17875 parts | `molad_cycle` | [`lean/Scripture/Judaic/Cycle.lean:100`](../lean/Scripture/Judaic/Cycle.lean#L100) |
| L1 | Judaic | 235 mean lunations fall 1565 parts short of 19 mean Julian years (6939 days 18 hours) | `metonic_drift` | [`lean/Scripture/Judaic/Cycle.lean:131`](../lean/Scripture/Judaic/Cycle.lean#L131) |
| L1 | Islamic | Tabular Hijri conversion is a bijection (round trip 1) | `fromDays_toDays` | [`lean/Scripture/Islamic/Hijri.lean:157`](../lean/Scripture/Islamic/Hijri.lean#L157) |
| L1 | Islamic | Tabular Hijri conversion is a bijection (round trip 2) | `toDays_fromDays` | [`lean/Scripture/Islamic/Hijri.lean:180`](../lean/Scripture/Islamic/Hijri.lean#L180) |
| L1 | Islamic | Hijri leap status repeats every 30 years: IsLeap (y + 30) ↔ IsLeap y | `isLeap_periodic` | [`lean/Scripture/Islamic/Hijri.lean:220`](../lean/Scripture/Islamic/Hijri.lean#L220) |
| L1 | Islamic | Every Hijri month is 30 or 29 days; a valid day index stays below 30 | `monthLen_range` | [`lean/Scripture/Islamic/Hijri.lean:227`](../lean/Scripture/Islamic/Hijri.lean#L227) |
| L1 | Islamic | The Thursday-epoch tabular variant: 1 Muḥarram 1 AH = Thursday 15 July 622 (Julian), JDN 1948439 | `thursday_epoch_julian` | [`lean/Scripture/Islamic/Hijri.lean:376`](../lean/Scripture/Islamic/Hijri.lean#L376) |
| L1 | Islamic | Rotating the leap-pattern offset keeps eleven leap years per 30-year cycle | `rotated_leap_count` | [`lean/Scripture/Islamic/Hijri.lean:387`](../lean/Scripture/Islamic/Hijri.lean#L387) |
| L1 | Vedic | Piṅgala's naṣṭa and uddiṣṭa are inverse: the prastāra is binary counting | `uddista_nasta` | [`lean/Scripture/Vedic/Pingala.lean:64`](../lean/Scripture/Vedic/Pingala.lean#L64) |
| L1 | Vedic | Each row of the meru-prastāra sums to 2^n | `meru_row_sum` | [`lean/Scripture/Vedic/Pingala.lean:203`](../lean/Scripture/Vedic/Pingala.lean#L203) |
| L1 | Vedic | The meru entry just beyond the diagonal is zero | `meru_beyond_diagonal` | [`lean/Scripture/Vedic/Pingala.lean:199`](../lean/Scripture/Vedic/Pingala.lean#L199) |
| L1 | Vedic | Hemacandra: metres of m morae number fib (m + 1) | `matra_count` | [`lean/Scripture/Vedic/Pingala.lean:292`](../lean/Scripture/Vedic/Pingala.lean#L292) |
| L1 | Vedic | Hemacandra's count at small arguments: 1, 1, 2, 3, 5 metres for 0–4 morae | `matra_count_small` | [`lean/Scripture/Vedic/Pingala.lean:252`](../lean/Scripture/Vedic/Pingala.lean#L252) |
| L1 | Vedic | The traditional 1-based row numbering round-trips through naṣṭa | `rowNo_nasta` | [`lean/Scripture/Vedic/Pingala.lean:312`](../lean/Scripture/Vedic/Pingala.lean#L312) |
| L1 | Vedic | Reading a pattern's row number back through naṣṭa returns the pattern | `rowNo_uddista` | [`lean/Scripture/Vedic/Pingala.lean:319`](../lean/Scripture/Vedic/Pingala.lean#L319) |
| L1 | Judaic | Atbash is an involution (up to final forms) | `atbash_atbash` | [`lean/Scripture/Judaic/Gematria.lean:110`](../lean/Scripture/Judaic/Gematria.lean#L110) |
| L1 | Islamic | The first 22 abjad values are the 22 Hebrew values | `abjad_hebrew` | [`lean/Scripture/Islamic/Abjad.lean:57`](../lean/Scripture/Islamic/Abjad.lean#L57) |
| L1 | Christian | Greek isopsephy follows the units–tens–hundreds law (27 letters) | `greek_place` | [`lean/Scripture/Christian/Isopsephy.lean:45`](../lean/Scripture/Christian/Isopsephy.lean#L45) |
| L1 | Judaic | Sefer Yetzirah: 3 mothers, 7 doubles, 12 simples partition the 22 letters | `partition_counts` | [`lean/Scripture/Judaic/SeferYetzirah.lean:66`](../lean/Scripture/Judaic/SeferYetzirah.lean#L66) |
| L1 | Judaic | Unordered pairs of any list number n(n−1)/2 | `pairs_length_mul` | [`lean/Scripture/Judaic/SeferYetzirah.lean:99`](../lean/Scripture/Judaic/SeferYetzirah.lean#L99) |
| L1 | Judaic | The 231 gates, each joining two distinct letters | `gates_231` | [`lean/Scripture/Judaic/SeferYetzirah.lean:120`](../lean/Scripture/Judaic/SeferYetzirah.lean#L120) |
| L1 | Judaic | The seven contraries form a fixed-point-free involution | `contrary_ne` | [`lean/Scripture/Judaic/SeferYetzirah.lean:168`](../lean/Scripture/Judaic/SeferYetzirah.lean#L168) |
| L1 | Judaic | The three mothers correspond one-to-one to air, water and fire | `mother_element_bijective` | [`lean/Scripture/Judaic/SeferYetzirah.lean:198`](../lean/Scripture/Judaic/SeferYetzirah.lean#L198) |
| L1 | Vedic | The obligatory form is always among the derived forms (any rule list) | `obligatory_mem_derive` | [`lean/Scripture/Vedic/Tripadi2.lean:297`](../lean/Scripture/Vedic/Tripadi2.lean#L297) |
| L1 | Vedic | Outside names, 8.4.3-aware ṇatva coincides with 8.4.1–2 | `natvaC_nonsamjna` | [`lean/Scripture/Vedic/Tripadi2.lean:308`](../lean/Scripture/Vedic/Tripadi2.lean#L308) |
| L1 | Vedic | 8.4.3 agaḥ: ṛc-ayana → ṛgayana, the g blocks ṇatva | `rgayana` | [`lean/Scripture/Vedic/Tripadi2.lean:388`](../lean/Scripture/Vedic/Tripadi2.lean#L388) |
| L1 | Vedic | 8.4.63 is optional: tat śivaḥ → tac śivaḥ / tac chivaḥ | `tac_chivah` | [`lean/Scripture/Vedic/Tripadi2.lean:419`](../lean/Scripture/Vedic/Tripadi2.lean#L419) |
| L1 | Vedic | 8.4.42 na padāntāṭ ṭor anām: madhuliṭ tarati | `madhulit_tarati` | [`lean/Scripture/Vedic/Tripadi2.lean:396`](../lean/Scripture/Vedic/Tripadi2.lean#L396) |
| L1 | Vedic | The vārttika makes 8.4.45 obligatory before nasal suffixes: etat murāriḥ → etan murāriḥ | `varttika_makes_8445_obligatory` | [`lean/Scripture/Vedic/Tripadi3.lean:350`](../lean/Scripture/Vedic/Tripadi3.lean#L350) |
| L1 | Vedic | Promoting 8.4.45 changes modality, not position: it stays ahead of 8.4.55–8.4.63 | `order_8445_slot` | [`lean/Scripture/Vedic/Tripadi3.lean:331`](../lean/Scripture/Vedic/Tripadi3.lean#L331) |
| L1 | Vedic | 8.4.59 homorganic nasal after 8.3.23: rāmam tanūte → rāman tanūte | `anusvara823_feeds_8459` | [`lean/Scripture/Vedic/Tripadi3.lean:376`](../lean/Scripture/Vedic/Tripadi3.lean#L376) |
| L1 | Vedic | With flags off, Tripadi3 reproduces Tripadi2's outputs and traces on all 31 regression strings | `agrees_with_tripadi2` | [`lean/Scripture/Vedic/Tripadi3.lean:381`](../lean/Scripture/Vedic/Tripadi3.lean#L381) |
| L1 | Vedic | Word-internal ṣatva after i/ṣ: agni-su → agniṣu, vāk-su → vākṣu (8.3.57–59) | `satva_agnisu` | [`lean/Scripture/Vedic/SandhiInternal.lean:154`](../lean/Scripture/Vedic/SandhiInternal.lean#L154) |
| L1 | Vedic | Word-internal ṇatva: pūrna → pūrṇa (8.4.1 with the vārttika) | `natva_purna` | [`lean/Scripture/Vedic/SandhiInternal.lean:166`](../lean/Scripture/Vedic/SandhiInternal.lean#L166) |
| L1 | Vedic | Dvandva-internal coalescence: rāja-indra → rājendra, prati-eka → pratyeka | `guna_rajendra` | [`lean/Scripture/Vedic/SandhiInternal.lean:173`](../lean/Scripture/Vedic/SandhiInternal.lean#L173) |
| L1 | Islamic | Every scheme of the stride-11 tabular-Hijri family has exactly eleven leap years in any thirty | `leap_in_window` | [`lean/Scripture/Generated/Gate4Iter1.lean:64`](../lean/Scripture/Generated/Gate4Iter1.lean#L64) |
| L1 | Islamic | Tabular variants with a moved leap year keep eleven leap years in every thirty | `movedOne_leap_in_window` | [`lean/Scripture/Islamic/HijriSchemes.lean:162`](../lean/Scripture/Islamic/HijriSchemes.lean#L162) |
| L1 | Islamic | The leap-moved variants are genuinely outside the stride-11 family | `movedOne_not_stride11` | [`lean/Scripture/Islamic/HijriSchemes.lean:196`](../lean/Scripture/Islamic/HijriSchemes.lean#L196) |
| L1 | Islamic | Observed month starts diverge from the tabular start by a bounded structural band | `divergence_le` | [`lean/Scripture/Islamic/HijriSchemes.lean:266`](../lean/Scripture/Islamic/HijriSchemes.lean#L266) |
| L1 | Judaic | The Semitic root ḥ-d d has value 13 in both scripts: אחד = أحد | `ehad_thirteen` | [`lean/Scripture/Generated/Gate4Iter1.lean:87`](../lean/Scripture/Generated/Gate4Iter1.lean#L87) |
| L1 | Islamic | Nūn-sākinah rules partition the 28 consonants (6+6+1+15) | `partition_exact` | [`lean/Scripture/Islamic/Tajwid.lean:67`](../lean/Scripture/Islamic/Tajwid.lean#L67) |
| L1 | Chinese | Nuclear-hexagram map reaches {Qian, Kun, Jiji, Weiji} in two steps | `nuclear_two_steps` | [`lean/Scripture/Chinese/Yijing.lean:101`](../lean/Scripture/Chinese/Yijing.lean#L101) |
| L1 | Chinese | Exactly 8 hexagrams are reversal-symmetric | `reversal_symmetric_count` | [`lean/Scripture/Chinese/Yijing.lean:94`](../lean/Scripture/Chinese/Yijing.lean#L94) |
| L1 | Oral (Ifá) | 256 odù, 16 principal | `meji_count` | [`lean/Scripture/Oral/Ifa.lean:36`](../lean/Scripture/Oral/Ifa.lean#L36) |
| L2 | All | Rank-certified transmission graphs are acyclic | `no_cycle` | [`lean/Scripture/Core/Provenance/Graph.lean:89`](../lean/Scripture/Core/Provenance/Graph.lean#L89) |
| L2 | All | Weak Menger duality: disjoint chains ≤ any hitting set | `disjoint_le_cut` | [`lean/Scripture/Core/Provenance/Corroboration.lean:48`](../lean/Scripture/Core/Provenance/Corroboration.lean#L48) |
| L2 | Islamic | A shared bottleneck narrator caps corroboration at 1 | `bottleneck` | [`lean/Scripture/Core/Provenance/Corroboration.lean:71`](../lean/Scripture/Core/Provenance/Corroboration.lean#L71) |
| L2 | All | The reachability cut checker is sound | `cut_sound` | [`lean/Scripture/Core/Provenance/Menger.lean:200`](../lean/Scripture/Core/Provenance/Menger.lean#L200) |
| L2 | All | An exact Menger certificate bounds every disjoint chain family | `maximal` | [`lean/Scripture/Core/Provenance/Menger.lean:305`](../lean/Scripture/Core/Provenance/Menger.lean#L305) |
| L2 | Islamic | 33 exact corroboration certificates on a real isnād dataset, checked by the kernel | `corroboration_numbers` | [`lean/Scripture/Islamic/Generated/IsnadCerts.lean:592`](../lean/Scripture/Islamic/Generated/IsnadCerts.lean#L592) |
| L2 | Islamic | The largest certified bundle (11 chains) has exactly 6 independent routes | `narrator_20001_exact` | [`lean/Scripture/Islamic/Generated/IsnadCerts.lean:596`](../lean/Scripture/Islamic/Generated/IsnadCerts.lean#L596) |
| L2 | Islamic | Two chains of bukhari:427 meet at one companion: corroboration exactly 1 | `hadith_bukhari_427` | [`lean/Scripture/Islamic/Generated/IsnadCerts.lean:53`](../lean/Scripture/Islamic/Generated/IsnadCerts.lean#L53) |
| L2 | Islamic | The ḥadīth of intentions is gharīb at its narrowest point | `intentions_corroboration_le_one` | [`lean/Scripture/Islamic/Isnad.lean:142`](../lean/Scripture/Islamic/Isnad.lean#L142) |
| L2 | Islamic | A temporally impossible link refutes the chain (inqiṭāʿ) | `forged_link_refuted` | [`lean/Scripture/Islamic/Isnad.lean:85`](../lean/Scripture/Islamic/Isnad.lean#L85) |
| L2 | Islamic | 400 exact corroboration certificates on Sahih Muslim hadith bundles, checked by the kernel | `corroboration_numbers` | [`lean/Scripture/Islamic/Generated/IsnadMIS.lean:6841`](../lean/Scripture/Islamic/Generated/IsnadMIS.lean#L6841) |
| L2 | Islamic | The bundle muslim:2:1108 admits no two interior-disjoint valid chains (corroboration at most 1) | `hadith_muslim_2_1108_exact` | [`lean/Scripture/Islamic/Generated/IsnadMIS.lean:6845`](../lean/Scripture/Islamic/Generated/IsnadMIS.lean#L6845) |
| L2 | Islamic | The whole-corpus corroboration of the Muhaddithat graph is exactly 13 (kernel-checked flow decomposition) | `corroboration` | [`lean/Scripture/Islamic/Generated/CorpusFlow.lean:190`](../lean/Scripture/Islamic/Generated/CorpusFlow.lean#L190) |
| L2 | Islamic | No internally-disjoint family of Prophet→collector chains exceeds 13 (exactness) | `corpus_exact` | [`lean/Scripture/Islamic/Generated/CorpusFlow.lean:195`](../lean/Scripture/Islamic/Generated/CorpusFlow.lean#L195) |
| L2 | Biblical | Earliest Greek witness lacking the Pericope Adulterae (c. 200) | `pa_earliest_lacking` | [`lean/Scripture/Biblical/Apparatus.lean:104`](../lean/Scripture/Biblical/Apparatus.lean#L104) |
| L2 | Biblical | No pre-1300 Greek manuscript carries the Comma Johanneum in its text | `comma_absent_from_early_greek` | [`lean/Scripture/Biblical/Apparatus.lean:128`](../lean/Scripture/Biblical/Apparatus.lean#L128) |
| L3 | All | Horn closure reaches a fixpoint within n rounds | `close_closed` | [`lean/Scripture/Core/Logic/Horn.lean:148`](../lean/Scripture/Core/Logic/Horn.lean#L148) |
| L3 | All | Closed-chapter verdicts are order-independent | `close_add_comm` | [`lean/Scripture/Core/Logic/Horn.lean:181`](../lean/Scripture/Core/Logic/Horn.lean#L181) |
| L3 | Islamic | Wuḍūʾ alone never lifts janāba | `wudu_never_lifts_janaba` | [`lean/Scripture/Islamic/Fiqh.lean:101`](../lean/Scripture/Islamic/Fiqh.lean#L101) |
| L3 | Islamic | Farāʾiḍ: the estate is distributed exactly in every configuration (ʿawl, radd, residue) | `sum_eq_den` | [`lean/Scripture/Islamic/Faraid.lean:190`](../lean/Scripture/Islamic/Faraid.lean#L190) |
| L3 | Islamic | ʿAwl never increases a Qurʾānic share | `awl_never_increases` | [`lean/Scripture/Islamic/Faraid.lean:230`](../lean/Scripture/Islamic/Faraid.lean#L230) |
| L3 | Islamic | Q 4:11: a son receives exactly twice a daughter | `son_double_daughter` | [`lean/Scripture/Islamic/Faraid.lean:302`](../lean/Scripture/Islamic/Faraid.lean#L302) |
| L3 | Islamic | Al-minbariyya: ʿawl from 24 to 27, the wife's eighth becomes a ninth | `minbariyya_awl` | [`lean/Scripture/Islamic/Faraid.lean:349`](../lean/Scripture/Islamic/Faraid.lean#L349) |
| L3 | Islamic | Majority radd raises eligible heirs proportionally and leaves the spouse unchanged | `radd_never_decreases` | [`lean/Scripture/Islamic/Faraid.lean:255`](../lean/Scripture/Islamic/Faraid.lean#L255) |
| L3 | Islamic | Al-sabr wa al-taqsīm isolates intoxication as the ʿilla | `illa_is_intoxication` | [`lean/Scripture/Islamic/Fiqh.lean:148`](../lean/Scripture/Islamic/Fiqh.lean#L148) |
| L3 | Biblical | Nadab and Abihu's strange fire is unrepresentable | `strange_fire_untypable` | [`lean/Scripture/Biblical/Levitical.lean:114`](../lean/Scripture/Biblical/Levitical.lean#L114) |
| L3 | Biblical | Num 19:12 — no cleanness on day 7 without the day-3 sprinkling | `corpse_missing_third_day` | [`lean/Scripture/Biblical/Levitical.lean:143`](../lean/Scripture/Biblical/Levitical.lean#L143) |
| L3 | All | Rank-certified argumentation has exactly one stable extension | `acyclic_unique_stable` | [`lean/Scripture/Core/Logic/Argumentation.lean:169`](../lean/Scripture/Core/Logic/Argumentation.lean#L169) |
| L3 | Talmudic | Odd loops admit no stable resolution | `oddLoop_no_stable` | [`lean/Scripture/Talmudic/Sugya.lean:48`](../lean/Scripture/Talmudic/Sugya.lean#L48) |
| L3 | Talmudic | Even loops admit exactly two | `evenLoop_two_stable` | [`lean/Scripture/Talmudic/Sugya.lean:58`](../lean/Scripture/Talmudic/Sugya.lean#L58) |
| L3 | Talmudic | Temporal stamping yields a unique ruling | `stamped_unique` | [`lean/Scripture/Talmudic/Sugya.lean:90`](../lean/Scripture/Talmudic/Sugya.lean#L90) |
| L3 | Talmudic | Torah-level doubt is resolved conservatively | `deoraita_conservative` | [`lean/Scripture/Talmudic/Sugya.lean:129`](../lean/Scripture/Talmudic/Sugya.lean#L129) |
| L3 | Talmudic | CF2 resolves the odd loop three ways where stable semantics has none | `oddLoop_cf2` | [`lean/Scripture/Core/Logic/CF2.lean:99`](../lean/Scripture/Core/Logic/CF2.lean#L99) |
| L3 | All | Over all 512 three-argument frameworks CF2 is non-empty and contains every stable extension | `census_three` | [`lean/Scripture/Core/Logic/CF2.lean:113`](../lean/Scripture/Core/Logic/CF2.lean#L113) |
| L3 | Talmudic | Kiddushin 1:4: R. Meir and the Sages differ exactly on a small animal by pulling or lifting | `dispute_literal` | [`lean/Scripture/Talmudic/Kinyan.lean:145`](../lean/Scripture/Talmudic/Kinyan.lean#L145) |
| L3 | Talmudic | Kiddushin 1:4–5: the animal rules defeat the general movables rule (non-monotonic) | `specificity_defeats_general` | [`lean/Scripture/Talmudic/Kinyan.lean:168`](../lean/Scripture/Talmudic/Kinyan.lean#L168) |
| L3 | Talmudic | Agav: movables pass by money, deed or possession only with land acquired by the same act | `agav_requires_land` | [`lean/Scripture/Talmudic/Kinyan.lean:191`](../lean/Scripture/Talmudic/Kinyan.lean#L191) |
| L3 | Talmudic | Agav is monotone: adding items never undoes an acquisition | `acquiredIn_mono` | [`lean/Scripture/Talmudic/Kinyan.lean:201`](../lean/Scripture/Talmudic/Kinyan.lean#L201) |
| L3 | Talmudic | Dayyo is exact: a capped kal va-ḥomer returns precisely the source's penalty | `dayyo_exact` | [`lean/Scripture/Talmudic/Middot.lean:75`](../lean/Scripture/Talmudic/Middot.lean#L75) |
| L3 | Talmudic | Num 12:14: seven days with dayyo, fourteen without | `miriam_dayyo` | [`lean/Scripture/Talmudic/Middot.lean:88`](../lean/Scripture/Talmudic/Middot.lean#L88) |
| L3 | Talmudic | Gezerah shavah is a congruence for each shared term | `transfer_congr` | [`lean/Scripture/Talmudic/Middot.lean:116`](../lean/Scripture/Talmudic/Middot.lean#L116) |
| L3 | Talmudic | Links through different terms do not compose | `sharesSome_not_transitive` | [`lean/Scripture/Talmudic/Middot.lean:151`](../lean/Scripture/Talmudic/Middot.lean#L151) |
| L3 | Talmudic | Kelal u-ferat and perat u-khelal coincide iff the particular exhausts the general | `orders_coincide_iff` | [`lean/Scripture/Talmudic/Middot.lean:217`](../lean/Scripture/Talmudic/Middot.lean#L217) |
| L3 | Vedic | SDL with detachment makes the śyena commands inconsistent | `sdl_syena_collapse` | [`lean/Scripture/Vedic/Mimamsa.lean:38`](../lean/Scripture/Vedic/Mimamsa.lean#L38) |
| L3 | Vedic | Dyadic preference semantics keeps them consistent | `syena_consistent` | [`lean/Scripture/Vedic/Mimamsa.lean:62`](../lean/Scripture/Vedic/Mimamsa.lean#L62) |
| L3 | Vedic | Specific duties restrict prohibitions; optional rites do not | `syena_violation` | [`lean/Scripture/Vedic/Mimamsa.lean:115`](../lean/Scripture/Vedic/Mimamsa.lean#L115) |
| L3 | Vedic | bMDL (S4 + axioms 1–3) is sound for finite m-models | `soundness` | [`lean/Scripture/Vedic/BMDL.lean:331`](../lean/Scripture/Vedic/BMDL.lean#L331) |
| L3 | Vedic | bMDL derives the D-form ¬O(⊥/θ) from the half-hen axiom | `deriv_D` | [`lean/Scripture/Vedic/BMDL.lean:345`](../lean/Scripture/Vedic/BMDL.lean#L345) |
| L3 | Vedic | With □desire, bMDL refutes the śyena commands | `syena_conflict` | [`lean/Scripture/Vedic/BMDL.lean:493`](../lean/Scripture/Vedic/BMDL.lean#L493) |
| L3 | Vedic | Without □desire, bMDL does not refute them (two-world m-model) | `syena_consistent` | [`lean/Scripture/Vedic/BMDL.lean:558`](../lean/Scripture/Vedic/BMDL.lean#L558) |
| L3 | Vedic | The general prohibition does not strengthen to the desire condition | `no_strengthening` | [`lean/Scripture/Vedic/BMDL.lean:568`](../lean/Scripture/Vedic/BMDL.lean#L568) |
| L3 | Vedic | Cut-free GbMDL is sound and complete for finite m-models | `gderiv_iff_svalid` | [`lean/Scripture/Vedic/GbMDL.lean:1272`](../lean/Scripture/Vedic/GbMDL.lean#L1272) |
| L3 | Vedic | Cut is admissible in GbMDL | `cut_admissible` | [`lean/Scripture/Vedic/GbMDL.lean:1276`](../lean/Scripture/Vedic/GbMDL.lean#L1276) |
| L3 | Vedic | Cut-free GbMDL derivability is decided by a verified saturation procedure | `dec_iff` | [`lean/Scripture/Vedic/GbMDL.lean:855`](../lean/Scripture/Vedic/GbMDL.lean#L855) |
| L3 | Vedic | Every bMDL theorem has a cut-free sequent derivation | `hilbert_embedding` | [`lean/Scripture/Vedic/GbMDL.lean:1280`](../lean/Scripture/Vedic/GbMDL.lean#L1280) |
| L3 | Vedic | bMDL has the finite model property with a 4^n bound | `fmp` | [`lean/Scripture/Vedic/GbMDL.lean:1291`](../lean/Scripture/Vedic/GbMDL.lean#L1291) |
| L3 | Vedic | LPr⁺ is sound: every theorem is valid in every LPr⁺-model | `soundness` | [`lean/Scripture/Vedic/LPr.lean:396`](../lean/Scripture/Vedic/LPr.lean#L396) |
| L3 | Vedic | Lemma 1(1): U(φ→¬ψ) refutes the conjunction O(φ/θ) ∧ O(ψ/θ) | `lemma1_1` | [`lean/Scripture/Vedic/LPr.lean:445`](../lean/Scripture/Vedic/LPr.lean#L445) |
| L3 | Vedic | Lemma 1(3): U(φ→ψ) refutes O(φ/θ) ∧ F(ψ/θ) | `lemma1_3` | [`lean/Scripture/Vedic/LPr.lean:467`](../lean/Scripture/Vedic/LPr.lean#L467) |
| L3 | Vedic | LKu⁺ is sound: every theorem is valid in every LKu⁺-model | `soundness` | [`lean/Scripture/Vedic/LKu.lean:403`](../lean/Scripture/Vedic/LKu.lean#L403) |
| L3 | Vedic | AK8: an enjoined elective content is possible (E(φ/ψ) → ◇φ) | `ak8_valid` | [`lean/Scripture/Vedic/LKu.lean:394`](../lean/Scripture/Vedic/LKu.lean#L394) |
| L3 | Vedic | bMDL is consistent: ⊥ is not a theorem (syntactic inner consistency) | `not_deriv_bot` | [`lean/Scripture/Vedic/GbMDLCut.lean:111`](../lean/Scripture/Vedic/GbMDLCut.lean#L111) |
| L3 | Vedic | Every cut-free derivable sequent has a cut-free derivation of depth ≤ 4^|univ|+1 (EXPTIME bound) | `exptime_bound` | [`lean/Scripture/Vedic/GbMDLCut.lean:246`](../lean/Scripture/Vedic/GbMDLCut.lean#L246) |
| L3 | Vedic | A non-valid formula fails in an m-model with ≤ 4^|sub φ| worlds (explicit FMP) | `fmp_bounded` | [`lean/Scripture/Vedic/GbMDLCut.lean:267`](../lean/Scripture/Vedic/GbMDLCut.lean#L267) |
| L3 | Vedic | The GbMDL rule 4 is not invertible (blocks the naive syntactic cut-elimination route) | `four_not_invertible` | [`lean/Scripture/Vedic/GbMDLCut.lean:307`](../lean/Scripture/Vedic/GbMDLCut.lean#L307) |
| L3 | Vedic | Lindenbaum's lemma: every consistent set of formulas extends to a consistent, complete set | `lindenbaum` | [`lean/Scripture/Vedic/Lindenbaum.lean:535`](../lean/Scripture/Vedic/Lindenbaum.lean#L535) |
| L3 | Vedic | The Lindenbaum extension decides every formula: φ or ¬φ lies in it | `lindUnion_complete` | [`lean/Scripture/Vedic/Lindenbaum.lean:519`](../lean/Scripture/Vedic/Lindenbaum.lean#L519) |
| L3 | Vedic | Every Lindenbaum step preserves consistency of the hypothesis set | `lindSeq_consistent` | [`lean/Scripture/Vedic/Lindenbaum.lean:472`](../lean/Scripture/Vedic/Lindenbaum.lean#L472) |
| L3 | Vedic | The deduction theorem holds for hypotheses-derivability: Γ,φ ⊢ ψ implies Γ ⊢ φ→ψ | `deduction` | [`lean/Scripture/Vedic/Lindenbaum.lean:370`](../lean/Scripture/Vedic/Lindenbaum.lean#L370) |
| L3 | Vedic | The formula language is enumerated surjectively by an explicit pairing on Nat | `enumF_surj` | [`lean/Scripture/Vedic/Lindenbaum.lean:310`](../lean/Scripture/Vedic/Lindenbaum.lean#L310) |
| L3 | Vedic | Canonical-frame foundations for LKu⁺: worlds are maximal consistent sets closed under derivability | `closed` | [`lean/Scripture/Vedic/LKuCanonical.lean:128`](../lean/Scripture/Vedic/LKuCanonical.lean#L128) |
| L3 | Vedic | Every theorem is a member of every world | `mem_thm` | [`lean/Scripture/Vedic/LKuCanonical.lean:137`](../lean/Scripture/Vedic/LKuCanonical.lean#L137) |
| L3 | Vedic | Disjoint theory extensions yield φ → ¬φ' as a theorem | `imp_neg_of_disjoint` | [`lean/Scripture/Vedic/LKuCanonical.lean:223`](../lean/Scripture/Vedic/LKuCanonical.lean#L223) |
| L3 | Vedic | Conversely, theorems preserve disjointness of theory extensions | `disjoint_of_imp_neg` | [`lean/Scripture/Vedic/LKuCanonical.lean:233`](../lean/Scripture/Vedic/LKuCanonical.lean#L233) |
| L3 | Vedic | Inclusion of theory extensions reflects into theorems | `imp_of_ext_sub` | [`lean/Scripture/Vedic/LKuCanonical.lean:240`](../lean/Scripture/Vedic/LKuCanonical.lean#L240) |
| L3 | Vedic | Equal theory extensions yield the biconditional as a pair of theorems | `imp_pair_of_ext_eq` | [`lean/Scripture/Vedic/LKuCanonical.lean:252`](../lean/Scripture/Vedic/LKuCanonical.lean#L252) |
| L3 | Vedic | A formula true at every world is a theorem | `deriv_of_universal` | [`lean/Scripture/Vedic/LKuCanonical.lean:259`](../lean/Scripture/Vedic/LKuCanonical.lean#L259) |
| L3 | Vedic | Consistency of {¬φ} is equivalent to φ not being a theorem | `consistent_neg_iff` | [`lean/Scripture/Vedic/LKuCanonical.lean:192`](../lean/Scripture/Vedic/LKuCanonical.lean#L192) |
| L3 | Vedic | The canonical N_O is upward closed in its first argument (AP1) | `canonNo_up` | [`lean/Scripture/Vedic/LKuCanonical.lean:283`](../lean/Scripture/Vedic/LKuCanonical.lean#L283) |
| L3 | Vedic | The canonical N_F is downward closed in its first argument (AP2) | `canonNf_down` | [`lean/Scripture/Vedic/LKuCanonical.lean:289`](../lean/Scripture/Vedic/LKuCanonical.lean#L289) |
| L3 | Vedic | The canonical N_O is complete: X and its complement never share a second argument (AP3O) | `canonNo_compl` | [`lean/Scripture/Vedic/LKuCanonical.lean:296`](../lean/Scripture/Vedic/LKuCanonical.lean#L296) |
| L3 | Vedic | The canonical N_O and N_F are disjoint (AP4) | `canon_disj` | [`lean/Scripture/Vedic/LKuCanonical.lean:326`](../lean/Scripture/Vedic/LKuCanonical.lean#L326) |
| L3 | Vedic | The canonical N_E is upward closed in its first argument (AK7) | `canonNe_up` | [`lean/Scripture/Vedic/LKuCanonical.lean:353`](../lean/Scripture/Vedic/LKuCanonical.lean#L353) |
| L3 | Vedic | The first argument of a canonical N_E neighbourhood is nonempty (AK8) | `canonNe_nonempty` | [`lean/Scripture/Vedic/LKuCanonical.lean:360`](../lean/Scripture/Vedic/LKuCanonical.lean#L360) |
| L3 | Vedic | AP6 kernel: obligations of φ∧ψ follow from obligations of φ and ψ plus the dia-witness | `ap6_step` | [`lean/Scripture/Vedic/LKuCanonical.lean:378`](../lean/Scripture/Vedic/LKuCanonical.lean#L378) |
| L3 | Vedic | The canonical univ-relation is reflexive (T) and transitive (4) | `URel_refl` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:228`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L228) |
| L3 | Vedic | The canonical univ-relation is symmetric (5) | `URel_symm` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:231`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L231) |
| L3 | Vedic | The univ-relation is universal on the generated class (axiom 5) | `URel_class_universal` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:256`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L256) |
| L3 | Vedic | Class-universal membership of χ reflects into univ χ at every class member | `class_reflects` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:285`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L285) |
| L3 | Vedic | Pointwise implication of theory extensions becomes membership of the implication | `class_imp_mem` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:269`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L269) |
| L3 | Vedic | Derivations use finitely many hypotheses | `proves_finite` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:126`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L126) |
| L3 | Vedic | Finite hypothesis lists peel by the deduction theorem | `deduction_ante` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:159`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L159) |
| L3 | Vedic | K-distribution walks through iterated-implication contexts | `univ_ante_mem` | [`lean/Scripture/Vedic/LKuCanonicalModel.lean:108`](../lean/Scripture/Vedic/LKuCanonicalModel.lean#L108) |
| L4 | Biblical | Scott: necessary existence in KB | `scott_T3` | [`lean/Scripture/Core/Logic/Modal.lean:109`](../lean/Scripture/Core/Logic/Modal.lean#L109) |
| L4 | Biblical | Scott: modal collapse in KB | `scott_modal_collapse` | [`lean/Scripture/Core/Logic/Modal.lean:114`](../lean/Scripture/Core/Logic/Modal.lean#L114) |
| L4 | Biblical | Scott's axioms are satisfiable | `scott_consistent` | [`lean/Scripture/Core/Logic/Modal.lean:123`](../lean/Scripture/Core/Logic/Modal.lean#L123) |
| L4 | Biblical | Anderson: necessary existence in KTB | `anderson_T3` | [`lean/Scripture/Core/Logic/Modal.lean:187`](../lean/Scripture/Core/Logic/Modal.lean#L187) |
| L4 | Biblical | Anderson avoids modal collapse | `anderson_avoids_collapse` | [`lean/Scripture/Core/Logic/Modal.lean:196`](../lean/Scripture/Core/Logic/Modal.lean#L196) |
| L4 | Biblical | Gödel's original axioms are inconsistent on every frame (K), with no axioms used | `godel_original_inconsistent` | [`lean/Scripture/Biblical/Theology/GodelOriginal.lean:88`](../lean/Scripture/Biblical/Theology/GodelOriginal.lean#L88) |
| L4 | Biblical | The empty property is an original essence of everything, never a Scott essence | `empty_not_scott_essence` | [`lean/Scripture/Biblical/Theology/GodelOriginal.lean:64`](../lean/Scripture/Biblical/Theology/GodelOriginal.lean#L64) |
| L4 | Biblical | Proslogion II: the 'greater would be conceivable' premise alone yields existence (Oppenheimer–Zalta) | `exists_from_P2_alone` | [`lean/Scripture/Biblical/Theology/Anselm.lean:89`](../lean/Scripture/Biblical/Theology/Anselm.lean#L89) |
| L4 | Biblical | That premise forces the description to denote | `P2_implies_denotes` | [`lean/Scripture/Biblical/Theology/Anselm.lean:75`](../lean/Scripture/Biblical/Theology/Anselm.lean#L75) |
| L4 | Biblical | Without it, the description can denote a non-existent | `P1_P3_without_P2` | [`lean/Scripture/Biblical/Theology/Anselm.lean:101`](../lean/Scripture/Biblical/Theology/Anselm.lean#L101) |
| L4 | Biblical | Read de re, the premise no longer forces denotation | `P2_de_re_insufficient` | [`lean/Scripture/Biblical/Theology/Anselm.lean:127`](../lean/Scripture/Biblical/Theology/Anselm.lean#L127) |
| L4 | Biblical | First Way: motion and a well-founded movers' relation give an unmoved mover | `first_mover` | [`lean/Scripture/Biblical/Theology/FirstWay.lean:55`](../lean/Scripture/Biblical/Theology/FirstWay.lean#L55) |
| L4 | Biblical | The no-regress premise is indispensable (ℕ with successor) | `regress_indispensable` | [`lean/Scripture/Biblical/Theology/FirstWay.lean:74`](../lean/Scripture/Biblical/Theology/FirstWay.lean#L74) |
| L4 | Biblical | The premises do not give a unique first mover | `not_unique` | [`lean/Scripture/Biblical/Theology/FirstWay.lean:104`](../lean/Scripture/Biblical/Theology/FirstWay.lean#L104) |
| L4 | Biblical | Well-foundedness already implies 'moved by another' | `regress_gives_other` | [`lean/Scripture/Biblical/Theology/FirstWay.lean:63`](../lean/Scripture/Biblical/Theology/FirstWay.lean#L63) |
| L4 | Islamic | Kalām: no infinite regress of causes gives an uncaused cause | `kalam_first_cause` | [`lean/Scripture/Biblical/Theology/FirstWay.lean:120`](../lean/Scripture/Biblical/Theology/FirstWay.lean#L120) |
| L4 | All | Syllogistic: the 8-region Venn pattern decides validity over all finite models | `validB_iff` | [`lean/Scripture/Core/Logic/Syllogistic.lean:279`](../lean/Scripture/Core/Logic/Syllogistic.lean#L279) |
| L4 | All | Of the 256 syllogistic forms exactly 24 are valid with existential import and 15 without | `census` | [`lean/Scripture/Core/Logic/Syllogistic.lean:360`](../lean/Scripture/Core/Logic/Syllogistic.lean#L360) |
| L4 | All | The 24 valid forms are exactly the named moods; nine need existential import | `named_valid` | [`lean/Scripture/Core/Logic/Syllogistic.lean:367`](../lean/Scripture/Core/Logic/Syllogistic.lean#L367) |
| L4 | All | Darapti is valid only under existential import | `darapti_needs_import` | [`lean/Scripture/Core/Logic/Syllogistic.lean:379`](../lean/Scripture/Core/Logic/Syllogistic.lean#L379) |
| L4 | Buddhist | Dignāga's wheel: 2 valid, 2 contradictory, 5 inconclusive reasons | `wheel_counts` | [`lean/Scripture/Buddhist/Hetucakra.lean:74`](../lean/Scripture/Buddhist/Hetucakra.lean#L74) |
| L4 | Buddhist | A reason is valid iff anvaya and vyatireka hold over the known loci | `valid_iff` | [`lean/Scripture/Buddhist/Hetucakra.lean:136`](../lean/Scripture/Buddhist/Hetucakra.lean#L136) |
| L4 | Buddhist | A contradictory reason is pervaded by the absence of the sādhya | `contradictory_iff` | [`lean/Scripture/Buddhist/Hetucakra.lean:161`](../lean/Scripture/Buddhist/Hetucakra.lean#L161) |
| L4 | Buddhist | The wheel agrees with Navya-Nyāya pervasion on smoke and fire | `agrees_with_vyapti` | [`lean/Scripture/Buddhist/Hetucakra.lean:239`](../lean/Scripture/Buddhist/Hetucakra.lean#L239) |
| L4 | Stoic | Chrysippus's five indemonstrables are schematically valid | `ind4` | [`lean/Scripture/Stoic/Indemonstrables.lean:96`](../lean/Scripture/Stoic/Indemonstrables.lean#L96) |
| L4 | Stoic | The fourth indemonstrable needs exclusive disjunction | `fourth_needs_exclusive` | [`lean/Scripture/Stoic/Indemonstrables.lean:115`](../lean/Scripture/Stoic/Indemonstrables.lean#L115) |
| L4 | Stoic | Chrysippus's first thema, as a general metatheorem | `first_thema` | [`lean/Scripture/Stoic/Indemonstrables.lean:124`](../lean/Scripture/Stoic/Indemonstrables.lean#L124) |
| L4 | Stoic | Affirming the consequent is invalid | `affirming_consequent_invalid` | [`lean/Scripture/Stoic/Indemonstrables.lean:109`](../lean/Scripture/Stoic/Indemonstrables.lean#L109) |
| L4 | Biblical | Benzmüller's Gödel 1970 axioms are inconsistent with no frame premise (K) | `Inconsistency` | [`lean/Scripture/Biblical/Theology/Notes/GoedelVariantHOML1.lean:98`](../lean/Scripture/Biblical/Theology/Notes/GoedelVariantHOML1.lean#L98) |
| L4 | Biblical | Scott: necessary existence needs only symmetry among frame conditions | `T3` | [`lean/Scripture/Biblical/Theology/Notes/ScottVariantHOML.lean:82`](../lean/Scripture/Biblical/Theology/Notes/ScottVariantHOML.lean#L82) |
| L4 | Biblical | Scott: modal collapse with A1–A5 and symmetry | `MC` | [`lean/Scripture/Biblical/Theology/Notes/ScottVariantHOML.lean:89`](../lean/Scripture/Biblical/Theology/Notes/ScottVariantHOML.lean#L89) |
| L4 | Biblical | S4 variant: ◇∃G → □∃G from Ax3 and reflexivity alone | `Th3` | [`lean/Scripture/Biblical/Theology/Notes/GoedelVariantHOML1inS4.lean:85`](../lean/Scripture/Biblical/Theology/Notes/GoedelVariantHOML1inS4.lean#L85) |
| L4 | Biblical | Necessarily no Evil-like being (closed with oops in the AFP source) | `NecNoEvil` | [`lean/Scripture/Biblical/Theology/Notes/ThereIsNoEvil2.lean:34`](../lean/Scripture/Biblical/Theology/Notes/ThereIsNoEvil2.lean#L34) |
| L4 | Buddhist | FDE: explosion fails | `explosion_fails` | [`lean/Scripture/Core/Logic/FDE.lean:73`](../lean/Scripture/Core/Logic/FDE.lean#L73) |
| L4 | Buddhist | K3 is the non-glut sub-matrix of FDE | `k3_submatrix` | [`lean/Scripture/Core/Logic/FDE.lean:116`](../lean/Scripture/Core/Logic/FDE.lean#L116) |
| L4 | Buddhist | The fifth value changes the consequence relation | `fifth_value_changes_logic` | [`lean/Scripture/Core/Logic/FDE.lean:170`](../lean/Scripture/Core/Logic/FDE.lean#L170) |
| L4 | Buddhist | Emptiness of emptiness T(T(p)) is satisfiable | `sunya_sunya_consistent` | [`lean/Scripture/Buddhist/Catuskoti.lean:111`](../lean/Scripture/Buddhist/Catuskoti.lean#L111) |
| L4 | Jain | Exactly seven predications, all realized | `bhanga_surjective` | [`lean/Scripture/Core/Logic/Syadvada.lean:96`](../lean/Scripture/Core/Logic/Syadvada.lean#L96) |
| L4 | Jain | Bhaṅgas are not compositional | `not_compositional` | [`lean/Scripture/Core/Logic/Syadvada.lean:110`](../lean/Scripture/Core/Logic/Syadvada.lean#L110) |
| L4 | Jain | The pot argument yields the seventh bhaṅga | `pot_all_three` | [`lean/Scripture/Jain/Saptabhangi.lean:35`](../lean/Scripture/Jain/Saptabhangi.lean#L35) |
| L4 | Jain | The bhaṅga of any compound is a function of the joint standpoint pattern | `compound_of_joint` | [`lean/Scripture/Jain/Nayavada.lean:114`](../lean/Scripture/Jain/Nayavada.lean#L114) |
| L4 | Jain | Negation is compositional on bhaṅgas (t and f swap) | `neg_compositional` | [`lean/Scripture/Jain/Nayavada.lean:135`](../lean/Scripture/Jain/Nayavada.lean#L135) |
| L4 | Jain | The conjuncts' bhaṅgas determine the conjunction exactly for 35 of 49 pairs (one single-valued conjunct, or {asti-avaktavya, nāsti-avaktavya}) | `conj_determined_iff` | [`lean/Scripture/Jain/Nayavada.lean:232`](../lean/Scripture/Jain/Nayavada.lean#L232) |
| L4 | Jain | The determination table holds for every standpoint family | `determined_sound` | [`lean/Scripture/Jain/Nayavada.lean:263`](../lean/Scripture/Jain/Nayavada.lean#L263) |
| L4 | Jain | An asti conjunct is neutral for every standpoint family | `conj_asti_left` | [`lean/Scripture/Jain/Nayavada.lean:299`](../lean/Scripture/Jain/Nayavada.lean#L299) |
| L4 | Chinese | The Daxue's regressive and progressive chains together make the eight steps equivalent | `both_equiv` | [`lean/Scripture/Chinese/Daxue.lean:82`](../lean/Scripture/Chinese/Daxue.lean#L82) |
| L4 | Chinese | Neither chain alone makes the steps equivalent (countermodel) | `regressive_alone` | [`lean/Scripture/Chinese/Daxue.lean:144`](../lean/Scripture/Chinese/Daxue.lean#L144) |
| L4 | Chinese | A root in disorder leaves no branch in order (其本亂而末治者否矣) | `root_disorder` | [`lean/Scripture/Chinese/Daxue.lean:77`](../lean/Scripture/Chinese/Daxue.lean#L77) |
| L4 | Chinese | Lunyu 13.3: the rectification sorites is valid and is the contrapositive chain | `negChain_iff` | [`lean/Scripture/Chinese/Daxue.lean:172`](../lean/Scripture/Chinese/Daxue.lean#L172) |
| L4 | Chinese | Correct names are necessary, not sufficient, for the people's ease | `rectification_not_sufficient` | [`lean/Scripture/Chinese/Daxue.lean:189`](../lean/Scripture/Chinese/Daxue.lean#L189) |
| L4 | Buddhist | The asati clause is the contrapositive of dependence (paccayā) | `asati_iff_requires` | [`lean/Scripture/Buddhist/Paticcasamuppada.lean:66`](../lean/Scripture/Buddhist/Paticcasamuppada.lean#L66) |
| L4 | Buddhist | Under dependence, the cessation of a link stops every later link | `cessation_forward` | [`lean/Scripture/Buddhist/Paticcasamuppada.lean:99`](../lean/Scripture/Buddhist/Paticcasamuppada.lean#L99) |
| L4 | Buddhist | Idappaccayatā on a linear chain = global arising + global cessation | `idappaccayata_iff` | [`lean/Scripture/Buddhist/Paticcasamuppada.lean:104`](../lean/Scripture/Buddhist/Paticcasamuppada.lean#L104) |
| L4 | Buddhist | On conjunctive conditionality graphs cessation propagates along every path | `requires_reach` | [`lean/Scripture/Buddhist/Paticcasamuppada.lean:137`](../lean/Scripture/Buddhist/Paticcasamuppada.lean#L137) |
| L4 | Buddhist | With disjunctive conditions, cessation of one condition need not stop the result | `disjunctive_branch` | [`lean/Scripture/Buddhist/Paticcasamuppada.lean:149`](../lean/Scripture/Buddhist/Paticcasamuppada.lean#L149) |
| L4 | Sikh | Ik (੧) is a substantive premise: satisfiable, and false with no creator or two | `ik_not_valid` | [`lean/Scripture/Sikh/Mulmantar.lean:95`](../lean/Scripture/Sikh/Mulmantar.lean#L95) |
| L4 | Sikh | Under Ik, an attribute of the creator holds of whatever is the creator | `ik_transfer` | [`lean/Scripture/Sikh/Mulmantar.lean:78`](../lean/Scripture/Sikh/Mulmantar.lean#L78) |
| L4 | Sikh | The opening slok: true at the four named times iff true at every time | `slok_iff_always` | [`lean/Scripture/Sikh/Mulmantar.lean:107`](../lean/Scripture/Sikh/Mulmantar.lean#L107) |
| L4 | Sikh | Akāl (time-invariance) plus truth now gives truth always | `akal_now_always` | [`lean/Scripture/Sikh/Mulmantar.lean:118`](../lean/Scripture/Sikh/Mulmantar.lean#L118) |
| L4 | Sikh | Pauṛī 1: repetition of an invariant-preserving method never reaches the goal (ਲਖ ਵਾਰ) | `lakh_var` | [`lean/Scripture/Sikh/Mulmantar.lean:146`](../lean/Scripture/Sikh/Mulmantar.lean#L146) |
| L4 | Navya-Nyāya | Prop-level witnesses collapse (UIP) | `uip` | [`lean/Scripture/Core/Logic/Intensional.lean:31`](../lean/Scripture/Core/Logic/Intensional.lean#L31) |
| L4 | Navya-Nyāya | Type-level relational routes stay distinct | `routes_distinct` | [`lean/Scripture/Core/Logic/Intensional.lean:53`](../lean/Scripture/Core/Logic/Intensional.lean#L53) |
| L4 | Navya-Nyāya | Coextension without identity | `coextension_without_identity` | [`lean/Scripture/NavyaNyaya/Padartha.lean:51`](../lean/Scripture/NavyaNyaya/Padartha.lean#L51) |
| L4 | Navya-Nyāya | The delimitor of an absence changes its truth value | `delimitor_matters` | [`lean/Scripture/NavyaNyaya/Padartha.lean:81`](../lean/Scripture/NavyaNyaya/Padartha.lean#L81) |
| L4 | Navya-Nyāya | Double absence holds exactly where its counterpositive does | `double_absence` | [`lean/Scripture/NavyaNyaya/Padartha.lean:99`](../lean/Scripture/NavyaNyaya/Padartha.lean#L99) |
| L4 | Navya-Nyāya | Pervasion is asymmetric (the red-hot iron ball) | `vyapti_asymmetric` | [`lean/Scripture/NavyaNyaya/Vyapti.lean:61`](../lean/Scripture/NavyaNyaya/Vyapti.lean#L61) |
| L4 | Navya-Nyāya | Negative concomitance is vacuous for kevalānvayī properties | `kevalanvayi_vyatireka_vacuous` | [`lean/Scripture/NavyaNyaya/Vyapti.lean:104`](../lean/Scripture/NavyaNyaya/Vyapti.lean#L104) |
| L4 | Chinese | Riding is upward monotone (shì ér rán) | `ride_monotone` | [`lean/Scripture/Chinese/Mohist.lean:68`](../lean/Scripture/Chinese/Mohist.lean#L68) |
| L4 | Chinese | Killing robbers is not killing people (shì ér bù rán) | `robber_case` | [`lean/Scripture/Chinese/Mohist.lean:88`](../lean/Scripture/Chinese/Mohist.lean#L88) |
| L4 | Chinese | Loving people is antitone (zhōu) | `love_antitone` | [`lean/Scripture/Chinese/Mohist.lean:102`](../lean/Scripture/Chinese/Mohist.lean#L102) |
| L4 | Biblical | Naive Trinitarian identity collapses | `naive_identity_collapse` | [`lean/Scripture/Biblical/Theology/Trinity.lean:36`](../lean/Scripture/Biblical/Theology/Trinity.lean#L36) |
| L4 | Biblical | One God under the quotient | `one_God` | [`lean/Scripture/Biblical/Theology/Trinity.lean:49`](../lean/Scripture/Biblical/Theology/Trinity.lean#L49) |
| L1 | Judaic | The keviah determines the whole month pattern | `monthLengths_determined` | [`lean/Scripture/Core/Calendar/HebrewMonths.lean:115`](../lean/Scripture/Core/Calendar/HebrewMonths.lean#L115) |
| L1 | Judaic | The month lengths sum to the year length for every year type | `monthLengths_sum` | [`lean/Scripture/Core/Calendar/HebrewMonths.lean:101`](../lean/Scripture/Core/Calendar/HebrewMonths.lean#L101) |
| L1 | Judaic | The liturgical reordering (the year beginning at Nisan) is a permutation of the civil months | `liturgicalLengths_sum` | [`lean/Scripture/Core/Calendar/HebrewMonths.lean:200`](../lean/Scripture/Core/Calendar/HebrewMonths.lean#L200) |
| L1 | Judaic | Nisan's length is 30 in every year type, whatever the keviah | `nisan_always_full` | [`lean/Scripture/Core/Calendar/HebrewMonths.lean:215`](../lean/Scripture/Core/Calendar/HebrewMonths.lean#L215) |
| L1 | Judaic | The running first-of-month counts fill the year exactly | `monthStarts_last` | [`lean/Scripture/Core/Calendar/HebrewMonths.lean:248`](../lean/Scripture/Core/Calendar/HebrewMonths.lean#L248) |
| L1 | Judaic | A leap year shifts Nisan's civil position from seventh to eighth | `nisan_leap_shift` | [`lean/Scripture/Core/Calendar/HebrewMonths.lean:182`](../lean/Scripture/Core/Calendar/HebrewMonths.lean#L182) |
| L1 | Judaic | Every month of every Hebrew year has 29 or 30 days | `monthLengths_sizes` | [`lean/Scripture/Core/Calendar/HebrewMonths.lean:124`](../lean/Scripture/Core/Calendar/HebrewMonths.lean#L124) |
| L1 | Vedic | Piṅgala's saṅkhyā agrees with the meru: the count of n-syllable metres with k gurus is the meru entry | `sankhya_eq_meru` | [`lean/Scripture/Vedic/PingalaSankhya.lean:46`](../lean/Scripture/Vedic/PingalaSankhya.lean#L46) |
| L1 | Vedic | The saṅkhyā rows sum to 2^n, the length of the prastāra | `sankhya_total` | [`lean/Scripture/Vedic/PingalaSankhya.lean:56`](../lean/Scripture/Vedic/PingalaSankhya.lean#L56) |
| L1 | Vedic | Recitation time is additive: every m-mora metre takes m mātrās (the adhvan) | `adhvan_mora` | [`lean/Scripture/Vedic/PingalaSankhya.lean:84`](../lean/Scripture/Vedic/PingalaSankhya.lean#L84) |
| L3 | Vedic | Rule 4 of GbMDLCut has no initial premisses and stays non-invertible even when Δ = [] | `four_not_invertible_pure` | [`lean/Scripture/Vedic/GbMDLCutSynth.lean:78`](../lean/Scripture/Vedic/GbMDLCutSynth.lean#L78) |
| L3 | Vedic | The propositional rules and T of GbMDLCut are invertible in the cut-free calculus | `impL_invertible` | [`lean/Scripture/Vedic/GbMDLCutSynth.lean:94`](../lean/Scripture/Vedic/GbMDLCutSynth.lean#L94) |
| L3 | Vedic | Rank-zero syntactic cut elimination for GbMDL: atoms and bottom cut without semantic detours or rule-4 invertibility | `gderiv_rank_zero_cut` | [`lean/Scripture/Vedic/GbMDLMulticut.lean:892`](../lean/Scripture/Vedic/GbMDLMulticut.lean#L892) |
| L3 | Vedic | An atomic cut is eliminated syntactically; the permutation cases re-point rule 4 to the cut's right context | `gderiv_atom_cut` | [`lean/Scripture/Vedic/GbMDLMulticut.lean:701`](../lean/Scripture/Vedic/GbMDLMulticut.lean#L701) |
| L3 | Vedic | A bottom cut is eliminated syntactically in GbMDL | `gderiv_bot_cut` | [`lean/Scripture/Vedic/GbMDLMulticut.lean:883`](../lean/Scripture/Vedic/GbMDLMulticut.lean#L883) |
| L3 | Vedic | Rule 4 is not invertible even in its contextual form; the permutation case this blocks is precisely recorded | `four_context_not_invertible` | [`lean/Scripture/Vedic/GbMDLMulticut.lean:775`](../lean/Scripture/Vedic/GbMDLMulticut.lean#L775) |
| L3 | Vedic | GbMDL derivations cannot carry well-founded rule measures: any postulated measure on a Prop-valued derivation is constant | `derivation_measure_is_constant` | [`lean/Scripture/Vedic/GbMDLMulticut.lean:242`](../lean/Scripture/Vedic/GbMDLMulticut.lean#L242) |
| L3 | Vedic | The multicut calculus is semantically sound and equivalent to plain GDeriv derivability | `gmulti_iff_gderiv` | [`lean/Scripture/Vedic/GbMDLMulticut.lean:762`](../lean/Scripture/Vedic/GbMDLMulticut.lean#L762) |
| L3 | Vedic | The nonemptiness premise of the canonical inter condition is redundant in any LKu+-frame: obligations at the universal condition have intersecting contents | `inter_hyp_redundant` | [`lean/Scripture/Vedic/LKuInter.lean:66`](../lean/Scripture/Vedic/LKuInter.lean#L66) |
| L3 | Vedic | AP6's diamond premise is semantically entailed by O(φ/⊤) ∧ O(ψ/⊤); AP6 reduces to intersection closure of N_O(·, W) | `dia_and_of_ob_top` | [`lean/Scripture/Vedic/LKuInter.lean:79`](../lean/Scripture/Vedic/LKuInter.lean#L79) |
| L3 | Vedic | ◊(φ∧ψ) is derivable from O(φ/⊤) ∧ O(ψ/⊤) by (AP1) and (AP3O): AP6's possibility conjunct is redundant as a premise | `deriv_dia_and_of_ob_top` | [`lean/Scripture/Vedic/LKuInter.lean:148`](../lean/Scripture/Vedic/LKuInter.lean#L148) |
| L3 | Vedic | Condition (v) of Definition 2 holds on the LKu+ canonical frame: N_O(·, W) is closed under binary intersection | `canonNo_inter` | [`lean/Scripture/Vedic/LKuInter.lean:159`](../lean/Scripture/Vedic/LKuInter.lean#L159) |
| L3 | Vedic | Condition (v) of Definition 2 holds on the generated submodel classFrame w0 | `classFrame_inter` | [`lean/Scripture/Vedic/LKuInter.lean:196`](../lean/Scripture/Vedic/LKuInter.lean#L196) |
| L3 | Vedic | The generated canonical submodel inherits upward closure of N_O (AP1 frame condition) | `classFrame_upO` | [`lean/Scripture/Vedic/LKuCompleteness.lean:65`](../lean/Scripture/Vedic/LKuCompleteness.lean#L65) |
| L3 | Vedic | The generated canonical submodel inherits downward closure of N_F (AP2 frame condition) | `classFrame_downF` | [`lean/Scripture/Vedic/LKuCompleteness.lean:72`](../lean/Scripture/Vedic/LKuCompleteness.lean#L72) |
| L3 | Vedic | The generated canonical submodel inherits N_O completeness (AP3O frame condition) | `classFrame_complO` | [`lean/Scripture/Vedic/LKuCompleteness.lean:90`](../lean/Scripture/Vedic/LKuCompleteness.lean#L90) |
| L3 | Vedic | The generated canonical submodel inherits N_F completeness by complement exhaustion (AP3F frame condition) | `classFrame_complF` | [`lean/Scripture/Vedic/LKuCompleteness.lean:130`](../lean/Scripture/Vedic/LKuCompleteness.lean#L130) |
| L3 | Vedic | The generated canonical submodel has disjoint N_O and N_F (AP4 frame condition) | `classFrame_disj` | [`lean/Scripture/Vedic/LKuCompleteness.lean:163`](../lean/Scripture/Vedic/LKuCompleteness.lean#L163) |
| L3 | Vedic | The generated canonical submodel inherits upward closure of N_E (AK7 frame condition) | `classFrame_upE` | [`lean/Scripture/Vedic/LKuCompleteness.lean:79`](../lean/Scripture/Vedic/LKuCompleteness.lean#L79) |
| L3 | Vedic | The generated canonical submodel inherits nonemptiness of N_E's first argument (AK8 frame condition) | `classFrame_nonE` | [`lean/Scripture/Vedic/LKuCompleteness.lean:189`](../lean/Scripture/Vedic/LKuCompleteness.lean#L189) |
| L3 | Vedic | The URel-generated canonical submodel satisfies all eight LKu+ frame conditions | `classFrame_LKuFrame` | [`lean/Scripture/Vedic/LKuCompleteness.lean:208`](../lean/Scripture/Vedic/LKuCompleteness.lean#L208) |
| L3 | Vedic | Truth lemma: satisfaction in the canonical model coincides with membership in the maximal consistent set | `truth_lemma` | [`lean/Scripture/Vedic/LKuCompleteness.lean:225`](../lean/Scripture/Vedic/LKuCompleteness.lean#L225) |
| L3 | Vedic | Every consistent set of LKu+ formulas is satisfied at the canonical model | `satisfiable_of_consistent` | [`lean/Scripture/Vedic/LKuCompleteness.lean:319`](../lean/Scripture/Vedic/LKuCompleteness.lean#L319) |
| L3 | Vedic | Completeness of LKu+ (Theorem 3, converse half): every valid formula is derivable | `completeness` | [`lean/Scripture/Vedic/LKuCompleteness.lean:329`](../lean/Scripture/Vedic/LKuCompleteness.lean#L329) |
| L3 | Vedic | Embedding of LPr+ formulas into LKu+: LPr+ validity transports to LKu+ validity over the forgotten elective structure | `valid_embed` | [`lean/Scripture/Vedic/LPrCompleteness.lean:136`](../lean/Scripture/Vedic/LPrCompleteness.lean#L136) |
| L3 | Vedic | The erasure round-trip: erasing the embedding of a P-fragment formula returns it unchanged | `erase_embed` | [`lean/Scripture/Vedic/LPrCompleteness.lean:153`](../lean/Scripture/Vedic/LPrCompleteness.lean#L153) |
| L3 | Vedic | Every LKu+ derivation erases to an LPr+ derivation: the elective schemata map to LPr+ theorems | `deriv_erase` | [`lean/Scripture/Vedic/LPrCompleteness.lean:251`](../lean/Scripture/Vedic/LPrCompleteness.lean#L251) |
| L3 | Vedic | The K-schema with possibility used by the erasure: (U(p -> q) AND dia p) -> dia q from (K) and necessitation | `deriv_k_dia` | [`lean/Scripture/Vedic/LPrCompleteness.lean:225`](../lean/Scripture/Vedic/LPrCompleteness.lean#L225) |
| L3 | Vedic | Completeness of LPr+: every valid formula is derivable, via the LKu+ canonical model and derivation erasure | `completeness` | [`lean/Scripture/Vedic/LPrCompleteness.lean:279`](../lean/Scripture/Vedic/LPrCompleteness.lean#L279) |
| L3 | Vedic | A reified GbMDL derivation all of whose cut formulas have rank zero yields a cut-free derivation | `tder_crk_zero` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:294`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L294) |
| L3 | Vedic | The context-merging rank-zero multicut holds for reified GbMDL derivations | `tder_multicut_rank_zero` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:281`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L281) |
| L3 | Vedic | The Mon/Mon principal obligation cut of rank k reduces to cuts on the immediate subformulas theta, chi (rank at most k-1) followed by Mon at the merged context | `mon_mon_clash` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:453`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L453) |
| L3 | Vedic | The Mon/D1 principal obligation cut reduces to a cut on theta followed by D1 at the merged context | `mon_d1_clash` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:487`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L487) |
| L3 | Vedic | The Mon/D2 principal obligation cut reduces when the other D2 principal lies in the tail context | `mon_d2_clash_of_mem` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:506`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L506) |
| L3 | Vedic | The Mon/D2 principal obligation cut reduces when the cut formula is the D2 node's second principal | `mon_d2_clash_of_second_eq` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:572`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L572) |
| L3 | Vedic | The Mon/D2 principal obligation cut reduces when both D2 principals coincide with the cut formula | `mon_d2_clash_of_eq` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:543`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L543) |
| L3 | Vedic | The rank-zero single-cut step CutElim 0 holds for reified GbMDL derivations | `cutElim_zero` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:641`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L641) |
| L3 | Vedic | From CutElim k, every reified GbMDL derivation of cut rank at most k transforms into one of cut rank at most k-1 | `step_of_cutElim` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:650`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L650) |
| L3 | Vedic | If every rank is eliminable (forall k, CutElim k), every reified GbMDL derivation has a cut-free derivation | `gderiv_of_cutElim` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:707`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L707) |
| L3 | Vedic | The reified 4/4 principal cut reduces to a same-rank cut on strictly smaller premises, of size size A + size B + 2 | `size_fourFourReduce` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:757`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L757) |
| L3 | Vedic | The 4/4 finishing step re-applies rule 4 at the merged conclusion without raising the cut rank | `crk_fourFourFinish` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:774`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L774) |
| L3 | Vedic | The boxed-context erasure required to commute a box cut past Mon/D1/D2 is false | `box_context_erasure_false` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:817`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L817) |
| L3 | Vedic | The strengthening principle required to drop a copied principal in the imp/imp cut is false, in both GDeriv and reified form | `principal_copy_blocks` | [`lean/Scripture/Vedic/GbMDLCutRank.lean:787`](../lean/Scripture/Vedic/GbMDLCutRank.lean#L787) |
| L3 | Vedic | GbMDL derivability depends only on the membership of the two contexts | `gderiv_congr` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:87`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L87) |
| L3 | Vedic | The boxed context of GbMDL is idempotent and distributes over append | `boxes_boxes` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:74`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L74) |
| L3 | Vedic | A rule-4 premise over a boxed context derives the box at that boxed context | `four_self_reduces` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:100`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L100) |
| L3 | Vedic | The principal 4/4 cut clash reduces to a same-rank multicut on the box formula over the boxed merged contexts | `four_four_reduces` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:107`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L107) |
| L3 | Vedic | The boxed merged sequent yields the 4/4 merged conclusion by one application of rule 4 | `four_four_finish` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:118`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L118) |
| L3 | Vedic | Contextual invertibility of rule 4 fails even for box cut formulas | `four_context_box_not_invertible` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:132`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L132) |
| L3 | Vedic | The premise-sharing (shadow) version of rule 4 is unsound | `premise_sharing_four_unsound` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:166`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L166) |
| L3 | Vedic | The saturated variant calculus is derivability-equivalent to GbMDL: Der c G D holds exactly when a saturated derivation exists | `deriv_iff` | [`lean/Scripture/Vedic/GbMDLSatVariant.lean:975`](../lean/Scripture/Vedic/GbMDLSatVariant.lean#L975) |
| L3 | Vedic | The saturated variant is sound for GbMDL semantics | `sound` | [`lean/Scripture/Vedic/GbMDLSatVariant.lean:980`](../lean/Scripture/Vedic/GbMDLSatVariant.lean#L980) |
| L3 | Vedic | The Mon/Mon principal obligation clash closes inside the saturated variant at cut rank k+1 | `smon_mon_clash` | [`lean/Scripture/Vedic/GbMDLSatVariant.lean:758`](../lean/Scripture/Vedic/GbMDLSatVariant.lean#L758) |
| L3 | Vedic | The Mon/D1 principal obligation clash closes inside the saturated variant | `smon_d1_clash` | [`lean/Scripture/Vedic/GbMDLSatVariant.lean:783`](../lean/Scripture/Vedic/GbMDLSatVariant.lean#L783) |
| L3 | Vedic | The Mon/D2 principal obligation clash closes inside the saturated variant when both principals coincide with the cut formula | `smon_d2_clash_of_eq` | [`lean/Scripture/Vedic/GbMDLSatVariant.lean:857`](../lean/Scripture/Vedic/GbMDLSatVariant.lean#L857) |
| L3 | Vedic | The 4/T principal clash closes inside the saturated variant, with retained subformula cuts of rank at most the maximum of the components | `sfour_st_clash` | [`lean/Scripture/Vedic/GbMDLSatVariant.lean:884`](../lean/Scripture/Vedic/GbMDLSatVariant.lean#L884) |
| L3 | Vedic | The context-merging multicut on rank-zero formulas is syntactically eliminable | `gderiv_multicut_rank_zero` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:346`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L346) |
| L3 | Vedic | The rank-zero multicut subsumes the rank-zero shared-context cut | `gderiv_rank_zero_cut_multicut` | [`lean/Scripture/Vedic/GbMDLCutVariant.lean:356`](../lean/Scripture/Vedic/GbMDLCutVariant.lean#L356) |
| L4 | Biblical | Opposed relations of origin require the filioque | `opposed_relations_need_filioque` | [`lean/Scripture/Biblical/Theology/Trinity.lean:74`](../lean/Scripture/Biblical/Theology/Trinity.lean#L74) |
| L4 | Biblical | Creation ex nihilo is satisfiable (relative consistency of P-BIB-CREATION) | `exNihilo_satisfiable` | [`lean/Scripture/Biblical/Theology/Creation.lean:46`](../lean/Scripture/Biblical/Theology/Creation.lean#L46) |
| L4 | Biblical | Gen 1:1 from the registered axiom | `in_the_beginning` | [`lean/Scripture/Biblical/Theology/Creation.lean:59`](../lean/Scripture/Biblical/Theology/Creation.lean#L59) |
| L4 | Biblical | Rev 22:20 — the maranatha response from the promised return | `come_lord_jesus` | [`lean/Scripture/Biblical/Theology/Eschatology.lean:56`](../lean/Scripture/Biblical/Theology/Eschatology.lean#L56) |
| L4 | Biblical | The eschaton promise is not logically forced | `promise_not_forced` | [`lean/Scripture/Biblical/Theology/Eschatology.lean:62`](../lean/Scripture/Biblical/Theology/Eschatology.lean#L62) |
| L4 | Biblical | The eschaton promise is consistent | `promise_consistent` | [`lean/Scripture/Biblical/Theology/Eschatology.lean:71`](../lean/Scripture/Biblical/Theology/Eschatology.lean#L71) |
