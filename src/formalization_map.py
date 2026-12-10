"""Specification claim → Lean declaration map with live ``file:line`` anchors.

The curated ``CLAIMS`` list is the single place where a specification claim is
tied to a declaration; anchors are recomputed from the sources, so the map in
``docs/FORMALIZATION_MAP.md`` cannot drift silently (CI regenerates and diffs it).
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

#: (layer, tradition, claim, fully qualified Lean name)
CLAIMS: list[tuple[str, str, str, str]] = [
    ("L0", "All", "Content uids are strictly ordered, hence collision-free", "Scripture.Core.Corpus.Generated.Sample.uids_nodup"),
    ("L0", "All", "Every generated row is a well-formed locus of its tradition", "Scripture.Core.Corpus.Generated.Sample.all_wellFormed"),
    ("L0", "All", "An accepted shard is collision-free and every payload re-hashes to its uid", "Scripture.Core.Corpus.Blob.verify_sound"),
    ("L0", "All", "Partial isomorphisms compose", "Scripture.Core.Corpus.PartialIso.trans"),
    ("L0", "Biblical", "MT↔LXX psalm numbering is a certified partial bijection (144 of 150 psalms align one-to-one)", "Scripture.Biblical.Versification.psalms_bijective_count"),
    ("L0", "Biblical", "English Malachi 4:5 = Hebrew Malachi 3:23", "Scripture.Biblical.Versification.elijah_verse"),
    ("L0", "All", "JDN day arithmetic: adding n days adds n; March 32 is 1 April", "Scripture.Core.Calendar.JDN.gregorian_overflow"),
    ("L0", "All", "The 1582 reform: Julian 4 October + 1 = Gregorian 15 October", "Scripture.Core.Calendar.JDN.reform_1582"),
    ("L1", "Biblical", "OSHB morphology codes round-trip (parse ∘ print = some)", "Scripture.Biblical.Morphology.parse_print"),
    ("L1", "Biblical", "Distinct morphological analyses never share a code", "Scripture.Biblical.Morphology.print_injective"),
    ("L1", "Biblical", "Every Hebrew and Aramaic stem letter decodes back to its stem", "Scripture.Biblical.Morphology.Stem.ofCode_code"),
    ("L1", "Vedic", "Pāṇinian vowel sandhi covers every vowel junction", "Scripture.Vedic.Panini.rewrite_total"),
    ("L1", "Vedic", "Every sandhi step strictly decreases a well-founded measure", "Scripture.Vedic.Panini.step_decreases"),
    ("L1", "Vedic", "Every derivation ends in a hiatus-free normal form", "Scripture.Vedic.Panini.derive_normal"),
    ("L1", "Vedic", "Tripādī ṇatva rewrites nothing but n ↦ ṇ", "Scripture.Vedic.Tripadi.natva_neutral"),
    ("L1", "Vedic", "8.4.37 padāntasya: the final phoneme is never retroflexed", "Scripture.Vedic.Tripadi.natva_padanta"),
    ("L1", "Vedic", "8.4.44 śāt blocks palatalization in praśna", "Scripture.Vedic.Tripadi.prasna_without_8_4_44"),
    ("L1", "Vedic", "8.3.34 feeds 8.4.40: rāmaḥ ca → rāmaś ca", "Scripture.Vedic.Tripadi.ramas_ca"),
    ("L1", "Vedic", "6.1.158 + 8.4.66 leave exactly one udātta per pada", "Scripture.Vedic.Tripadi.accent_one_udatta"),
    ("L1", "Christian", "Gregorian Easter always falls between 22 March and 25 April", "Scripture.Christian.Computus.gregorianEaster_range"),
    ("L1", "Christian", "Gregorian Easter is always a Sunday (independent JDN weekday)", "Scripture.Christian.Computus.gregorianEaster_sunday"),
    ("L1", "Christian", "Julian (Orthodox) Easter is always a Sunday", "Scripture.Christian.Computus.julianEaster_sunday"),
    ("L1", "Christian", "Gauss's algorithm agrees with the anonymous algorithm, 1583–4099", "Scripture.Christian.Computus.gauss_agrees"),
    ("L1", "Judaic", "Lo ADU rosh: Rosh Hashanah never falls on Sunday, Wednesday or Friday", "Scripture.Judaic.Calendar.lo_adu_rosh"),
    ("L1", "Judaic", "Every Hebrew year has 353–355 or 383–385 days and is one of 14 keviyot", "Scripture.Judaic.Calendar.yearLength_mem"),
    ("L1", "Judaic", "All 14 keviyot are attained", "Scripture.Judaic.Calendar.keviyot_attained"),
    ("L1", "Judaic", "The mean lunation is 29 whole days plus 13753 parts", "Scripture.Judaic.Calendar.lunation_parts"),
    ("L1", "Judaic", "A lunation's remainder crosses into a 30-day month exactly past 25920 − 13753 parts", "Scripture.Judaic.Calendar.lunation_carry"),
    ("L1", "Judaic", "Day gaps between consecutive conjunctions decompose as 29 plus the crossing indicator", "Scripture.Judaic.Calendar.conj_gap_identity"),
    ("L1", "Judaic", "Every conjunction gap is a month: 29 or 30 days", "Scripture.Judaic.Calendar.conjunction_gaps_month_sized"),
    ("L1", "Judaic", "The leap-year rule is 19-periodic: LeapJ (j + 19) = LeapJ j", "Scripture.Judaic.Cycle.leap_period"),
    ("L1", "Judaic", "Every window of 19 consecutive years contains exactly 7 leap years", "Scripture.Judaic.Cycle.leap_count_cycle"),
    ("L1", "Judaic", "The leap years of the first cycle are AM years 3, 6, 8, 11, 14, 17, 19", "Scripture.Judaic.Cycle.leap_years_cycle"),
    ("L1", "Judaic", "Nineteen years contain exactly 235 months (12 × 19 + 7): the Metonic count", "Scripture.Judaic.Cycle.months_cycle"),
    ("L1", "Judaic", "Per 19-year cycle the molad advances by 765433 × 235 parts = 6939 days 17875 parts", "Scripture.Judaic.Cycle.molad_cycle"),
    ("L1", "Judaic", "235 mean lunations fall 1565 parts short of 19 mean Julian years (6939 days 18 hours)", "Scripture.Judaic.Cycle.metonic_drift"),
    ("L1", "Islamic", "Tabular Hijri conversion is a bijection (round trip 1)", "Scripture.Islamic.Hijri.fromDays_toDays"),
    ("L1", "Islamic", "Tabular Hijri conversion is a bijection (round trip 2)", "Scripture.Islamic.Hijri.toDays_fromDays"),
    ("L1", "Islamic", "Hijri leap status repeats every 30 years: IsLeap (y + 30) ↔ IsLeap y", "Scripture.Islamic.Hijri.isLeap_periodic"),
    ("L1", "Islamic", "Every Hijri month is 30 or 29 days; a valid day index stays below 30", "Scripture.Islamic.Hijri.monthLen_range"),
    ("L1", "Islamic", "The Thursday-epoch tabular variant: 1 Muḥarram 1 AH = Thursday 15 July 622 (Julian), JDN 1948439", "Scripture.Islamic.Hijri.thursday_epoch_julian"),
    ("L1", "Islamic", "Rotating the leap-pattern offset keeps eleven leap years per 30-year cycle", "Scripture.Islamic.Hijri.rotated_leap_count"),
    ("L1", "Vedic", "Piṅgala's naṣṭa and uddiṣṭa are inverse: the prastāra is binary counting", "Scripture.Vedic.Pingala.uddista_nasta"),
    ("L1", "Vedic", "Each row of the meru-prastāra sums to 2^n", "Scripture.Vedic.Pingala.meru_row_sum"),
    ("L1", "Vedic", "The meru entry just beyond the diagonal is zero", "Scripture.Vedic.Pingala.meru_beyond_diagonal"),
    ("L1", "Vedic", "Hemacandra: metres of m morae number fib (m + 1)", "Scripture.Vedic.Pingala.matra_count"),
    ("L1", "Vedic", "Hemacandra's count at small arguments: 1, 1, 2, 3, 5 metres for 0–4 morae", "Scripture.Vedic.Pingala.matra_count_small"),
    ("L1", "Vedic", "The traditional 1-based row numbering round-trips through naṣṭa", "Scripture.Vedic.Pingala.rowNo_nasta"),
    ("L1", "Vedic", "Reading a pattern's row number back through naṣṭa returns the pattern", "Scripture.Vedic.Pingala.rowNo_uddista"),
    ("L1", "Judaic", "Atbash is an involution (up to final forms)", "Scripture.Judaic.Gematria.atbash_atbash"),
    ("L1", "Islamic", "The first 22 abjad values are the 22 Hebrew values", "Scripture.Islamic.Abjad.abjad_hebrew"),
    ("L1", "Christian", "Greek isopsephy follows the units–tens–hundreds law (27 letters)", "Scripture.Christian.Isopsephy.greek_place"),
    ("L1", "Judaic", "Sefer Yetzirah: 3 mothers, 7 doubles, 12 simples partition the 22 letters", "Scripture.Judaic.SeferYetzirah.partition_counts"),
    ("L1", "Judaic", "Unordered pairs of any list number n(n−1)/2", "Scripture.Judaic.SeferYetzirah.pairs_length_mul"),
    ("L1", "Judaic", "The 231 gates, each joining two distinct letters", "Scripture.Judaic.SeferYetzirah.gates_231"),
    ("L1", "Judaic", "The seven contraries form a fixed-point-free involution", "Scripture.Judaic.SeferYetzirah.contrary_ne"),
    ("L1", "Judaic", "The three mothers correspond one-to-one to air, water and fire", "Scripture.Judaic.SeferYetzirah.mother_element_bijective"),
    ("L1", "Vedic", "The obligatory form is always among the derived forms (any rule list)", "Scripture.Vedic.Tripadi2.obligatory_mem_derive"),
    ("L1", "Vedic", "Outside names, 8.4.3-aware ṇatva coincides with 8.4.1–2", "Scripture.Vedic.Tripadi2.natvaC_nonsamjna"),
    ("L1", "Vedic", "8.4.3 agaḥ: ṛc-ayana → ṛgayana, the g blocks ṇatva", "Scripture.Vedic.Tripadi2.rgayana"),
    ("L1", "Vedic", "8.4.63 is optional: tat śivaḥ → tac śivaḥ / tac chivaḥ", "Scripture.Vedic.Tripadi2.tac_chivah"),
    ("L1", "Vedic", "8.4.42 na padāntāṭ ṭor anām: madhuliṭ tarati", "Scripture.Vedic.Tripadi2.madhulit_tarati"),
    ("L1", "Vedic", "The vārttika makes 8.4.45 obligatory before nasal suffixes: etat murāriḥ → etan murāriḥ", "Scripture.Vedic.Tripadi3.varttika_makes_8445_obligatory"),
    ("L1", "Vedic", "Promoting 8.4.45 changes modality, not position: it stays ahead of 8.4.55–8.4.63", "Scripture.Vedic.Tripadi3.order_8445_slot"),
    ("L1", "Vedic", "8.4.59 homorganic nasal after 8.3.23: rāmam tanūte → rāman tanūte", "Scripture.Vedic.Tripadi3.anusvara823_feeds_8459"),
    ("L1", "Vedic", "With flags off, Tripadi3 reproduces Tripadi2's outputs and traces on all 31 regression strings", "Scripture.Vedic.Tripadi3.agrees_with_tripadi2"),
    ("L1", "Vedic", "Word-internal ṣatva after i/ṣ: agni-su → agniṣu, vāk-su → vākṣu (8.3.57–59)", "Scripture.Vedic.SandhiInternal.satva_agnisu"),
    ("L1", "Vedic", "Word-internal ṇatva: pūrna → pūrṇa (8.4.1 with the vārttika)", "Scripture.Vedic.SandhiInternal.natva_purna"),
    ("L1", "Vedic", "Dvandva-internal coalescence: rāja-indra → rājendra, prati-eka → pratyeka", "Scripture.Vedic.SandhiInternal.guna_rajendra"),
    ("L1", "Islamic", "Every scheme of the stride-11 tabular-Hijri family has exactly eleven leap years in any thirty", "Scripture.Generated.Gate4Iter1.leap_in_window"),
    ("L1", "Islamic", "Tabular variants with a moved leap year keep eleven leap years in every thirty", "Scripture.Islamic.HijriSchemes.movedOne_leap_in_window"),
    ("L1", "Islamic", "The leap-moved variants are genuinely outside the stride-11 family", "Scripture.Islamic.HijriSchemes.movedOne_not_stride11"),
    ("L1", "Islamic", "Observed month starts diverge from the tabular start by a bounded structural band", "Scripture.Islamic.HijriSchemes.divergence_le"),
    ("L1", "Judaic", "The Semitic root ḥ-d d has value 13 in both scripts: אחד = أحد", "Scripture.Generated.Gate4Iter1.ehad_thirteen"),
    ("L1", "Islamic", "Nūn-sākinah rules partition the 28 consonants (6+6+1+15)", "Scripture.Islamic.Tajwid.partition_exact"),
    ("L1", "Chinese", "Nuclear-hexagram map reaches {Qian, Kun, Jiji, Weiji} in two steps", "Scripture.Chinese.Yijing.nuclear_two_steps"),
    ("L1", "Chinese", "Exactly 8 hexagrams are reversal-symmetric", "Scripture.Chinese.Yijing.reversal_symmetric_count"),
    ("L1", "Oral (Ifá)", "256 odù, 16 principal", "Scripture.Oral.Ifa.meji_count"),
    ("L2", "All", "Rank-certified transmission graphs are acyclic", "Scripture.Core.Provenance.RankCert.no_cycle"),
    ("L2", "All", "Weak Menger duality: disjoint chains ≤ any hitting set", "Scripture.Core.Provenance.Corroboration.disjoint_le_cut"),
    ("L2", "Islamic", "A shared bottleneck narrator caps corroboration at 1", "Scripture.Core.Provenance.Corroboration.bottleneck"),
    ("L2", "All", "The reachability cut checker is sound", "Scripture.Core.Provenance.Menger.cut_sound"),
    ("L2", "All", "An exact Menger certificate bounds every disjoint chain family", "Scripture.Core.Provenance.Menger.ExactCert.maximal"),
    ("L2", "Islamic", "33 exact corroboration certificates on a real isnād dataset, checked by the kernel", "Scripture.Islamic.Generated.IsnadCerts.corroboration_numbers"),
    ("L2", "Islamic", "The largest certified bundle (11 chains) has exactly 6 independent routes", "Scripture.Islamic.Generated.IsnadCerts.narrator_20001_exact"),
    ("L2", "Islamic", "Two chains of bukhari:427 meet at one companion: corroboration exactly 1", "Scripture.Islamic.Generated.IsnadCerts.hadith_bukhari_427"),
    ("L2", "Islamic", "The ḥadīth of intentions is gharīb at its narrowest point", "Scripture.Islamic.Isnad.intentions_corroboration_le_one"),
    ("L2", "Islamic", "A temporally impossible link refutes the chain (inqiṭāʿ)", "Scripture.Islamic.Isnad.forged_link_refuted"),
    ("L2", "Islamic", "400 exact corroboration certificates on Sahih Muslim hadith bundles, checked by the kernel", "Scripture.Islamic.Generated.IsnadMIS.corroboration_numbers"),
    ("L2", "Islamic", "The bundle muslim:2:1108 admits no two interior-disjoint valid chains (corroboration at most 1)", "Scripture.Islamic.Generated.IsnadMIS.hadith_muslim_2_1108_exact"),
    ("L2", "Islamic", "The whole-corpus corroboration of the Muhaddithat graph is exactly 13 (kernel-checked flow decomposition)", "Scripture.Islamic.Generated.CorpusFlow.corroboration"),
    ("L2", "Islamic", "No internally-disjoint family of Prophet→collector chains exceeds 13 (exactness)", "Scripture.Islamic.Generated.CorpusFlow.corpus_exact"),
    ("L2", "Biblical", "Earliest Greek witness lacking the Pericope Adulterae (c. 200)", "Scripture.Biblical.Apparatus.pa_earliest_lacking"),
    ("L2", "Biblical", "No pre-1300 Greek manuscript carries the Comma Johanneum in its text", "Scripture.Biblical.Apparatus.comma_absent_from_early_greek"),
    ("L3", "All", "Horn closure reaches a fixpoint within n rounds", "Scripture.Core.Logic.Horn.close_closed"),
    ("L3", "All", "Closed-chapter verdicts are order-independent", "Scripture.Core.Logic.Horn.close_add_comm"),
    ("L3", "Islamic", "Wuḍūʾ alone never lifts janāba", "Scripture.Islamic.Fiqh.wudu_never_lifts_janaba"),
    ("L3", "Islamic", "Farāʾiḍ: the estate is distributed exactly in every configuration (ʿawl, radd, residue)", "Scripture.Islamic.Faraid.sum_eq_den"),
    ("L3", "Islamic", "ʿAwl never increases a Qurʾānic share", "Scripture.Islamic.Faraid.awl_never_increases"),
    ("L3", "Islamic", "Q 4:11: a son receives exactly twice a daughter", "Scripture.Islamic.Faraid.son_double_daughter"),
    ("L3", "Islamic", "Al-minbariyya: ʿawl from 24 to 27, the wife's eighth becomes a ninth", "Scripture.Islamic.Faraid.minbariyya_awl"),
    ("L3", "Islamic", "Majority radd raises eligible heirs proportionally and leaves the spouse unchanged", "Scripture.Islamic.Faraid.radd_never_decreases"),
    ("L3", "Islamic", "Al-sabr wa al-taqsīm isolates intoxication as the ʿilla", "Scripture.Islamic.Fiqh.illa_is_intoxication"),
    ("L3", "Biblical", "Nadab and Abihu's strange fire is unrepresentable", "Scripture.Biblical.Levitical.strange_fire_untypable"),
    ("L3", "Biblical", "Num 19:12 — no cleanness on day 7 without the day-3 sprinkling", "Scripture.Biblical.Levitical.corpse_missing_third_day"),
    ("L3", "All", "Rank-certified argumentation has exactly one stable extension", "Scripture.Core.Logic.Argumentation.acyclic_unique_stable"),
    ("L3", "Talmudic", "Odd loops admit no stable resolution", "Scripture.Talmudic.Sugya.oddLoop_no_stable"),
    ("L3", "Talmudic", "Even loops admit exactly two", "Scripture.Talmudic.Sugya.evenLoop_two_stable"),
    ("L3", "Talmudic", "Temporal stamping yields a unique ruling", "Scripture.Talmudic.Sugya.stamped_unique"),
    ("L3", "Talmudic", "Torah-level doubt is resolved conservatively", "Scripture.Talmudic.Sugya.deoraita_conservative"),
    ("L3", "Talmudic", "CF2 resolves the odd loop three ways where stable semantics has none", "Scripture.Core.Logic.CF2.oddLoop_cf2"),
    ("L3", "All", "Over all 512 three-argument frameworks CF2 is non-empty and contains every stable extension", "Scripture.Core.Logic.CF2.census_three"),
    ("L3", "Talmudic", "Kiddushin 1:4: R. Meir and the Sages differ exactly on a small animal by pulling or lifting", "Scripture.Talmudic.Kinyan.dispute_literal"),
    ("L3", "Talmudic", "Kiddushin 1:4–5: the animal rules defeat the general movables rule (non-monotonic)", "Scripture.Talmudic.Kinyan.specificity_defeats_general"),
    ("L3", "Talmudic", "Agav: movables pass by money, deed or possession only with land acquired by the same act", "Scripture.Talmudic.Kinyan.agav_requires_land"),
    ("L3", "Talmudic", "Agav is monotone: adding items never undoes an acquisition", "Scripture.Talmudic.Kinyan.acquiredIn_mono"),
    ("L3", "Talmudic", "Dayyo is exact: a capped kal va-ḥomer returns precisely the source's penalty", "Scripture.Talmudic.Middot.dayyo_exact"),
    ("L3", "Talmudic", "Num 12:14: seven days with dayyo, fourteen without", "Scripture.Talmudic.Middot.miriam_dayyo"),
    ("L3", "Talmudic", "Gezerah shavah is a congruence for each shared term", "Scripture.Talmudic.Middot.transfer_congr"),
    ("L3", "Talmudic", "Links through different terms do not compose", "Scripture.Talmudic.Middot.sharesSome_not_transitive"),
    ("L3", "Talmudic", "Kelal u-ferat and perat u-khelal coincide iff the particular exhausts the general", "Scripture.Talmudic.Middot.orders_coincide_iff"),
    ("L3", "Vedic", "SDL with detachment makes the śyena commands inconsistent", "Scripture.Vedic.Mimamsa.sdl_syena_collapse"),
    ("L3", "Vedic", "Dyadic preference semantics keeps them consistent", "Scripture.Vedic.Mimamsa.syena_consistent"),
    ("L3", "Vedic", "Specific duties restrict prohibitions; optional rites do not", "Scripture.Vedic.Mimamsa.syena_violation"),
    ("L3", "Vedic", "bMDL (S4 + axioms 1–3) is sound for finite m-models", "Scripture.Vedic.BMDL.soundness"),
    ("L3", "Vedic", "bMDL derives the D-form ¬O(⊥/θ) from the half-hen axiom", "Scripture.Vedic.BMDL.deriv_D"),
    ("L3", "Vedic", "With □desire, bMDL refutes the śyena commands", "Scripture.Vedic.BMDL.syena_conflict"),
    ("L3", "Vedic", "Without □desire, bMDL does not refute them (two-world m-model)", "Scripture.Vedic.BMDL.syena_consistent"),
    ("L3", "Vedic", "The general prohibition does not strengthen to the desire condition", "Scripture.Vedic.BMDL.no_strengthening"),
    ("L3", "Vedic", "Cut-free GbMDL is sound and complete for finite m-models", "Scripture.Vedic.GbMDL.gderiv_iff_svalid"),
    ("L3", "Vedic", "Cut is admissible in GbMDL", "Scripture.Vedic.GbMDL.cut_admissible"),
    ("L3", "Vedic", "Cut-free GbMDL derivability is decided by a verified saturation procedure", "Scripture.Vedic.GbMDL.dec_iff"),
    ("L3", "Vedic", "Every bMDL theorem has a cut-free sequent derivation", "Scripture.Vedic.GbMDL.hilbert_embedding"),
    ("L3", "Vedic", "bMDL has the finite model property with a 4^n bound", "Scripture.Vedic.GbMDL.fmp"),
    ("L3", "Vedic", "LPr⁺ is sound: every theorem is valid in every LPr⁺-model", "Scripture.Vedic.LPr.soundness"),
    ("L3", "Vedic", "Lemma 1(1): U(φ→¬ψ) refutes the conjunction O(φ/θ) ∧ O(ψ/θ)", "Scripture.Vedic.LPr.lemma1_1"),
    ("L3", "Vedic", "Lemma 1(3): U(φ→ψ) refutes O(φ/θ) ∧ F(ψ/θ)", "Scripture.Vedic.LPr.lemma1_3"),
    ("L3", "Vedic", "LKu⁺ is sound: every theorem is valid in every LKu⁺-model", "Scripture.Vedic.LKu.soundness"),
    ("L3", "Vedic", "AK8: an enjoined elective content is possible (E(φ/ψ) → ◇φ)", "Scripture.Vedic.LKu.ak8_valid"),
    ("L3", "Vedic", "bMDL is consistent: ⊥ is not a theorem (syntactic inner consistency)", "Scripture.Vedic.GbMDL.not_deriv_bot"),
    ("L3", "Vedic", "Every cut-free derivable sequent has a cut-free derivation of depth ≤ 4^|univ|+1 (EXPTIME bound)", "Scripture.Vedic.GbMDL.exptime_bound"),
    ("L3", "Vedic", "A non-valid formula fails in an m-model with ≤ 4^|sub φ| worlds (explicit FMP)", "Scripture.Vedic.GbMDL.fmp_bounded"),
    ("L3", "Vedic", "The GbMDL rule 4 is not invertible (blocks the naive syntactic cut-elimination route)", "Scripture.Vedic.GbMDL.four_not_invertible"),
    ("L3", "Vedic", "Lindenbaum's lemma: every consistent set of formulas extends to a consistent, complete set", "Scripture.Vedic.Lindenbaum.lindenbaum"),
    ("L3", "Vedic", "The Lindenbaum extension decides every formula: φ or ¬φ lies in it", "Scripture.Vedic.Lindenbaum.lindUnion_complete"),
    ("L3", "Vedic", "Every Lindenbaum step preserves consistency of the hypothesis set", "Scripture.Vedic.Lindenbaum.lindSeq_consistent"),
    ("L3", "Vedic", "The deduction theorem holds for hypotheses-derivability: Γ,φ ⊢ ψ implies Γ ⊢ φ→ψ", "Scripture.Vedic.Lindenbaum.Proves.deduction"),
    ("L3", "Vedic", "The formula language is enumerated surjectively by an explicit pairing on Nat", "Scripture.Vedic.Lindenbaum.enumF_surj"),
    ("L3", "Vedic", "Canonical-frame foundations for LKu⁺: worlds are maximal consistent sets closed under derivability", "Scripture.Vedic.LKuCanonical.World.closed"),
    ("L3", "Vedic", "Every theorem is a member of every world", "Scripture.Vedic.LKuCanonical.World.mem_thm"),
    ("L3", "Vedic", "Disjoint theory extensions yield φ → ¬φ' as a theorem", "Scripture.Vedic.LKuCanonical.imp_neg_of_disjoint"),
    ("L3", "Vedic", "Conversely, theorems preserve disjointness of theory extensions", "Scripture.Vedic.LKuCanonical.disjoint_of_imp_neg"),
    ("L3", "Vedic", "Inclusion of theory extensions reflects into theorems", "Scripture.Vedic.LKuCanonical.imp_of_ext_sub"),
    ("L3", "Vedic", "Equal theory extensions yield the biconditional as a pair of theorems", "Scripture.Vedic.LKuCanonical.imp_pair_of_ext_eq"),
    ("L3", "Vedic", "A formula true at every world is a theorem", "Scripture.Vedic.LKuCanonical.deriv_of_universal"),
    ("L3", "Vedic", "Consistency of {¬φ} is equivalent to φ not being a theorem", "Scripture.Vedic.LKuCanonical.consistent_neg_iff"),
    ("L3", "Vedic", "The canonical N_O is upward closed in its first argument (AP1)", "Scripture.Vedic.LKuCanonical.canonNo_up"),
    ("L3", "Vedic", "The canonical N_F is downward closed in its first argument (AP2)", "Scripture.Vedic.LKuCanonical.canonNf_down"),
    ("L3", "Vedic", "The canonical N_O is complete: X and its complement never share a second argument (AP3O)", "Scripture.Vedic.LKuCanonical.canonNo_compl"),
    ("L3", "Vedic", "The canonical N_O and N_F are disjoint (AP4)", "Scripture.Vedic.LKuCanonical.canon_disj"),
    ("L3", "Vedic", "The canonical N_E is upward closed in its first argument (AK7)", "Scripture.Vedic.LKuCanonical.canonNe_up"),
    ("L3", "Vedic", "The first argument of a canonical N_E neighbourhood is nonempty (AK8)", "Scripture.Vedic.LKuCanonical.canonNe_nonempty"),
    ("L3", "Vedic", "AP6 kernel: obligations of φ∧ψ follow from obligations of φ and ψ plus the dia-witness", "Scripture.Vedic.LKuCanonical.ap6_step"),
    ("L3", "Vedic", "The canonical univ-relation is reflexive (T) and transitive (4)", "Scripture.Vedic.LKuCanonicalModel.URel_refl"),
    ("L3", "Vedic", "The canonical univ-relation is symmetric (5)", "Scripture.Vedic.LKuCanonicalModel.URel_symm"),
    ("L3", "Vedic", "The univ-relation is universal on the generated class (axiom 5)", "Scripture.Vedic.LKuCanonicalModel.URel_class_universal"),
    ("L3", "Vedic", "Class-universal membership of χ reflects into univ χ at every class member", "Scripture.Vedic.LKuCanonicalModel.class_reflects"),
    ("L3", "Vedic", "Pointwise implication of theory extensions becomes membership of the implication", "Scripture.Vedic.LKuCanonicalModel.class_imp_mem"),
    ("L3", "Vedic", "Derivations use finitely many hypotheses", "Scripture.Vedic.LKuCanonicalModel.proves_finite"),
    ("L3", "Vedic", "Finite hypothesis lists peel by the deduction theorem", "Scripture.Vedic.LKuCanonicalModel.deduction_ante"),
    ("L3", "Vedic", "K-distribution walks through iterated-implication contexts", "Scripture.Vedic.LKuCanonicalModel.univ_ante_mem"),
    ("L4", "Biblical", "Scott: necessary existence in KB", "Scripture.Core.Logic.Modal.scott_T3"),
    ("L4", "Biblical", "Scott: modal collapse in KB", "Scripture.Core.Logic.Modal.scott_modal_collapse"),
    ("L4", "Biblical", "Scott's axioms are satisfiable", "Scripture.Core.Logic.Modal.scott_consistent"),
    ("L4", "Biblical", "Anderson: necessary existence in KTB", "Scripture.Core.Logic.Modal.anderson_T3"),
    ("L4", "Biblical", "Anderson avoids modal collapse", "Scripture.Core.Logic.Modal.anderson_avoids_collapse"),
    ("L4", "Biblical", "Gödel's original axioms are inconsistent on every frame (K), with no axioms used", "Scripture.Biblical.Theology.GodelOriginal.godel_original_inconsistent"),
    ("L4", "Biblical", "The empty property is an original essence of everything, never a Scott essence", "Scripture.Biblical.Theology.GodelOriginal.empty_not_scott_essence"),
    ("L4", "Biblical", "Proslogion II: the 'greater would be conceivable' premise alone yields existence (Oppenheimer–Zalta)", "Scripture.Biblical.Theology.Anselm.exists_from_P2_alone"),
    ("L4", "Biblical", "That premise forces the description to denote", "Scripture.Biblical.Theology.Anselm.P2_implies_denotes"),
    ("L4", "Biblical", "Without it, the description can denote a non-existent", "Scripture.Biblical.Theology.Anselm.P1_P3_without_P2"),
    ("L4", "Biblical", "Read de re, the premise no longer forces denotation", "Scripture.Biblical.Theology.Anselm.P2_de_re_insufficient"),
    ("L4", "Biblical", "First Way: motion and a well-founded movers' relation give an unmoved mover", "Scripture.Biblical.Theology.FirstWay.first_mover"),
    ("L4", "Biblical", "The no-regress premise is indispensable (ℕ with successor)", "Scripture.Biblical.Theology.FirstWay.regress_indispensable"),
    ("L4", "Biblical", "The premises do not give a unique first mover", "Scripture.Biblical.Theology.FirstWay.not_unique"),
    ("L4", "Biblical", "Well-foundedness already implies 'moved by another'", "Scripture.Biblical.Theology.FirstWay.regress_gives_other"),
    ("L4", "Islamic", "Kalām: no infinite regress of causes gives an uncaused cause", "Scripture.Biblical.Theology.FirstWay.kalam_first_cause"),
    ("L4", "All", "Syllogistic: the 8-region Venn pattern decides validity over all finite models", "Scripture.Core.Logic.Syllogistic.validB_iff"),
    ("L4", "All", "Of the 256 syllogistic forms exactly 24 are valid with existential import and 15 without", "Scripture.Core.Logic.Syllogistic.census"),
    ("L4", "All", "The 24 valid forms are exactly the named moods; nine need existential import", "Scripture.Core.Logic.Syllogistic.named_valid"),
    ("L4", "All", "Darapti is valid only under existential import", "Scripture.Core.Logic.Syllogistic.darapti_needs_import"),
    ("L4", "Buddhist", "Dignāga's wheel: 2 valid, 2 contradictory, 5 inconclusive reasons", "Scripture.Buddhist.Hetucakra.wheel_counts"),
    ("L4", "Buddhist", "A reason is valid iff anvaya and vyatireka hold over the known loci", "Scripture.Buddhist.Hetucakra.valid_iff"),
    ("L4", "Buddhist", "A contradictory reason is pervaded by the absence of the sādhya", "Scripture.Buddhist.Hetucakra.contradictory_iff"),
    ("L4", "Buddhist", "The wheel agrees with Navya-Nyāya pervasion on smoke and fire", "Scripture.Buddhist.Hetucakra.agrees_with_vyapti"),
    ("L4", "Stoic", "Chrysippus's five indemonstrables are schematically valid", "Scripture.Stoic.Indemonstrables.ind4"),
    ("L4", "Stoic", "The fourth indemonstrable needs exclusive disjunction", "Scripture.Stoic.Indemonstrables.fourth_needs_exclusive"),
    ("L4", "Stoic", "Chrysippus's first thema, as a general metatheorem", "Scripture.Stoic.Indemonstrables.first_thema"),
    ("L4", "Stoic", "Affirming the consequent is invalid", "Scripture.Stoic.Indemonstrables.affirming_consequent_invalid"),
    ("L4", "Biblical", "Benzmüller's Gödel 1970 axioms are inconsistent with no frame premise (K)", "Scripture.Biblical.Theology.Notes.GoedelVariantHOML1.Inconsistency"),
    ("L4", "Biblical", "Scott: necessary existence needs only symmetry among frame conditions", "Scripture.Biblical.Theology.Notes.ScottVariantHOML.T3"),
    ("L4", "Biblical", "Scott: modal collapse with A1–A5 and symmetry", "Scripture.Biblical.Theology.Notes.ScottVariantHOML.MC"),
    ("L4", "Biblical", "S4 variant: ◇∃G → □∃G from Ax3 and reflexivity alone", "Scripture.Biblical.Theology.Notes.GoedelVariantHOML1inS4.Th3"),
    ("L4", "Biblical", "Necessarily no Evil-like being (closed with oops in the AFP source)", "Scripture.Biblical.Theology.Notes.ThereIsNoEvil2.NecNoEvil"),
    ("L4", "Buddhist", "FDE: explosion fails", "Scripture.Core.Logic.FDE.explosion_fails"),
    ("L4", "Buddhist", "K3 is the non-glut sub-matrix of FDE", "Scripture.Core.Logic.FDE.k3_submatrix"),
    ("L4", "Buddhist", "The fifth value changes the consequence relation", "Scripture.Core.Logic.FDE.fifth_value_changes_logic"),
    ("L4", "Buddhist", "Emptiness of emptiness T(T(p)) is satisfiable", "Scripture.Buddhist.Catuskoti.sunya_sunya_consistent"),
    ("L4", "Jain", "Exactly seven predications, all realized", "Scripture.Core.Logic.Syadvada.bhanga_surjective"),
    ("L4", "Jain", "Bhaṅgas are not compositional", "Scripture.Core.Logic.Syadvada.not_compositional"),
    ("L4", "Jain", "The pot argument yields the seventh bhaṅga", "Scripture.Jain.Saptabhangi.pot_all_three"),
    ("L4", "Jain", "The bhaṅga of any compound is a function of the joint standpoint pattern", "Scripture.Jain.Nayavada.compound_of_joint"),
    ("L4", "Jain", "Negation is compositional on bhaṅgas (t and f swap)", "Scripture.Jain.Nayavada.neg_compositional"),
    ("L4", "Jain", "The conjuncts' bhaṅgas determine the conjunction exactly for 35 of 49 pairs (one single-valued conjunct, or {asti-avaktavya, nāsti-avaktavya})", "Scripture.Jain.Nayavada.conj_determined_iff"),
    ("L4", "Jain", "The determination table holds for every standpoint family", "Scripture.Jain.Nayavada.determined_sound"),
    ("L4", "Jain", "An asti conjunct is neutral for every standpoint family", "Scripture.Jain.Nayavada.conj_asti_left"),
    ("L4", "Chinese", "The Daxue's regressive and progressive chains together make the eight steps equivalent", "Scripture.Chinese.Daxue.both_equiv"),
    ("L4", "Chinese", "Neither chain alone makes the steps equivalent (countermodel)", "Scripture.Chinese.Daxue.regressive_alone"),
    ("L4", "Chinese", "A root in disorder leaves no branch in order (其本亂而末治者否矣)", "Scripture.Chinese.Daxue.root_disorder"),
    ("L4", "Chinese", "Lunyu 13.3: the rectification sorites is valid and is the contrapositive chain", "Scripture.Chinese.Daxue.negChain_iff"),
    ("L4", "Chinese", "Correct names are necessary, not sufficient, for the people's ease", "Scripture.Chinese.Daxue.rectification_not_sufficient"),
    ("L4", "Buddhist", "The asati clause is the contrapositive of dependence (paccayā)", "Scripture.Buddhist.Paticcasamuppada.asati_iff_requires"),
    ("L4", "Buddhist", "Under dependence, the cessation of a link stops every later link", "Scripture.Buddhist.Paticcasamuppada.cessation_forward"),
    ("L4", "Buddhist", "Idappaccayatā on a linear chain = global arising + global cessation", "Scripture.Buddhist.Paticcasamuppada.idappaccayata_iff"),
    ("L4", "Buddhist", "On conjunctive conditionality graphs cessation propagates along every path", "Scripture.Buddhist.Paticcasamuppada.requires_reach"),
    ("L4", "Buddhist", "With disjunctive conditions, cessation of one condition need not stop the result", "Scripture.Buddhist.Paticcasamuppada.disjunctive_branch"),
    ("L4", "Sikh", "Ik (੧) is a substantive premise: satisfiable, and false with no creator or two", "Scripture.Sikh.Mulmantar.ik_not_valid"),
    ("L4", "Sikh", "Under Ik, an attribute of the creator holds of whatever is the creator", "Scripture.Sikh.Mulmantar.ik_transfer"),
    ("L4", "Sikh", "The opening slok: true at the four named times iff true at every time", "Scripture.Sikh.Mulmantar.slok_iff_always"),
    ("L4", "Sikh", "Akāl (time-invariance) plus truth now gives truth always", "Scripture.Sikh.Mulmantar.akal_now_always"),
    ("L4", "Sikh", "Pauṛī 1: repetition of an invariant-preserving method never reaches the goal (ਲਖ ਵਾਰ)", "Scripture.Sikh.Mulmantar.lakh_var"),
    ("L4", "Navya-Nyāya", "Prop-level witnesses collapse (UIP)", "Scripture.Core.Logic.Intensional.uip"),
    ("L4", "Navya-Nyāya", "Type-level relational routes stay distinct", "Scripture.Core.Logic.Intensional.routes_distinct"),
    ("L4", "Navya-Nyāya", "Coextension without identity", "Scripture.NavyaNyaya.Padartha.coextension_without_identity"),
    ("L4", "Navya-Nyāya", "The delimitor of an absence changes its truth value", "Scripture.NavyaNyaya.Padartha.delimitor_matters"),
    ("L4", "Navya-Nyāya", "Double absence holds exactly where its counterpositive does", "Scripture.NavyaNyaya.Padartha.double_absence"),
    ("L4", "Navya-Nyāya", "Pervasion is asymmetric (the red-hot iron ball)", "Scripture.NavyaNyaya.Vyapti.vyapti_asymmetric"),
    ("L4", "Navya-Nyāya", "Negative concomitance is vacuous for kevalānvayī properties", "Scripture.NavyaNyaya.Vyapti.kevalanvayi_vyatireka_vacuous"),
    ("L4", "Chinese", "Riding is upward monotone (shì ér rán)", "Scripture.Chinese.Mohist.ride_monotone"),
    ("L4", "Chinese", "Killing robbers is not killing people (shì ér bù rán)", "Scripture.Chinese.Mohist.robber_case"),
    ("L4", "Chinese", "Loving people is antitone (zhōu)", "Scripture.Chinese.Mohist.love_antitone"),
    ("L4", "Biblical", "Naive Trinitarian identity collapses", "Scripture.Biblical.Theology.Trinity.naive_identity_collapse"),
    ("L4", "Biblical", "One God under the quotient", "Scripture.Biblical.Theology.Trinity.one_God"),
    ("L1", "Judaic", "The keviah determines the whole month pattern", "Scripture.Core.Calendar.HebrewMonths.monthLengths_determined"),
    ("L1", "Judaic", "The month lengths sum to the year length for every year type", "Scripture.Core.Calendar.HebrewMonths.monthLengths_sum"),
    ("L1", "Judaic", "The liturgical reordering (the year beginning at Nisan) is a permutation of the civil months", "Scripture.Core.Calendar.HebrewMonths.liturgicalLengths_sum"),
    ("L1", "Judaic", "Nisan's length is 30 in every year type, whatever the keviah", "Scripture.Core.Calendar.HebrewMonths.nisan_always_full"),
    ("L1", "Judaic", "The running first-of-month counts fill the year exactly", "Scripture.Core.Calendar.HebrewMonths.monthStarts_last"),
    ("L1", "Judaic", "A leap year shifts Nisan's civil position from seventh to eighth", "Scripture.Core.Calendar.HebrewMonths.nisan_leap_shift"),
    ("L1", "Judaic", "Every month of every Hebrew year has 29 or 30 days", "Scripture.Core.Calendar.HebrewMonths.monthLengths_sizes"),
    ("L1", "Vedic", "Piṅgala's saṅkhyā agrees with the meru: the count of n-syllable metres with k gurus is the meru entry", "Scripture.Vedic.PingalaSankhya.sankhya_eq_meru"),
    ("L1", "Vedic", "The saṅkhyā rows sum to 2^n, the length of the prastāra", "Scripture.Vedic.PingalaSankhya.sankhya_total"),
    ("L1", "Vedic", "Recitation time is additive: every m-mora metre takes m mātrās (the adhvan)", "Scripture.Vedic.PingalaSankhya.adhvan_mora"),
    ("L3", "Vedic", "Rule 4 of GbMDLCut has no initial premisses and stays non-invertible even when Δ = []", "Scripture.Vedic.GbMDL.four_not_invertible_pure"),
    ("L3", "Vedic", "The propositional rules and T of GbMDLCut are invertible in the cut-free calculus", "Scripture.Vedic.GbMDL.impL_invertible"),
    ("L3", "Vedic", "Rank-zero syntactic cut elimination for GbMDL: atoms and bottom cut without semantic detours or rule-4 invertibility", "Scripture.Vedic.GbMDL.gderiv_rank_zero_cut"),
    ("L3", "Vedic", "Rule 4 is not invertible even in its contextual form; the permutation case this blocks is precisely recorded", "Scripture.Vedic.GbMDL.four_context_not_invertible"),
    ("L3", "Vedic", "GbMDL derivations cannot carry well-founded rule measures: any postulated measure on a Prop-valued derivation is constant", "Scripture.Vedic.GbMDL.derivation_measure_is_constant"),
    ("L3", "Vedic", "The multicut calculus is semantically sound and equivalent to plain GDeriv derivability", "Scripture.Vedic.GbMDL.gmulti_iff_gderiv"),
    ("L4", "Biblical", "Opposed relations of origin require the filioque", "Scripture.Biblical.Theology.Trinity.opposed_relations_need_filioque"),
    ("L4", "Biblical", "Creation ex nihilo is satisfiable (relative consistency of P-BIB-CREATION)", "Scripture.Biblical.Theology.Creation.exNihilo_satisfiable"),
    ("L4", "Biblical", "Gen 1:1 from the registered axiom", "Scripture.Biblical.Theology.Creation.in_the_beginning"),
    ("L4", "Biblical", "Rev 22:20 — the maranatha response from the promised return", "Scripture.Biblical.Theology.Eschatology.come_lord_jesus"),
    ("L4", "Biblical", "The eschaton promise is not logically forced", "Scripture.Biblical.Theology.Eschatology.promise_not_forced"),
    ("L4", "Biblical", "The eschaton promise is consistent", "Scripture.Biblical.Theology.Eschatology.promise_consistent"),
]

DECL_RE_TMPL = r"^\s*(?:@\[[^\]]*\]\s*)?(?:noncomputable\s+)?(?:theorem|def|axiom|structure|inductive|abbrev)\s+{name}\b"


@dataclass(frozen=True)
class Anchor:
    layer: str
    tradition: str
    claim: str
    name: str
    path: str
    line: int


def locate(lean_root: Path, name: str) -> tuple[str, int] | None:
    """Find the file and line declaring ``name`` (last component, within its namespace file)."""
    parts = name.split(".")
    short_candidates = [".".join(parts[i:]) for i in range(len(parts) - 1, 0, -1)]
    for path in sorted((lean_root / "Scripture").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        ns_match = re.search(r"^namespace\s+(\S+)", text, re.M)
        ns = ns_match.group(1) if ns_match else ""
        if not name.startswith(ns + "."):
            continue
        rel_name = name[len(ns) + 1 :]
        for short in [rel_name, *short_candidates]:
            pat = re.compile(DECL_RE_TMPL.format(name=re.escape(short)), re.M)
            m = pat.search(text)
            if m:
                line = text[: m.start()].count("\n") + 1
                return (str(path.relative_to(lean_root.parent)), line)
    return None


def anchors(lean_root: Path) -> tuple[list[Anchor], list[str]]:
    found, missing = [], []
    for layer, trad, claim, name in CLAIMS:
        loc = locate(lean_root, name)
        if loc is None:
            missing.append(name)
        else:
            found.append(Anchor(layer, trad, claim, name, loc[0], loc[1]))
    return found, missing


def render(found: list[Anchor]) -> str:
    out = [
        "# Formalization map",
        "",
        "Specification claims → Lean declarations, with `file:line` anchors recomputed from",
        "source by `scripts/formalization_map.py`. Do not edit by hand. CI regenerates this file",
        "and fails on any difference.",
        "",
        "| Layer | Tradition | Claim | Declaration | Anchor |",
        "|---|---|---|---|---|",
    ]
    for a in found:
        short = a.name.split(".")[-1]
        out.append(f"| {a.layer} | {a.tradition} | {a.claim} | `{short}` | [`{a.path}:{a.line}`](../{a.path}#L{a.line}) |")
    return "\n".join(out) + "\n"
