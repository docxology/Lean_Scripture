# TODO

The roadmap follows `docs/manuscript/09_limits_and_future_work.md`. Done items were delivered in rounds 3 and 4; open items say what blocks them.

- [x] **Corpora.** Eight pinned, lock-verified shards: OSHB, SBLGNT, Tanzil (verbatim), Dhammapada, Mishnah Berakhot and Kiddushin, Ṛgveda (GRETIL via the `sanskrit-texts/gretil-corpus` mirror, CC BY-NC-SA) and Lunyu (`chinese-poetry`, MIT).
  - [ ] Kanseki Repository texts (Mozi, Daodejing, Zhouyi): blocked until a licence is stated.
- [x] **Pāṇini.** 22 tripādī sūtras (`Tripadi`, `Tripadi2`), including compound ṇatva 8.4.3, optional 8.3.35–37 / 8.4.45 / 8.4.56 / 8.4.63, and 8.4.42–43.
  - [ ] The vārttika making 8.4.45 obligatory before nasal suffixes; 8.2.36 ff., 8.2.66 ff., 8.4.4 ff., 8.4.59, 8.4.62; internal sandhi beyond book 8.
- [x] **OSHB.** All 27 Hebrew and 26 Aramaic stems; every code of the WLC round-trips.
- [x] **Menger.** Exact cut checker; certificate generator (`scripts/menger_certs.py`); 33 kernel-checked certificates on the Muhaddithat isnād dataset.
  - [ ] Multi-IsnadSet: the loader hook exists (`chains_from_records`); the download from data.mendeley.com was refused in the build environment.
- [x] **Apparatus.** SBLGNT apparatus of John; NIV/NA27 citation rule sourced (SBLGNT introduction via ebible.org; Logos notes).
- [x] **Mīmāṃsā.** bMDL deep embedding; GbMDL sequent calculus with soundness, completeness, semantic cut admissibility, FMP (4^n) and decidability.
  - [ ] Syntactic cut elimination; the EXPTIME bound.
  - [ ] LKu / LPr: the open PDF on repositum.tuwien.at could not be downloaded in the build environment.
- [x] **Talmud.** CF2 with the 512-relation census; kinyan (Kiddushin 1:3–5).
- [x] **Ontological arguments.** Gödel's original inconsistency; the 30-theory Benzmüller (2026) dataset with all 159 axioms as hypotheses.
- [x] **Navya-Nyāya.** Cubical Agda bridge; Panday–Ghosh theorems ported (6 of 15 refuted as stated, with corrections).
- [x] **Jain.** Standpoint-indexed connectives for compound *bhaṅga*s (`Jain.Nayavada`): the conjuncts' bhaṅgas determine the compound for exactly 35 of the 49 pairs.
- [x] **Calendars, prosody, numerals.** Easter computus (all years), Hillel II's calendar (lo ADU, 14 keviyot), tabular Hijri (certified bijection), Piṅgala/meru/Hemacandra, gematria/abjad/isopsephy with one place-value law.
  - [ ] Observed calendars; Hebrew month lengths; other tabular Hijri schemes; Piṅgala's saṅkhyā and adhvan.
- [x] **Further traditions.** Farāʾiḍ, the syllogistic census, Dignāga's wheel, the Stoic indemonstrables, Rabbi Ishmael's middot, Anselm (one premise suffices), the First Way and the kalām, Sefer Yetzirah, dependent origination, the Daxue and Lunyu 13.3, the Mūl Mantar.
- [x] **Manuscript.** Every measured number injected from data (`manuscript_vars.yaml`); every formal result a numbered formalism (`formalism.lua`), with its label recorded in `data/formalism_claim_ledger.yaml`.
- [x] **Gate 4.** Hand-written log (14) and blind single-shot language-model run (10).
  - [ ] Iterated loops in which the proposer sees the gate's verdicts.
