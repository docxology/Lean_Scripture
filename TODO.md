# TODO

The roadmap follows `docs/manuscript/09_limits_and_future_work.md`. Done items were delivered in rounds 3 and 4; open items say what blocks them.

- [x] **Corpora.** Twenty-three pinned, lock-verified shards spanning the Hebrew Bible (OSHB), the Greek New Testament (SBLGNT), the Tanzil Qurʾān, the Pāli canon, the Mishnah, Vedic and Purāṇic texts (GRETIL-derived, CC BY-NC-SA), the Confucian classics, Japji Sahib, the Vulgate and the Book of Mormon; CI rebuilds them byte for byte. Licences are itemised in `data/corpus/shards/NOTICE.md`.
  - [ ] Kanseki Repository texts (Mozi, Daodejing, Zhouyi): blocked until a licence is stated.
- [x] **Pāṇini.** 22 tripādī sūtras (`Tripadi`, `Tripadi2`), including compound ṇatva 8.4.3, optional 8.3.35–37 / 8.4.45 / 8.4.56 / 8.4.63, and 8.4.42–43.
  - [x] The vārttika making 8.4.45 obligatory before nasal suffixes (`Tripadi3.varttika_makes_8445_obligatory`, decided end-to-end), plus 8.2.36 ff., 8.4.4 ff. and 8.4.59 (with 8.3.23 feeding); 8.2.66 ff. and 8.4.62 are recorded as out of scope for the substitution abstraction with reasons in the module docstring; internal sandhi beyond book 8 remains open.
- [x] **OSHB.** All 27 Hebrew and 26 Aramaic stems; every code of the WLC round-trips.
- [x] **Menger.** Exact cut checker; certificate generator (`scripts/menger_certs.py`); 33 kernel-checked certificates on the Muhaddithat isnād dataset.
  - [x] **Multi-IsnadSet.** `Generated/IsnadMIS.lean` reconstructs 14,155 sanad chains from 63,642 transmission edges over 7,748 Ṣaḥīḥ Muslim hadiths, with 400 kernel-checked Menger certificates on multi-sanad bundles; the whole-corpus Menger value is 13 by checked flow decomposition.
- [x] **Apparatus.** SBLGNT apparatus of John; NIV/NA27 citation rule sourced (SBLGNT introduction via ebible.org; Logos notes).
- [x] **Mīmāṃsā.** bMDL deep embedding; GbMDL sequent calculus with soundness, completeness, semantic cut admissibility, FMP (4^n) and decidability.
  - [x] The EXPTIME bound (`GbMDLCut.exptime_bound`) and an explicit finite-model property (`fmp_bounded`).
  - [x] Syntactic cut elimination probed (`GbMDLCutSynth`): rule 4's premise is never initial (`boxes Γ` has no atoms) and the pure Δ = [] restriction stays non-invertible, while the propositional rules and T are invertible. The naive permutative route is closed on kernel-checked ground; the semantic cut-admissibility argument stands.
  - [x] **LKu / LPr** (van Berkel et al., JLLI 2022). Deep embeddings over the bMDL core with neighbourhood semantics, the AP1–AP6 / AK7–AK8 Hilbert systems, per-axiom validity, soundness (Thms 2–3) and Lemma 1; the completeness converse is documented open.
  - [x] **LKu⁺ completeness path (Issue #12).** Lindenbaum's lemma kernel-checked (`Lindenbaum.lean`: explicit enumeration, hypothesis-derivability with the deduction theorem, maximal consistent extension). Canonical-frame foundations kernel-checked (`LKuCanonical.lean`: world theory, the theory↔semantic bridge, and on the full world set AP1/AP2/AP3O/AP4/AK7/AK8 plus the AP6 kernel of `inter`) — no `sorry`s.
  - [x] **Generated submodel.** `LKuCanonicalModel.lean`: the `URel`-class frame with the equivalence-relation structure (T/5/4: `URel_refl`, `URel_symm`, `URel_trans`), class-universality (5: `URel_class_universal`), and the class-reflection lemma (finite support + deduction + necessitation + K: `class_reflects`); six of the eight frame conditions are kernel-checked on the full world set (`canonNo_up`, `canonNf_down`, `canonNo_compl`, `canon_disj`, `canonNe_up`, `canonNe_nonempty`) plus the AP6 kernel (`ap6_step`). The truth lemma and completeness reduce to the single open `inter` condition; `complF` is likewise not yet mechanized. No declaration carries a `sorry`.
    - [ ] The `inter` condition (AP6's frame condition): its standard proof needs the `dia`-witness `∃ u, u(φ∧ψ)`, undetermined by the condition's `∃ v, X v ∧ Y v` hypothesis for `‖φ‖ ⊆ X`-style neighbourhoods. Appendix A of the JLLI paper — vendored at `data/upstream/jlli2023/` (CC BY 4.0) — matches our canonical definitions but only illustrates condition (vii); the `inter` proof is absent from the document.
- [x] **Talmud.** CF2 with the 512-relation census; kinyan (Kiddushin 1:3–5).
- [x] **Ontological arguments.** Gödel's original inconsistency; the 30-theory Benzmüller (2026) dataset with all 159 axioms as hypotheses.
- [x] **Navya-Nyāya.** Cubical Agda bridge; Panday–Ghosh theorems ported (6 of 15 refuted as stated, with corrections).
- [x] **Jain.** Standpoint-indexed connectives for compound *bhaṅga*s (`Jain.Nayavada`): the conjuncts' bhaṅgas determine the compound for exactly 35 of the 49 pairs.
- [x] **Calendars, prosody, numerals.** Easter computus (all years), Hillel II's calendar (lo ADU, 14 keviyot), tabular Hijri (certified bijection), Piṅgala/meru/Hemacandra, gematria/abjad/isopsephy with one place-value law.
  - [x] Hebrew month lengths (`Core/Calendar/HebrewMonths`: the keviah fixes the whole pattern; lengths sum to the year length) and Piṅgala's saṅkhyā and adhvan (`Vedic/PingalaSankhya`: saṅkhyā agrees with the meru and sums to 2^n; recitation time is additive).
  - [ ] Observed calendars; other tabular Hijri schemes.
- [x] **Further traditions.** Farāʾiḍ, the syllogistic census, Dignāga's wheel, the Stoic indemonstrables, Rabbi Ishmael's middot, Anselm (one premise suffices), the First Way and the kalām, Sefer Yetzirah, dependent origination, the Daxue and Lunyu 13.3, the Mūl Mantar.
- [x] **Manuscript.** Every measured number injected from data (`manuscript_vars.yaml`); every formal result a numbered formalism (`formalism.lua`), with its label recorded in `data/formalism_claim_ledger.yaml`.
- [x] **Gate 4.** Hand-written log (14) and blind single-shot language-model run (10).
  - [x] Iterated loops in which the proposer sees the gate's verdicts: `data/gate4/llm2/` (two revisions observed, two candidates accepted, four anchors verified).
