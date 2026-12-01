# TODO

The roadmap follows `docs/manuscript/09_limits_and_future_work.md`. Items marked done were delivered in the third round; the open parts say what blocked them.

- [x] **Corpora.** Pinned, lock-verified shards: OSHB, SBLGNT, Tanzil (verbatim), Dhammapada (SuttaCentral), Mishnah Berakhot (Sefaria). CI rebuilds them byte for byte and runs the kernel-proved checker.
  - [ ] GRETIL and CText (hosts unreachable from the build environment).
  - [ ] More Sefaria tractates (Kiddushin is already fetched for `Talmudic.Kinyan`; pin it as a shard).
- [x] **Pāṇini.** Tripādī fragment: 8.3.34, 8.4.1–2, 8.4.37, 8.4.40–41, 8.4.44, 6.1.158, 8.4.66.
  - [ ] Compound ṇatva (8.4.3 ff.), optional visarga forms (8.3.35–37), 8.4.42–43, 8.4.63, internal sandhi beyond the tripādī.
- [x] **OSHB.** All 27 Hebrew and 26 Aramaic stems; every code of the WLC round-trips.
- [x] **Menger.** Exact cut checker (`Menger.cut_sound`, `ExactCert.maximal`).
  - [ ] Run it on Multi-IsnadSet (2,092 nodes and 77,797 edges) once the dataset host is reachable; add a Python certificate generator (max-flow on the split graph).
- [x] **Apparatus.** SBLGNT apparatus of John as generated Lean data; NT-wide agreement statistics.
  - [ ] Confirm the inferred NIV/NA27 citation rule against the SBLGNT introduction.
- [x] **Mīmāṃsā.** bMDL deep embedding, sound for finite m-models; śyena conflict and consistency.
  - [ ] GbMDL sequent calculus, cut admissibility, decidability.
  - [ ] LKu / LPr (axioms not yet read: Springer and TU Wien hosts blocked).
- [x] **Talmud.** CF2 semantics with the 512-relation census; kinyan (Kiddushin 1:3–5).
- [x] **Ontological arguments.** Gödel's original axioms are inconsistent (axiom-free, plain K).
  - [ ] Port the 30-theory dataset of Benzmüller (2026) when it is reachable as data.
- [x] **Navya-Nyāya.** Cubical Agda bridge (`agda/`, `--cubical --safe`).
  - [ ] Port the Panday–Ghosh signature theorems themselves.
- [x] **Gate 4.** Logged, CI-checked run of 14 hand-written candidates with layer and citation checks.
  - [ ] Run the same log over language-model proposals.
