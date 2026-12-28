# Notices

Lean Scripture's own code and text (the Lean library under `lean/`, the Cubical Agda bridge under `agda/`, the Python under `src/`, `scripts/` and `tests/`, the documentation and the paper's sources under `docs/`) are licensed under the [Apache License 2.0](LICENSE).

The third-party texts and data the repository redistributes keep their own terms, which are **not** this repository's license. A notice next to each dataset records them; this file indexes those notices.

| Material | Where | Terms | Notice |
|---|---|---|---|
| Pinned corpus shards: Westminster Leningrad Codex and OSHB morphology, SBL Greek New Testament and its apparatus, Tanzil Qurʾān, Pāli texts (SuttaCentral), Mishnah tractates (Sefaria, Torat Emet), Chinese classics, Book of Mormon, Japji Sahib, Clementine Vulgate, Euclid’s Elements and Johns’s Laws of Hammurabi | `data/corpus/shards/` | Per shard: public domain, CC0, CC BY 3.0 or 4.0, MIT, or the source's published terms. The Tanzil text is redistributed verbatim only. | [`data/corpus/shards/NOTICE.md`](data/corpus/shards/NOTICE.md) |
| GRETIL-derived shards: Ṛgveda, Mūlamadhyamakakārikā, Yogasūtra, Kaṭha Upaniṣad | `data/corpus/shards/` | **CC BY-NC-SA 4.0.** Non-commercial use only, and adaptations must be shared under the same license. These four shards, and any work that incorporates them, are therefore non-commercial. | [`data/corpus/shards/NOTICE.md`](data/corpus/shards/NOTICE.md) |
| Multi-IsnadSet (MIDS) for Ṣaḥīḥ Muslim: derived narrator ids, hadith references and certificates | `data/stats/mis.json`, `lean/Scripture/Islamic/Generated/IsnadMIS.lean` | CC BY 4.0, with attribution to Farooqi et al. (2024). The dataset's texts and names are not reproduced. | [`data/stats/NOTICE.md`](data/stats/NOTICE.md) |
| Muhaddithat Networks isnād dataset: derived narrator ids, hadith references and certificates | `data/stats/menger.json`, `lean/Scripture/Islamic/Generated/IsnadCerts.lean`, `lean/Scripture/Islamic/Generated/CorpusFlow.lean` | The source repository states no license, so only derived factual structure is committed; the dataset itself, names and biographies are not. | [`src/menger_certs.py`](src/menger_certs.py) (module docstring) |
| Benzmüller (2026), arXiv:2609.26806 ancillary files | `data/upstream/benzmuller2026/` | CC BY 4.0, copied unchanged. | [`data/upstream/benzmuller2026/NOTICE.md`](data/upstream/benzmuller2026/NOTICE.md) |
| van Berkel et al., "Deontic Paradoxes in Mīmāṃsā Logics: There and Back Again" (JoLLI) | `data/upstream/jlli2023/` | CC BY 4.0, as stated in the document. | [`data/upstream/jlli2023/NOTICE.md`](data/upstream/jlli2023/NOTICE.md) |

Two further sources are used without redistributing their text:

- The Panday–Ghosh port (`agda/PandayGhosh/`) is written from the theorem statements of arXiv:2605.12548 (CC BY-NC-ND 4.0) only; no text of the paper is reproduced.
- The Kanseki Repository texts state no license and are not sharded.

The pins, commits and checksums of every upstream source are in [`data/upstream/sources.yaml`](data/upstream/sources.yaml) and [`data/upstream/sources.lock.json`](data/upstream/sources.lock.json).
