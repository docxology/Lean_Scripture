# Third-party texts in these shards

The `.bin` blobs contain upstream texts, fetched at the commits and checksums pinned in
[`data/upstream/sources.yaml`](../../upstream/sources.yaml) and
[`sources.lock.json`](../../upstream/sources.lock.json). They are redistributed under their
own terms, which are not this repository's license:

| Shard | Source | Terms |
|---|---|---|
| `oshb` | Westminster Leningrad Codex with morphology from the Open Scriptures Hebrew Bible (github.com/openscriptures/morphhb) | WLC: public domain. OSHB morphology: CC BY 4.0, Open Scriptures. |
| `sblgnt` | SBL Greek New Testament and its apparatus (github.com/LogosBible/SBLGNT) | CC BY 4.0. © 2010 Society of Biblical Literature and Logos Bible Software. |
| `quran` | Tanzil Quran Text, *simple* edition (https://tanzil.net), via the github.com/risan/quran-json mirror | © 2007–2021 Tanzil Project, CC BY 3.0. Verbatim copies only; the text is stored unchanged (no Unicode normalization). Source: Tanzil Project, https://tanzil.net. |
| `dhp` | Dhammapada, Mahāsaṅgīti Pāli root text (github.com/suttacentral/bilara-data) | SuttaCentral public-domain dedication. |
| `hammurabi` | C. H. W. Johns, trans., *The Oldest Code of Laws in the World* (T. & T. Clark, 1903), [Project Gutenberg 17150](https://www.gutenberg.org/ebooks/17150), transcription by David Price. | Public domain in the USA. Numbered sections only. Wrapped lines joined and editorial notice removed. The gap after §65 is retained. |
| `elements` | Euclid, *Elements* I, opening sections. J. L. Heiberg, 1883. [Greek transcription and edition record](https://github.com/vodhash/one-page-papers/tree/6bad4cef7cacd746f671a24e9ac37aa1b220355c/papers/mathematics/euclid-elements-i). Public domain. Section and numeral become the path. Editorial brackets remain in the text. |
| `nidana` | Nidānasaṃyutta selection, Mahāsaṅgīti Pāli root. [SuttaCentral Bilara](https://github.com/suttacentral/bilara-data/tree/f6d46478c00fe266557f4520d0ca6cf3af7a9f05/root/pli/ms/sutta/sn/sn12) | SuttaCentral public-domain dedication, as for `dhp`. Non-heading segments joined by section. |
| `mishnah_berakhot` | Mishnah Berakhot, Torat Emet 357 version, from the Sefaria public export | Distributed by Sefaria from Torat Emet freeware. The export file carries no license field; redistribution rests on Sefaria's published terms for this version. |
| `mishnah_kiddushin` | Mishnah Kiddushin, Torat Emet 357 version, from the Sefaria public export | As for `mishnah_berakhot`. |
| `rigveda` | Ṛgveda-Saṃhitā, ed. Th. Aufrecht (1877); data entry B. A. van Nooten and G. B. Holland; conversion and revision D. Eichler; GRETIL TEI (SUB Göttingen), via the github.com/sanskrit-texts/gretil-corpus mirror | CC BY-NC-SA 4.0, as stated in the file's TEI header. Non-commercial use only; adaptations must be shared under the same license. The shard is such an adaptation (accent marks in `<orig>` dropped, pādas joined, NFC) and is distributed under CC BY-NC-SA 4.0. |
| `lunyu` | Lunyu (論語 / 论语), from github.com/chinese-poetry/chinese-poetry | MIT. © 2016 JackeyGao. The MIT notice applies to copies of that repository's files. |
| `mengzi`, `daxue`, `zhongyong`, `shijing` | Mengzi, Daxue, Zhongyong (四书五经/) and the Shijing (诗经/), from github.com/chinese-poetry/chinese-poetry | MIT. © 2016 JackeyGao, as for `lunyu`. |
| `udana`, `itivuttaka`, `suttanipata` | Udāna, Itivuttaka and Sutta Nipāta, Mahāsaṅgīti Pāli root text (github.com/suttacentral/bilara-data) | SuttaCentral public-domain dedication, as for `dhp`. The repository's LICENSE.md states the CC0 dedication for Bilara texts; SuttaCentral's licensing page, which covers the root texts, was unreachable from the build environment. |
| `mishnah_avot`, `mishnah_sanhedrin` | Pirkei Avot and Mishnah Sanhedrin, Torat Emet 357 version, from the Sefaria public export | As for `mishnah_berakhot`. |
| `mmk` | Nāgārjuna, Mūlamadhyamakakārikā, GRETIL TEI (SUB Göttingen), via the github.com/sanskrit-texts/gretil-corpus mirror | CC BY-NC-SA 4.0, as stated in the file's TEI header. Non-commercial use only; the shard (verse markers removed, lines joined, `<orig>` dropped) is an adaptation distributed under CC BY-NC-SA 4.0. |
| `yogasutra` | Patañjali, Yogasūtra, GRETIL TEI via the same mirror | CC BY-NC-SA 4.0, as for `mmk`. |
| `katha_upanishad` | Kaṭha Upaniṣad, GRETIL TEI via the same mirror | CC BY-NC-SA 4.0, as for `mmk`. |
| `book_of_mormon` | The Book of Mormon, edition bom-4, from github.com/bcbooks/scriptures-json | CC0-1.0 (the repository's package license). The edition omits material under copyright (introduction, footnotes, chapter summaries). |
| `japji` | Japji Sahib (Guru Granth Sahib, angs 1–8), from the Shabad OS database (github.com/shabados/database) | MIT. © Shabad OS Organization and Contributors. The Gurmukhi keeps the database's vishram (pause) marks `;` and `.`. |
| `vulgate_clementine` | Clementine Vulgate, from github.com/scrollmapper/bible_databases | MIT. © 2024 Scrollmapper. The 1592 Clementine text itself is in the public domain. |

`sblgnt_apparatus.jsonl` and `oshb_morph_codes.tsv` are derived from the same sources under the
same terms.

Considered and not sharded: the Kanseki Repository texts on GitHub (github.com/kanripo, e.g. the
Mozi, Laozi and Zhouyi repositories). None of their repositories states a license, and the project
site that would state one was unreachable, so their terms could not be established.

Also considered and not sharded in this round: the GRETIL Bhagavad Gītā (the mirror holds it only
interleaved with commentary); Zoroastrian, Coptic and Ge'ez texts (no GitHub source with a
verifiable license was found).
