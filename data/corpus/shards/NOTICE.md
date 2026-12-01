# Third-party texts in these shards

The `.bin` blobs contain upstream texts, fetched at the commits and checksums pinned in
[`data/upstream/sources.yaml`](../../upstream/sources.yaml) and
[`sources.lock.json`](../../upstream/sources.lock.json). They are redistributed under their
own terms, which are not this repository's licence:

| Shard | Source | Terms |
|---|---|---|
| `oshb` | Westminster Leningrad Codex with morphology from the Open Scriptures Hebrew Bible (github.com/openscriptures/morphhb) | WLC: public domain. OSHB morphology: CC BY 4.0, Open Scriptures. |
| `sblgnt` | SBL Greek New Testament and its apparatus (github.com/LogosBible/SBLGNT) | CC BY 4.0. © 2010 Society of Biblical Literature and Logos Bible Software. |
| `quran` | Tanzil Quran Text, *simple* edition (https://tanzil.net), via the github.com/risan/quran-json mirror | © 2007–2021 Tanzil Project, CC BY 3.0. Verbatim copies only; the text is stored unchanged (no Unicode normalization). Source: Tanzil Project, https://tanzil.net. |
| `dhp` | Dhammapada, Mahāsaṅgīti Pāli root text (github.com/suttacentral/bilara-data) | SuttaCentral public-domain dedication. |
| `mishnah_berakhot` | Mishnah Berakhot, Torat Emet 357 version, from the Sefaria public export | Distributed by Sefaria from Torat Emet freeware. The export file carries no licence field; redistribution rests on Sefaria's published terms for this version. |
| `mishnah_kiddushin` | Mishnah Kiddushin, Torat Emet 357 version, from the Sefaria public export | As for `mishnah_berakhot`. |
| `rigveda` | Ṛgveda-Saṃhitā, ed. Th. Aufrecht (1877); data entry B. A. van Nooten and G. B. Holland; conversion and revision D. Eichler; GRETIL TEI (SUB Göttingen), via the github.com/sanskrit-texts/gretil-corpus mirror | CC BY-NC-SA 4.0, as stated in the file's TEI header. Non-commercial use only; adaptations must be shared under the same licence. The shard is such an adaptation (accent marks in `<orig>` dropped, pādas joined, NFC) and is distributed under CC BY-NC-SA 4.0. |
| `lunyu` | Lunyu (論語 / 论语), from github.com/chinese-poetry/chinese-poetry | MIT. © 2016 JackeyGao. The MIT notice applies to copies of that repository's files. |

`sblgnt_apparatus.jsonl` and `oshb_morph_codes.tsv` are derived from the same sources under the
same terms.

Considered and not sharded: the Kanseki Repository texts on GitHub (github.com/kanripo, e.g. the
Mozi, Laozi and Zhouyi repositories). None of their repositories states a licence, and the project
site that would state one was unreachable, so their terms could not be established.
