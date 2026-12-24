# Multi-IsnadSet (MIDS): derived certificates

`data/stats/mis.json` and `lean/Scripture/Islamic/Generated/IsnadMIS.lean` are derived
from the Multi-IsnadSet (MIDS) dataset for Sahih Muslim:

> Multi-IsnadSet (MIDS) for Sahih Muslim Hadith with chain of Narrators, based on
> multiple ISNAD datasets (Farooqi et al., *Data in Brief* 54:110439, 2024).
> Mendeley Data, version 2, <https://doi.org/10.17632/gzprcr93zn.2>.

The dataset is distributed under the Creative Commons Attribution 4.0 International
license (CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/>), as stated on its
Mendeley Data page. Under that license, the derived facts committed here — narrator
ids, hadith references, chain counts and Menger certificates — may be redistributed
with attribution.

What is committed: narrator ids, hadith references (Book 2 hadith numbers), and the
corroboration numbers and certificates computed from them (`data/stats/mis.json`,
`lean/Scripture/Islamic/Generated/IsnadMIS.lean`). What is not: the dataset's Arabic
hadith texts, chapter and unit titles, and narrator names are not reproduced in this
repository.

The upstream workbook is not vendored. `scripts/mis_certs.py fetch` verifies the
pinned zip (`mis_gzprcr93zn_v2.zip`, SHA-256 `36ad27dd…`, pinned in `src/mis_certs.py`)
and extracts the three workbooks into the gitignored
`.cache/upstream/pinned/mis_gzprcr93zn/`; when no zip is staged, it downloads the
three pinned workbooks from Mendeley's public API and verifies each file's SHA-256
(`FILE_SHA256`).