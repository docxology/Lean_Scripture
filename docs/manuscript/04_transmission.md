# Transmission graphs (Layer 2) {#sec:transmission}

## One provenance algebra for witnesses, narrators and lineages

A single node type covers manuscript witnesses (siglum, hand, century), narrators (identifier, lifespan, *jarḥ wa-taʿdīl* grade) and oral lineages. A single edge type records the relation and an optional typed defect: omission, substitution, addition, transposition, *taṣḥīf*, *idrāj* or *inqiṭāʿ*.

Transmission is causal, so a `CriticalGraph` carries an **acyclicity certificate**, not an assertion.

::: {.definition #def:rank-cert title="Acyclicity certificate"}
A *rank certificate* for a transmission graph $(V,E)$ is a function $r : V \to \mathbb{N}$ with $r(u) < r(v)$ for every edge $u \to v \in E$.
:::

::: {.proposition #prop:no-cycle title="Certified graphs are acyclic"}
A graph with a rank certificate has no cycle: no witness reaches itself (`RankCert.no_cycle`). Whether a candidate function is a certificate is decidable (`checkRank_sound`).
:::

## Corroboration that discounts shared narrators, from weak duality to exact certificates

Counting chains over-counts evidence. Forty chains that share one transmitter are, at that generation, a single report. The correct measure is the number of *internally vertex-disjoint* chains, which by Menger's theorem [@menger1927] equals the size of a minimum vertex cut.

::: {.definition #def:corroboration title="Corroboration number"}
For a source $s$ and a collector $t$, the *corroboration number* $\kappa(s,t)$ is the largest size of a family of $s$–$t$ chains that pairwise share no interior narrator.
:::

We prove the direction that certification needs, constructively, for any finite family.

::: {.theorem #thm:weak-duality title="Weak Menger duality"}
If $F$ is a family of internally disjoint chains and $C$ is a set of narrators that meets the interior of every chain of $F$, then (`disjoint_le_cut`)

\begin{equation}
\label{eq:weak-duality}
\mathrm{DisjointFamily}(F) \wedge \mathrm{Hits}(C, F) \implies \lvert F\rvert \le \lvert C\rvert .
\end{equation}
:::

The proof inducts on the family. For each chain it removes one cut vertex the chain uses; disjointness guarantees that no other chain needed that vertex.

::: {.corollary #cor:bottleneck title="Bottleneck"}
If every chain passes through one narrator, every internally disjoint family has at most one chain, however many chains are counted (`bottleneck`).
:::

A `Certificate` pairs a disjoint family of size *k* with a hitting set of size *k*, which by [@thm:weak-duality] fixes the corroboration number at exactly *k*.

Classical grading is a function of that certified number:

- *gharīb*: 1;
- *ʿazīz*: 2;
- *mashhūr*: 3 or more;
- *mutawātir*: at or above a threshold.

Scholars proposed thresholds of 4, 5, 10, 12, 40, 70 and more [@brown2009hadith], so the threshold is an explicit parameter.

::: {.proposition #prop:antitone title="Thresholds only downgrade"}
For a fixed corroboration number, raising the *tawātur* threshold never upgrades a report's grade (`grade_mutawatir_antitone`).
:::

**Worked case.** The ḥadīth of intentions (*innamā al-aʿmālu bi-l-niyyāt*, al-Bukhārī no. 1) is the textbook case of a report that is single-stranded for its first generations. It passes from ʿUmar to ʿAlqama b. Waqqāṣ, then to Muḥammad b. Ibrāhīm al-Taymī, then to Yaḥyā b. Saʿīd al-Anṣārī, and fans out only after Yaḥyā. With five chains through Yaḥyā, [@cor:bottleneck] applies: every interior-disjoint subfamily has at most one chain (`intentions_corroboration_le_one`), and the report is *gharīb* at its narrowest point for any threshold of 2 or more (`intentions_gharib`). The fan-out below Yaḥyā uses generic transmitter identifiers and is illustrative.

**Exact certificates.** Weak duality bounds a family by a set that hits *that family*. To certify that $k$ is the maximum, a cut must meet every valid $s$–$t$ chain, including chains nobody has listed, and there are unboundedly many walks. `Scripture.Core.Provenance.Menger` reduces this to a finite computation. `reach` is the set of nodes reachable from the source without entering the cut. It is a forward closure that reaches its fixpoint within $n$ rounds on $n$ nodes (`reach_closed`).

::: {.theorem #thm:exact-cert title="Exact corroboration certificates"}
(i) If the collector $t$ is not reachable from $s$ without entering a cut $C$, then every valid $s$–$t$ chain meets $C$ in its interior (`cut_sound`). (ii) Consequently, if a disjoint family $F$ and a checked cut $C$ satisfy $\lvert F\rvert = \lvert C\rvert = k$, every internally disjoint family has at most $k$ chains, so $\kappa(s,t) = k$ exactly (`ExactCert.maximal`).
:::

That is Menger's min = max, certified per instance. For the ḥadīth of intentions, the cut $\{\text{Yaḥyā}\}$ passes the check, so the corroboration number is exactly one, not merely at most one among the listed chains (`intentionsCert`). A two-strand *ʿazīz* graph needs a two-node cut, and the checker rejects any single node (`azizCert`).

This formalizes the overlap-discounting idea of recent graph-based ḥadīth authentication [@ghriss2025hadith].

**Exact certificates on real chains.** `scripts/menger_certs.py` runs the checker on a real isnād dataset, the Muhaddithat Networks collection of {{menger.corpus.chains}} chains, with narrators identified by stable ids and the data pinned by commit and checksum. For every narrator reached by more than one chain, it takes the union of the chain prefixes reaching that narrator, computes the maximum number of internally disjoint routes from the Prophet by max-flow on the node-split graph, and extracts a minimum vertex cut of the same size. Each pair becomes an `ExactCert` that the kernel checks (`Scripture.Islamic.Generated.IsnadCerts`): {{menger.certificates}} certificates in about six seconds. The {{menger.narrator_bundles}} narrator bundles hold {{menger.narrator_chains}} chains, but their certified corroboration totals {{menger.narrator_corroboration}}. The largest certified bundle, {{menger.largest.chains}} chains over {{menger.largest.vertices}} narrators, has exactly {{menger.largest.corroboration}} independent routes (`narrator_20001_exact`), and both reports transmitted by two chains are *gharīb*, because their routes meet at a single companion. The whole-dataset graph of {{menger.corpus.vertices}} narrators has corroboration {{menger.corpus.corroboration}} by max-flow, but that value is not kernel-certified, because the decision procedure exhausts memory at that size. The dataset deliberately over-represents chains with women narrators, so these figures describe the dataset, not the tradition. The dataset states no license, so only derived ids and certificates are committed.

The same generator has a loader for Multi-IsnadSet [@farooqi2024multiisnadset]: {{mis.hadiths}} *Ṣaḥīḥ Muslim* hadiths with {{mis.narrators}} narrators, whose {{mis.edges}} transmission edges reconstruct {{mis.chains}} sanad chains. Of the {{mis.bundles}} hadiths carried by at least two sanads, {{mis.distribution.1}} have corroboration 1 (*gharīb*) and {{mis.distribution.2}} have corroboration 2 (*ʿazīz*); {{mis.kernel_checked}} are kernel-checked in `Scripture.Islamic.Generated.IsnadMIS`, and the remaining bundles are recorded in `data/stats/mis.json`.

![The Multi-IsnadSet certification pipeline: transmission edges reduce through reconstructed sanad chains and hadiths to multi-sanad bundles, of which a subset are kernel-checked to an exact Menger bound. Almost every multi-sanad report stays single-stranded (*gharīb*) at its narrowest point.](../../output/figures/isnad.png){#fig:isnad width=92%}

The whole-corpus value is kernel-certified as well. A checked flow decomposition of the Muhaddithat graph certifies its corroboration as exactly {{corpus_flow.corroboration}} — a {{corpus_flow.cut_size}}-narrator minimum cut over {{corpus_flow.vertices}} vertices — without deciding the reachability closure that exhausted memory at this size (`Scripture.Islamic.Generated.CorpusFlow`).

## Chain continuity from lifespans, and typed transmission defects

A teacher→student link has one of three verdicts:

- *certified*, when the teacher's death year is at least the student's birth year plus a minimum hearing age;
- *refuted*, when both dates are known and the condition fails;
- *undetermined*, when a date is unknown.

::: {.definition #def:continuity title="Continuity verdict"}
A teacher→student link with minimum hearing age $a$ is *certified* when the teacher's death year is at least the student's birth year plus $a$, *refuted* when both dates are known and that fails, and *undetermined* otherwise. A chain is refuted as soon as one link is (`refuted_link_refutes`).
:::

The minimum age is a parameter (default 5). Under it:

- Mālik (b. 93, d. 179) → al-Shāfiʿī (b. 150, d. 204) → Aḥmad b. Ḥanbal (b. 164) is certified;
- the "golden chain" Ibn ʿUmar → Nāfiʿ → Mālik is *undetermined*, because Nāfiʿ's birth year is not known. The checker does not certify what the data do not establish;
- a forged link from Nāfiʿ (d. 117) to al-Shāfiʿī (b. 150) is refuted, and by [@def:continuity] so is any chain containing it.

Against a registry of attested teacher→student edges, defects are located and typed. Two adjacent unattested links repaired by substituting one registered narrator are classified as *taṣḥīf*. A single unattested junction between two attested segments is classified as *idrāj* (splicing). This mirrors the corruption types used to evaluate IsnadGuard [@aldoboni2026isnadguard].

## Critical apparatus: witness schemas and the open SBLGNT apparatus

The NA28/UBS5 apparatus text is not reproduced. We encode a typed schema instead:

- witness classes and conventional dates;
- seven reading statuses (includes, includes with doubt signs, omits, omits with a blank space, relocated, added in the margin, lacuna);
- publicly documented attestation facts for two variation units [@metzger1994textual].

Each unit is a total function from witnesses to statuses.

::: {.proposition #prop:pericope title="Pericope Adulterae, John 7:53–8:11"}
Over the encoded witness list, the earliest Greek witness that lacks the passage dates to c. 200 (papyrus $\mathfrak{P}^{66}$) and the earliest that contains it to c. 400 (Codex Bezae) (`pa_earliest_lacking`, `pa_earliest_attesting`); every listed Greek witness before 400 lacks it.
:::

Family 1 relocates it to the end of John and family 13 to after Luke 21:38. A and C are *lacunose* here, a status distinct from omission.

::: {.proposition #prop:comma title="Comma Johanneum, 1 John 5:7b–8a"}
No listed Greek manuscript dated before 1300 carries it in its text (`comma_absent_from_early_greek`); the earliest attestation of any kind is Latin (Priscillian, c. 380).
:::

These theorems are claims about the encoded witness list, so they are only as good as that list. The data sit in one auditable place and can be extended.

**The SBLGNT apparatus.** The SBL Greek New Testament ships an openly licensed apparatus that compares its text with four printed editions: Westcott–Hort, Tregelles, NA28 and Robinson–Pierpont, plus NIV and NA27 where they differ from NA28. It is ingested from the pinned snapshot as {{apparatus.units}} variation units. In each unit the SBLGNT lemma is reading 0, and each edition is assigned the reading it prints. `scripts/apparatus_gen.py` generates `Scripture.Biblical.Generated.ApparatusJohn`, a Layer-2 module that carries all {{apparatus.john.units}} units of John as data. The kernel recomputes each edition's agreement with the SBLGNT, the pairwise agreements and the units where no edition prints the SBLGNT reading, all by `decide`. `pericope_unit` ties the unit that records the Pericope Adulterae as a Robinson–Pierpont addition to the witness-level model above. Two caveats come from the upstream data. NIV and NA27 are cited only where they leave NA28, so an uncited one is read as agreeing with NA28. The pinned repository does not state that rule, but the SBLGNT introduction does, as reproduced by ebible.org and in Logos's notes on the NA28 update of the apparatus; the data agree with it. And SBLGNT prints John 7:53–8:11 in double brackets in its text while the apparatus still records it as a Robinson–Pierpont addition. The NT-wide figures are in *Statistics and visualizations*.
