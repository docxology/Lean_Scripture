# Executable law and ritual (Layer 3) {#sec:law}

## Horn-clause legal chapters collapse to finite automata

Suppose a closed legal chapter is a finite set of propositional Horn clauses over *n* atomic facts. `Scripture.Core.Logic.Horn` proves four properties of such a chapter, each for every theory, not only for examples.

::: {.theorem #thm:horn title="Horn chapters"}
Let $H$ be a finite Horn theory over $n$ atoms and $\mathrm{cl}_H$ its forward-chaining closure. Then:
(i) *bounded chaining*: a fixpoint is reached within $n$ rounds (`close_closed`);
(ii) *closure operator*: $X \subseteq \mathrm{cl}_H(X)$ and $\mathrm{cl}_H(X)$ lies below every closed superset of $X$ (`close_extensive`, `close_least`);
(iii) *order independence*: establishing $a$ and then $b$, closing after each step, gives the same state as the reverse order (`close_add_comm`);
(iv) *finite-automaton collapse*: $H$ is a deterministic automaton whose reachable states are closed fact sets (`toDFA`, `toDFA_run_closed`), so at most $2^n$ states matter.
:::

Part (i) counts established facts: a round either changes nothing or adds at least one fact, and at most *n* facts exist. Part (iii) says that a verdict depends only on the set of established facts.

[@thm:horn] is the formal content of the claim that closed fiqh chapters collapse to finite-state machines under Horn theories [@abdelwahab2026alghasali], proved here for all finite Horn theories at once.

## Fiqh: the validity of prayer and elimination of candidate causes

The **validity of prayer** is a Horn chapter. The four acts of *wuḍūʾ* named in Q 5:6 (washing the face, washing the arms to the elbows, wiping the head, washing the feet) yield *wuḍūʾ*. *Wuḍūʾ*, the *qibla*, the entry of the prayer time, covering of the *ʿawra* and intention yield validity. Dropping the wiping of the head makes the prayer invalid (`invalid_without_wiping_head`). Facts presented in any order are accepted by the derived automaton.

The **ritual-purity automaton** has three states: *ṭāhir*, minor impurity and *janāba*. Whether *ghusl* also lifts minor impurity is a madhhab parameter, and it is load-bearing (`ghusl_alone_depends_on_madhhab`).

::: {.proposition #prop:janaba title="Wuḍūʾ never lifts janāba"}
For every sequence of purity events, after a major nullifier no number of *wuḍūʾ* events alone reaches a state that permits prayer (`wudu_never_lifts_janaba`, by induction on the sequence).
:::

***Al-sabr wa al-taqsīm*** (probing and division) [@hallaq1997history] enumerates candidate ratios legis and eliminates every candidate that is not present exactly in the prohibited cases.

::: {.proposition #prop:illa title="Probing and division"}
With the classical case base and the majority view on intoxicating date-wine, intoxication is the only candidate *ʿilla* that survives elimination (`illa_is_intoxication`); with only grape wine and water on record, grape-origin survives alongside it (`underdetermined_with_two_cases`).
:::

The inference is only as strong as its case base, and [@prop:illa] says so.

## Levitical purity as a guarded state monad with proof-carrying access

`LeviticalM` is a state monad over a sanctuary state, with transitions for:

- carcass contact, unclean until evening (Lev 11:24);
- childbirth, 7 and 40 days for a son and 14 and 80 for a daughter (Lev 12);
- corpse contact, with sprinklings on the third and seventh days (Num 19);
- exclusion from the camp (Num 12:14).

Access is guarded by **proof arguments**. Entering the holy of holies requires proofs of purity, of the high-priestly role and that the date is the tenth of the seventh month (Lev 16), so an unauthorized entry is an ill-typed term. Incense fire must come from the altar.

::: {.proposition #prop:strange-fire title="Strange fire is untypable"}
No term of the incense-offering type has a fire source other than the altar, so Nadab and Abihu's "strange fire" (Lev 10:1) is unrepresentable (`strange_fire_untypable`).
:::

The following regressions are checked by `decide`:

- Miriam is outside the camp on day 6 and readmissible on day 7;
- a carcass defiles until evening;
- without the third-day sprinkling there is no cleanness on the seventh day (Num 19:12);
- the bar for a daughter is twice that for a son.

## Talmudic argumentation: odd loops, time stamps and CF2

Dung's abstract argumentation frameworks [@dung1995acceptability] are encoded over `Fin n`, with Boolean checkers proved sound and complete for stable extensions.

::: {.definition #def:stable title="Stable extension"}
For an attack relation $R \subseteq A \times A$, a set $S \subseteq A$ is *stable* when no two members of $S$ attack each other and every argument outside $S$ is attacked by a member of $S$. $R$ is *rank-certified* when some $r : A \to \mathbb{N}$ makes every attack go from lower to higher rank.
:::

::: {.theorem #thm:unique-stable title="Rank-certified frameworks resolve uniquely"}
Every rank-certified framework has exactly one stable extension (`acyclic_unique_stable`), computed by a fuel-indexed labelling whose value is independent of the fuel; uniqueness is proved by strong induction on rank.
:::

For Talmudic disputes [@abraham2011loops; @abraham2014handling]:

::: {.proposition #prop:loops title="Loops and time stamps"}
(i) An odd loop (three positions in a cycle) has no stable extension (`oddLoop_no_stable`); (ii) an even loop (mutual invalidation) has exactly the two one-sided ones (`evenLoop_two_stable`); (iii) under *hilkheta ke-vatrai* ("the law follows the later authorities") only attacks by a later authority on an earlier one are kept, so every stamped dispute is rank-certified by reverse time and, by [@thm:unique-stable], has a unique ruling (`stamped_unique`).
:::

Stable semantics leaves an odd loop with no resolution at all, which misdescribes a *sugya* that leaves a circular dispute open. The SCC-recursive semantics CF2 [@baroni2005scc] treats odd and even loops alike. On a single strongly connected component its extensions are the maximal conflict-free sets. Otherwise it recurses component by component, each restricted to the arguments that the choice made upstream leaves unattacked. `Scripture.Core.Logic.CF2` implements it over bitmasks with explicit fuel, so the kernel can enumerate:

- the odd loop has exactly three CF2 extensions, one per position, where stable semantics has none (`oddLoop_cf2`);
- the even loop keeps its two resolutions, and an acyclic chain its single grounded one (`evenLoop_cf2`, `chain_cf2`).

::: {.theorem #thm:cf2-census title="CF2 census on three arguments"}
For every one of the 512 attack relations on three arguments, self-attacks included, the set of CF2 extensions is non-empty and contains every stable extension (`census_three`, decided by the kernel).
:::

Rabbinic uncertainty is handled by rules, not probabilities [@gabbay2011uncertainty].

::: {.proposition #prop:safek title="Rules for doubt"}
A doubt in a Torah-level matter is resolved stringently: an action is permitted only if every possible state permits it (`deoraita_conservative`). A doubt in a rabbinic matter is resolved leniently, and a Torah-level permission implies the rabbinic one whenever some state is possible (`deoraita_implies_derabbanan`). In monetary law, majority never dislodges possession (`monetary_ignores_rov`).
:::

## Kinyan: modes of acquisition, with the dispute located exactly

Mishnah Kiddushin 1:3–5 lists the acts that transfer ownership. Land and a Canaanite slave pass by money, deed or possession. Movables pass by pulling. A large animal passes by handing over. For a small animal the text records a dispute: R. Meir and R. Eliezer require lifting, and the Sages accept pulling. `Scripture.Talmudic.Kinyan` encodes only what the text lists, as a decidable `acquires : Opinion → Asset → Mode → Bool`, and proves one theorem per clause against the Hebrew and English of the Sefaria export.

::: {.theorem #thm:kinyan-dispute title="The dispute is exactly where the text puts it"}
For all assets $a$ and modes $m$, R. Meir's and the Sages' verdicts differ if and only if $a$ is a small animal and $m$ is pulling or lifting (`dispute_literal`). Under the inclusive reading of the Sages ("by pulling *also*", as in Sefaria's English) they differ only on pulling (`dispute_inclusive`).
:::

::: {.proposition #prop:specificity title="Specificity is non-monotonic"}
Animals are movables, so the general rule of 1:5 ("only by pulling") and the animal rules of 1:4 overlap; the specific rules win, and refining "movable" to "animal" retracts conclusions (`specificity_defeats_general`).
:::

::: {.proposition #prop:agav title="Agav"}
Movables pass together with land acquired by money, deed or possession in the same act, never without land and never the other way round (`agav_requires_land`); adding items to a deal never undoes an acquisition (`acquiredIn_mono`).
:::

## Rabbi Ishmael's middot as inference schemes

`Scripture.Talmudic.Middot` formalizes five of Rabbi Ishmael's thirteen hermeneutical rules as inference schemes over explicit data.

::: {.theorem #thm:dayyo title="Dayyo is exact"}
*Kal va-ḥomer* projects a known penalty from a lighter to a weightier case. With the *dayyo* restriction ("it suffices that the derived be like its source") the projection is capped, and the cap is exact: for every weightier case the capped inference returns precisely the source's penalty (`dayyo_exact`), whereas without the cap the derived penalty can exceed it (`no_dayyo_exceeds`).
:::

::: {.example #ex:miriam title="Miriam, Num 12:14"}
A father's rebuke carries 7 days of exclusion; for the doubled severity of a divine rebuke the uncapped projection gives 14 days and the capped one 7, which is the Torah's own verdict (`miriam_uncapped`, `miriam_dayyo`).
:::

::: {.proposition #prop:gezerah title="Gezerah shavah links do not compose"}
For a fixed shared term, transferring a law between verses that contain it is a congruence (`transfer_congr`) that never removes a law (`transfer_extends`); but "shares some term" is not transitive across different terms, so two links do not compose into one (`sharesSome_not_transitive`).
:::

*Binyan av* is a conservative extension, antitone in the paradigm's relevant features, and it adds nothing when the paradigm lacks the law (`binyan_extends`, `binyan_antitone`, `binyan_needs_paradigm`).

::: {.theorem #thm:kelal title="General and particular"}
*Kelal u-ferat* (general then particular) and *perat u-khelal* (particular then general) give the same extension if and only if the particular exhausts the general (`orders_coincide_iff`); in every case the former is contained in the latter (`kelal_le_perat`). On the standard examples, Lev 1:2 excludes the wild animal and Exod 22:9 includes it (`lev_1_2`, `exod_22_9`).
:::

## Farāʾiḍ: Qurʾānic inheritance, distributed exactly

`Scripture.Islamic.Faraid` makes Qurʾānic inheritance executable for the principal heirs: spouses, sons and daughters, parents, full brothers and sisters, and uterine siblings. Fixed shares follow Q 4:11, 4:12 and 4:176, exclusion (*ḥajb*) removes uterine siblings in the presence of children or the father and full siblings in the presence of sons or the father, and the agnatic residue (*ʿaṣaba*) passes in order of priority, with a son taking twice a daughter. When the fixed shares exceed the estate they are reduced proportionally (*ʿawl*); when they fall short and no residuary remains, the surplus is returned (*radd*), to every fixed-share heir in ʿUthmān's view and to all but the spouse in the majority view, which is a parameter.

::: {.definition #def:faraid-base title="The jurists' base"}
Every Qurʾānic share denominator divides 24 (`quranic_denominators_divide_24`), so every fixed share is an exact numerator over the base (*aṣl*) of 24; a distribution is a list of numerators over a common denominator $D$.
:::

::: {.theorem #thm:faraid title="Exact and proportional distribution"}
For every configuration of the modelled heirs and either *radd* opinion: (i) the final numerators sum exactly to the common denominator, so the whole estate is distributed (`sum_eq_den`); (ii) under *ʿawl* every heir's share $k/D$ is at most its Qurʾānic $k/24$, and all shares are rescaled by one common factor (`awl_never_increases`, `awl_proportional`); (iii) under majority *radd* the eligible heirs' shares rise in the ratio of their Qurʾānic shares while the spouse keeps exactly its own (`radd_never_decreases`, `radd_proportional`, `radd_spouse_unchanged`); and (iv) whenever sons and daughters inherit together, each son receives exactly twice a daughter (`son_double_daughter`).
:::

::: {.example #ex:minbariyya title="al-minbariyya"}
A wife, two daughters and both parents: the fixed shares total 27/24, so the base rises to {{dom.faraid.minbariyya.den}} and the wife's eighth becomes {{dom.faraid.minbariyya.wives}}/{{dom.faraid.minbariyya.den}}, a ninth; the daughters receive {{dom.faraid.minbariyya.daughters}}/{{dom.faraid.minbariyya.den}} and each parent {{dom.faraid.minbariyya.father}}/{{dom.faraid.minbariyya.den}} (`minbariyya_awl`).
:::

The kernel also reproduces the two *ʿumariyyatān*, in which the mother takes a third of what remains after the spouse (`umariyyatan`), *al-mubāhala* with its base of {{dom.faraid.mubahala.den}} (`mubahala_awl`), and *radd* with a wife, whose majority-view base is {{dom.faraid.radd_with_a_wife.den}} (`radd_wife`). Grandparents, grandchildren and consanguine siblings are not modelled, so *al-akdariyya* and the *mushtaraka* are out of scope; neither are bequests, debts or impediments.

![Named inheritance cases as share bars: each bar is one case, divided into the heirs' exact shares of the estate after ʿawl or radd.](../../output/figures/faraid.png){#fig:faraid width=90%}

## Mīmāṃsā deontics: the *śyena*, bMDL and a decidable sequent calculus

The Veda enjoins the *śyena* rite on one who desires to harm an enemy, and it also commands *na hiṃsyāt sarvā bhūtāni*: harm no living being.

::: {.proposition #prop:sdl-collapse title="SDL cannot hold the śyena"}
In Standard Deontic Logic with factual detachment, the two commands are jointly inconsistent on every serial frame (`sdl_syena_collapse`, a direct consequence of axiom D).
:::

Following the Mīmāṃsā analysis [@ciabattoni2015mimamsa; @vanberkel2023deontic], we use preference-based dyadic obligation [@hansson1969deontic].

::: {.definition #def:dyadic title="Dyadic obligation"}
On a finite ranked model, $O(A/B)$ holds when every best $B$-world is an $A$-world.
:::

On finite ranked models the following hold:

- best worlds exist (`best_exists`), and D holds for each condition (`obl_D`);
- the two commands are jointly satisfiable, and there is no obligation of the absurd (`syena_consistent`);
- the conditioned obligation does not detach (`no_factual_detachment`);
- the performer's world violates the standing prohibition (`syena_performer_violates`), which is the Mīmāṃsā verdict that the performer incurs fault;
- abstention is a *better-not* configuration for the rite (`syena_better_not`; cf. @ciabattoni2025betternot).

Specificity separates the *śyena* from the *agnīṣomīya* animal sacrifice. A *duty* (*nitya*) restricts a general prohibition within its own domain, but an optional, desire-based rite (*kāmya*) does not. The kernel checks both verdicts (`agnisomiya_no_violation`, `syena_violation`). This module is a semantic reconstruction in the spirit of the cited calculi, not a port of them.

**bMDL as a deep embedding.** `Scripture.Vedic.BMDL` ports the logic itself.

::: {.definition #def:bmdl title="Basic Mīmāṃsā deontic logic"}
bMDL extends S4 with a dyadic operator $O(\varphi/\theta)$ and three schemata drawn from Mīmāṃsā hermeneutics [@ciabattoni2015mimamsa]: closure under necessary consequence, the "half-hen" principle that incompatible acts are not both enjoined under one condition, and substitution of necessarily equivalent conditions:

\begin{equation}
\label{eq:bmdl-1}
(\Box(\varphi \to \psi) \wedge O(\varphi/\theta)) \to O(\psi/\theta),
\end{equation}

\begin{equation}
\label{eq:bmdl-2}
\Box(\psi \to \neg\varphi) \to \neg(O(\varphi/\theta) \wedge O(\psi/\theta)),
\end{equation}

\begin{equation}
\label{eq:bmdl-3}
(\Box(\psi \leftrightarrow \theta) \wedge O(\varphi/\psi)) \to O(\varphi/\theta).
\end{equation}

Its models are the paper's m-frames: an S4 relation with a neighbourhood function satisfying five conditions, here over `Fin n`.
:::

::: {.theorem #thm:bmdl-sound title="bMDL is sound"}
Every bMDL theorem is valid in every finite m-model (`soundness`), and the D-form $\neg O(\bot/\theta)$ is derivable syntactically from the half-hen schema of [@def:bmdl] (`deriv_D`).
:::

Kernel-checked deciders for the m-frame conditions, for tautologies and for validity in a finite model are each proved correct.

::: {.proposition #prop:syena-bmdl title="The śyena in bMDL"}
The set $\{O(\neg\mathit{harm}/\top),\ O(\mathit{\acute{s}yena}/\mathit{desire}),\ \Box(\mathit{\acute{s}yena} \to \mathit{harm}),\ \Box\mathit{desire}\}$ is refuted by a bMDL derivation (`syena_conflict`); without $\Box\mathit{desire}$ a two-world m-model satisfies the first three, so bMDL does not refute them (`syena_consistent`); and $O(\neg\mathit{harm}/\top) \to O(\neg\mathit{harm}/\mathit{desire})$ is not a theorem (`no_strengthening`).
:::

The formula set is our encoding of the case.

**The sequent calculus GbMDL.** `Scripture.Vedic.GbMDL` adds the paper's cut-free sequent calculus: the G3 propositional rules and the rules 4, T, Mon, D₁ and D₂, with sequents read as sets, so weakening and contraction are admissible. Every rule, cut included, is sound for finite m-models.

::: {.theorem #thm:gbmdl-complete title="Completeness of cut-free GbMDL"}
A sequent is derivable in cut-free GbMDL if and only if it is valid in every finite m-model (`gderiv_iff_svalid`). The proof builds a canonical countermodel whose worlds are the saturated underivable sequents over the subformulas; its neighbourhood function satisfies the five m-frame conditions precisely because Mon, D₁ and D₂ do not apply.
:::

::: {.corollary #cor:gbmdl title="Cut admissibility, embedding and finite models"}
(i) Cut is admissible in GbMDL (`cut_admissible`), proved semantically rather than by syntactic cut elimination; (ii) every Hilbert theorem of bMDL has a cut-free derivation (`hilbert_embedding`); (iii) a non-theorem with $n$ subformulas fails in an m-model with at most $4^n$ worlds (`fmp`).
:::

::: {.theorem #thm:gbmdl-dec title="Decidability"}
A saturation procedure over the finitely many subformula sequents is sound and complete for cut-free derivability (`dec_iff`), so derivability in GbMDL and validity in finite m-models are decidable.
:::

The kernel runs the procedure of [@thm:gbmdl-dec] on axioms T and 4 and on $\neg O(\bot/p)$.

**Inner consistency and the exponential bound.** `Scripture.Vedic.GbMDLCut` completes the proof-theoretic picture of [@ciabattoni2015mimamsa]: bMDL is consistent because no rule derives the absurd from no premises, and every cut-free derivation compresses to exponential depth.

::: {.theorem #thm:gbmdl-exptime title="The EXPTIME bound"}
Every derivable sequent has a cut-free derivation of depth at most $4^{|\mathrm{univ}\,\Gamma\,\Delta|}+1$ (`exptime_bound`), and every valid formula one of depth at most $4^{|\mathrm{sub}\,\varphi|}+1$ (`valid_bounded_depth`); a non-theorem with $n$ subformulas fails in an m-model with at most $4^n$ worlds, now with the bound explicit (`fmp_bounded`). The saturation search space is exactly $4^n$ canonical sequents (`allSeq_length`).
:::

::: {.proposition #prop:gbmdl-blocker title="Why full syntactic cut elimination remains open"}
The G3c-style route — invert every rule, then permute cuts upward — does not apply to GbMDL as stated: rule 4 is not invertible (`four_not_invertible`), since $\Rightarrow \Box p,\ p\to p$ is derivable while its premise $\Rightarrow p$ is not. The duplication-free variant calculus is constructed ([@thm:gbmdl-sat]) and its full rank-step case matrix is proved for all ranks ([@thm:gbmdl-cutelim]). The remaining link is now characterized exactly: `GbMDLSatStep.satStep_syntactic` shows that `SatStep` — the saturation-preservation of the retained cuts — is *equivalent to cut elimination itself* (`satStep_zero_iff`: even the rank-zero instance is cut elimination), so no cheaper discharge exists; and the local route is refuted — the retained `SDer.merge` on a subformula of the principal need not be saturated (`local_sat_preservation_false`). The corrected subformula-closure invariant `SatCl` carries the syntactic endgame on the saturated fragment ([@thm:gbmdl-satcl]); the input side — transferring saturation to derivations coming through `deriv_iff` — is strengthening, refuted (`principal_copy_blocks`), so `gderiv_of_deriv` keeps its semantic proof.
:::

::: {.theorem #thm:gbmdl-sat title="The saturated variant is derivability-equivalent"}
The saturated calculus `SDer` of `Scripture.Vedic.GbMDLSatVariant` carries membership-parametric conclusions and explicit tail and subsat premises, so the `→L`, `→R`, `T` and `4` premises are non-cumulative and the two commutation principles the cumulative rank step needs — principal copying and boxed-context erasure, kernel-refuted there — never arise at the rule level. `SDer.sound` shows the variant sound for GbMDL semantics, and `deriv_iff` gives `Der c Γ Δ ↔ Nonempty (SDer c Γ Δ)`: every GbMDL derivation embeds into the saturated calculus and back. Inside the variant, the obligation principal clashes (`smon_mon_clash`, `smon_d1_clash`, the three `D₂` configurations) and the `4`/`T` clash (`sfour_st_clash`) close at cut rank $k+1$ with retained subformula cuts. `Scripture.Vedic.GbMDLCutElim` proves the full rule-pair case matrix — `cutElim_all : ∀ k, CutElim k`, with the `→`/`→` clash reducing to two retained subformula cuts (`impImp_reduce`) — and `Scripture.Vedic.GbMDLSatStep` characterizes the remaining link exactly ([@thm:gbmdl-satcl]).
:::

::: {.theorem #thm:gbmdl-cutelim title="The saturated rank step closes for all ranks"}
`Scripture.Vedic.GbMDLCutElim` proves the heterogeneous rank step of the saturated variant for every rule pair and every rank: `cutElim_all : ∀ k, CutElim k`. The `ax`/`botL` pairs close outright; the `→`/`→` principal clash reduces to two retained subformula cuts (`impImp_reduce`); `4`/`T` closes through the variant's clash (`sfour_st_clash`) — `4`/`4` is not a principal pair in the non-cumulative calculus; the five obligation clashes close at the merged boxed context (`boxes Γ₁ ++ boxes Γ₂`); every non-principal pair permutes; and nested cuts commute with a retained cut. The rank-zero base `sder_crk_zero` mirrors the reified `tder_crk_zero`. The endgame is conditional on exactly one syntactic link — `SatStep`, the `NoCopy`-preservation of the retained cuts — which `satStep_semantic` supplies semantically, so `gderiv_of_saturated` and `gderiv_of_deriv` (every derivable GbMDL sequent has a cut-free derivation) hold unconditionally.
:::

::: {.theorem #thm:gbmdl-satcl title="The subformula-closure invariant carries the syntactic endgame on the saturated fragment"}
`GbMDLSatStep` first characterizes the remaining link exactly: `satStep_syntactic` — `SatStep` at every rank is equivalent to cut elimination for the saturated fragment (`satStep_zero_iff`: even the rank-zero instance is cut elimination) — and refutes the local route: the retained `SDer.merge` on a subformula of the cut principal need not be saturated (`local_sat_preservation_false`, with the `refL` countermodels), so `Sat`'s single-formula invariant cannot be preserved. The corrected invariant `SatCl` closes over the whole subformula set of the cut formula: a retained cut is `SatCl` exactly when both premises avoid `sub a` (`satCl_merge_iff`) — precisely the obligation the parent cut node already carries — every principal clash's retained cuts are `SatCl`-closed, and the induction delivers `SatClStep` with the syntactic endgame `gderiv_cut_elimination_of_satClStep` — no semantic lemma cited (`satClStep_of_satStep`: no loss against the original link; `satClStep_iff_cutfree`). What remains is precise, and the next two blocks carry it: the nested-cut commutations need a component the parent cannot supply ([@thm:gbmdl-nested]), and the input side — transferring saturation to derivations coming from `Der true` through `deriv_iff` — is strengthening, kernel-refuted, and decomposes exactly ([@thm:gbmdl-input]).
:::

::: {.theorem #thm:gbmdl-nested title="The nested cuts close exactly when the sibling carries the inner subformula closure — and the component must be carried, not derived"}
`GbMDLNestedCut` re-derives both nested commutation shapes (`permuteL_sCut`, `permuteR_sCut`) at their canonical merge reducts and characterizes them exactly: the nested reduct is `SatCl` **iff** the *sibling* premise avoids the whole subformula closure of the inner cut formula (`nestedLReduct_satCl_iff_sibling`, `nestedRReduct_satCl_iff_sibling`) — a component the parent's `sub a` closure supplies whenever the inner formula lies inside the cut formula (`nestedLReduct_satCl_of_mem_sub`), and cannot supply otherwise. That the component is *not derivable* is kernel-refuted: an explicit configuration at the commutation's ranks has every premise-side hypothesis hold while the sibling copies the inner atom into a `T`-tail and the reduct is not `SatCl` (`nestedL_obligation_false`, `nested_canonical_reduct_not_satCl`). The two-component invariant `SatClS` — `SatCl` together with the premise-side `NoCopyAll` component — closes both shapes when the component is *carried* (`nestedLReduct_satClS`, `nestedRReduct_satClS`), and its step transfers into the endgame with no loss (`satClStep_of_satClSStep`, `gderiv_cut_elimination_of_satClSStep`). The carried version's limit is kernel-checked: at the c=b position (`Γ₁ ⊢ a :: b :: Δ₁`) the conclusion-side component the two-sided inner hypothesis needs is false whenever the inner formula occurs in a premise conclusion (`nested_ctx_obstruction` — the cut rule places it there), while the one-sided alternative leaks — the re-fired `→R` tail `(b :: Δ₁) ++ S` violates the inner `NoCopy` (`permuteR_sImpR_nested_leak`). Closing the c=b position needs a genuinely different reduction strategy — innermost-first elimination on the cut rank, or a position-sensitive invariant — not the existing case matrix with an extra conjunct.
:::

::: {.theorem #thm:gbmdl-input title="The input side is exactly single-cut admissibility for cut-free premises"}
`GbMDLInput` decomposes the input side exactly: the unconditional endform for arbitrary `Der true` derivations — every derivable sequent has a cut-free derivation — is *equivalent* to `SingleCut`, single-cut admissibility for cut-free premises (`inputTransfer_iff_singleCut`), by structural recursion on the derivation: every rule re-fires and only the `cut` constructor is handed to the admissibility claim. `SingleCut` in turn is equivalent to the conjunction of the saturated rank step and the input closure (`singleCut_iff_satClStep_and_inputSat`, `inputTransfer_iff_satClStep_and_inputSatClDer`) — so the whole question is one statement, not two. Kernel-checked fragments: the direct construction (`inputTransfer_of_singleCut`), the rank-zero input transfer (`gderiv_of_lowCuts`), and the leaf cases of `SingleCut` close outright (`singleCut_rank_zero`). The natural shortcut is refuted: the identity-tail route — keeping the input derivation's tails verbatim — fails (`fullTail_saturation_false`, with the input witnesses), and both tail repairs it would need are strengthening (`left_tail_trim_false`, `right_tail_trim_false`). The composition with the nested invariant is mechanized: the two-component step plus the input closure yields the cut-free derivation (`gderiv_of_satClSStep_and_inputSatClDer`), and the exact gap is the c=b position of [@thm:gbmdl-nested] together with the carried input closure.
:::

::: {.theorem #thm:gbmdl-frontier title="Passive cuts are deleted, essential cuts isolated, and one class eliminated unconditionally"}
The attack on both residuals is mechanized in `GbMDLCbB` and `GbMDLInputSat`. On the nested side, the merge reducts close **unconditionally** under the component-trace discipline — `TraceOK`, a cut's components tracking which side re-supplies them (`nestedL_trace_closed`, `nestedR_trace_closed`) — while every *commutation* is proven component-lossy: the re-fired rule's tail is conjured from the other premise's conclusion context (`permuteR_sImpR_tail_leak` generalizes the c=b leak off the witness `sub b`; `cb_position_dilemma`). The decisive structural move is the **passive/essential dichotomy**: a formula is *used* when it is a rule principal, an axiom witness, or a cut formula (`Uses`), and if a cut formula is passive in a premise, that premise is *erased* over the narrowed context — same cut rank, `SatCl`, and every `NoCopy` obligation preserved (`erase_left`, `erase_right`) — so the cut is **deleted, not commuted** (`cut_elim_of_notUses_right`, `cut_elim_of_notUses_left`). The `→R` splice is a theorem for passive premises (`splice_sImpR_of_passive`), and every trim is sound (`gderiv_of_trim`, `satClS_of_trim`). What remains of the rank step is the **essential cut** — the cut formula used in *both* premises (`cut_passive_or_essential`): its principal-clash part is merge-based and component-transparent (`noCopyAll_merge_iff`), its deep-use part meets only the right-side conjuring leak. On the input side, the additive **support closure** computes what a derivation genuinely demands by structural recursion (`coreCtx`, `coreAt`: same conclusion, shape and cut rank preserved, `scrk_coreAt`), the invariant is antitone in the tail (`noCopy_sT_not_of_mem` — tails cannot be enlarged), and the support-minimal form is refuted as `SatCl` at the slack witness (`coreSat_false`), whose correct witness is obtained by **rule relocation** (`slackRelocated`). The relocation operator is generalized with a termination weight (`RelocStep`, `relocStep_terminates`) and a discharge calculus for closed conclusions (`Discharge`); on the class `BadCutFree` of derivations whose every cut conclusion is closed, the chain ends **unconditionally** — `gderiv_of_badCutFree`: syntactic cut elimination with no semantic lemma, no `SatClSStep`, no input closure (`sder_satCl_of_badCutFree`, `gderiv_of_satClSStep_and_badCutFree`). The exact gap is kernel-checked on both sides: the essential deep-use shape on the step side, and the open cut on the relocation side — `relocation_gap`: the tautology cut against itself admits no discharge although the sequent has a `SatCl` derivation.
:::
**The descent descends and the clashes carry their components.** `Scripture.Vedic.GbMDLNonRoot` closes the step side's two named bookkeeping items. The descent into non-root cuts is **unconditional**: the recursion `HasPassiveCut` finds a `Uses`-passive cut anywhere below the root, and a size induction erases the first such cut and re-fires every ancestor with its tail verbatim (`erase_first_passive` — rank non-increasing, `SatCl` and every `NoCopy` obligation preserved; the rebuilt `sCut` draws its subformula components from the parent cut's closure at the extended component list). And the five obligation principal clashes now carry their components: the trace discipline generalizes (`noCopyAll_sub_of_traceOK`), and each of the five reducts closes with its rank bound, `SatCl` and the component in hand (`smon_mon_clash_trace`, `smon_d1_clash_trace`, the three `D₂` configurations, `sfour_st_clash_trace`). On the relocation side, `Scripture.Vedic.GbMDLPromote` builds the promotion of the four context-carrying children (`→R`, `→L`, `T`, `Cut`) relative to an explicit weakening datum `CtxLe` — premises weakened by `SDer.mono`, explicit tails verbatim, every obligation transported as an iff — and then **kernel-refutes the unconditional version**: the datum at each shell is *equivalent* to the shell's principal already occurring in its conclusion (`ctxLe_parentWrap_sImpR` and siblings), which every introduction violates (`not_ctxLe_sImpR` and siblings), and no promotion can sit above a cut (`not_parentWrap_cut`). The boundary is now exactly two kernel-checked shapes: the essential deep-use cut on the step side, and the open cut on the relocation side — `openCut_boundary` pins the latter precisely (no `Discharge`, no `ParentWrap`, no `CtxLe` at either instance, while the sequent still has a `SatCl` derivation).
**The two shapes close on their own terms.** `Scripture.Vedic.GbMDLDeepUse` attacks the essential deep-use cut in the descent's same-conclusion discipline: at the premise hosting the cut formula in cut position, the first rule either **copies** that position into a premise conclusion or does not (`UsesRoot`/`UsesBelow`, the dichotomy `rectLeft_or_usesBelow`). Every non-copying row **deletes** the cut outright — the premise is reused verbatim with its explicit tail — and the copying rows delete exactly under passivity; the full case matrix `RectLeft`/`RectRight` covers all nine rules, and the `4` row closes by deletion without ever needing the contextual inversion (`deep_left_sFour`). The descent `erase_first_deep` erases the first deep cut on a deletable row with rank non-increasing and the full invariant preserved. Three rows are kernel-obstructed with the exact mechanism named: the merged commutant is built explicitly and proven to lose the conjured component (`deep_left_sImpL_commutation_obstructed` and siblings for the left `→L`/`T` and right `→R`) — their residual is the merged-conclusion rank step. `Scripture.Vedic.GbMDLOpenCut` closes the open cut on the relocation side: the class `Settled` — every cut node either a **closed cut** (`Discharge`) or a **rebuilt pair** whose `RelocStep` carries a strictly smaller weight — closes under every rule, carries a measured endgame (`cutfree_le_of_settled`), and yields derivability with no semantic lemma (`gderiv_of_settled`). The variant-level open cut **is settled** (`settled_sderOpenCut`): its two-node rebuild has weight 2 < 10, and the rebuilt clause replaces the node outright — `relocation_gap` no longer blocks the class endgame. The exact residual is the structure `CutResidual` (not closed *and* no rebuild), with the dichotomy `settled_or_residual`. The correction `badCutFree_openCut` sharpens the record: at the `Der` level the input closure is a sequent property and transports (proof irrelevance), so the class must live over the `SDer` nodes — where the residual is stated.
**The frontier closes from below on the deletion class, the right residual is corrected, and the residual is floored.** `Scripture.Vedic.GbMDLInnermost` takes the deletion route instead of the commuting one — a deletable cut is deleted at its own conclusion, so nothing is merged and no tail is conjured, and the missing ingredient was accounting, not machinery. All twenty rows are reproved with all three measures at once — rank at most the maximum of the premises, cut count at most the sum and strictly below the node (`delCut_cutCount_lt`), size at most the maximum — with `SatClS` and every `NoCopy` obligation carried (`EraseData`, the twenty `*_sharp` rows); an innermost-first strong induction on size then runs the elimination: from the all-deletable class alone a same-conclusion reduct at every rank (`allDel_reduce`), the `SatClSStep` conclusion without the rank hypothesis (`allDel_step`), and syntactic cut elimination with no semantic ingredient (`gderiv_of_allDel`, also on the passive subclass, `gderiv_of_allPassive`). The boundary is exact (`not_delCut_iff`: non-deletable iff both premises root-essential or failing a matrix), and `GbMDLNestedCut`'s c=b witness — the derivation that refuted the merge-based recovery — is *in* the class and is eliminated (`gderiv_nested_parent`): the residual isolated there is a residual of the commuting proof of the rank step, not of the cut. `Scripture.Vedic.GbMDLImpRSplice` kernel-refutes the literal `GbMDLCbB.ImpRSplice` (`impRSplice_false`): a live-use counterexample satisfies every hypothesis with no spliced premise, the obstruction is characterized generally (`not_spliceBody_of_countervaluation` — one world satisfying the spliced left context and falsifying every non-component member of the merged context), and relocation cannot repair the route because it preserves the sequent. The residual is repaired as `ImpRSpliceGen`, read off the merged context: sufficient for the `→R` row (`impRRow_of_ImpRSpliceGen`), strictly weaker than the literal form, closed in the passive case and at both leaf classes — its live non-leaf case coincides with the `→R` row of `SatClSStep`. `Scripture.Vedic.GbMDLCutResidual` then floors the residual: it is a lower bound — every cut-free empty-tailed proof of a residual's conclusion is at least as heavy as the cut node (`cutResidual_lower_bound`), any inhabitant weighs at least the kernel-checked weight floor (`cutResidual_weight_ge_nine`) while everything lighter is settled — and it is empty on the light-proof fragment: no residual at any `DerBounded`-bound conclusion, a fragment strictly exceeding the closed class (`cutResidual_not_derBounded`, `settled_of_derBounded`).

![The GbMDL syntactic cut-elimination frontier at the settled-class round. Left: the deep-use case matrix — every rule either deletes the cut outright, deletes it exactly under passivity, or is kernel-obstructed with the merged commutant losing the conjured component. Centre: the Settled class at a cut node — a closed cut (a Discharge at the conclusion) or a rebuilt pair whose RelocStep reaches a settled target of strictly smaller weight, with the open cut settled through its supplied two-node rebuild. Right: the named residuals — the merged-conclusion rank step, whose literal right splice is kernel-refuted and whose corrected form is sufficient for the row, and the CutResidual complement, floored by the kernel-checked weight bound and empty on the light-proof fragment.](../../output/figures/frontier.png){#fig:frontier width=98%}

**The step reduces exactly to the residual, and the weight-nine stripe is empty.** `Scripture.Vedic.GbMDLFullElim` reduces the rank step to a single obligation: the `SatClSStep` conclusion for every rank holds **iff** every non-deletable essential cut of rank `k+1` admits a same-conclusion `SatClS` reduct of rank at most `k` (`satClSStep_all_iff_residualCut`) — an exact, equivalent reduction, so the syntactic endgame is one residual wide rather than a matrix deep. Within it, every row on which the cut formula's position is *not copied* into a premise tail is closed at maximal rank with no class hypothesis — `cutDeletion_of_left_sImpR` re-fires the left `→R` row at the cut's own conclusion because `NoCopy a L` leaves no tail to conjure, with the dual `cutDeletion_of_right_sImpL`, the box and modal rows, and both contractions closing by congruence — the deletion-class row carries the endgame of the previous paragraph into the reduction (`cutDeletion_of_delCut`), the assembly runs by strong induction on size (`satClSStep_of_cutDeletion`), and the endforms compose on the residual (`gderiv_cut_elimination_of_residualCut`); the unconditional endgame remains the semantic route (`gderiv_cut_elimination_semantic`, labelled as such). `Scripture.Vedic.GbMDLCutStripe` then empties the weight-nine stripe: every cut of weight at most nine is settled (`settled_of_weight_le_nine` — the four unary rows pinned against their leaf subcases, tails emptied, kept, or shrunk with the `NoCopy` component transported), the residual floor moves to ten (`cutResidual_weight_ge_ten`), and the rung that iterates the argument is proved once, in general form (`cutResidual_weight_ge_of_stripe`: if every cut whose premises sum to a given weight bound is settled, every residual exceeds it by seven — the rung mechanized here is the third, the next is the fourth, blocked exactly where the deep-use obstruction lives). The weight-ten boundary is attained by the open cut itself (`openCut_at_ten`), already settled through its rebuild.

**The splice route narrows and the stripe ladder gains its fourth rung.** `Scripture.Vedic.GbMDLResidual` reduces the residual's `→R` row to a shared-context splice — `SharedSplice`: the parent cut's component, saturation and `NoCopy` data at the subformula, with ranks at most `k`, suffice to re-fire the rule at the spliced premise (`spliceStep_of_sharedSplice`) — and then kernel-refutes the splice as a *uniform* sufficient condition (`not_sharedSplice`): at the live-use counterexample the spliced derivant would be an undecidable atom-to-atom sequent. The instance's own row conclusion nevertheless has a cut-free reduct (`sharedSpliceCounter_reduct`), so the refutation narrows the route without closing the row: what remains is the root-use case, where the cut formula is the left node's principal and every explicit tail must avoid it — a different right context, or a reduct built from the escape formula directly. `Scripture.Vedic.GbMDLStripeFour` gains the stripe ladder's fourth rung on the closable family: a leaf premise makes the cut formula redundant in exactly the weakening datum the premise's last rule needs, so the leaf-versus-heavy shapes settle outright and the heavy-versus-leaf shapes settle with an axiom right premise; every cut whose premises sum to weight four or less is settled or in the named `Obstructed` family (`settled_or_obstructed_of_premise_sum_le_four`), the obstructed members are kernel-inhabited with a non-closed conclusion (`obstructed_openCut`, the `⊥`-head witnesses), and on the closable family every residual weighs at least eleven (`cutResidual_weight_ge_eleven_of_not_obstructed`) — the two-two pair being the open cut, settled only through its supplied reconstruction.

**The bottom heads settle and the root-use row narrows to one rank step.** `Scripture.Vedic.GbMDLStripeFive` attacks the obstructed family on a device the promotion machinery could never conjure: a weight-at-most-two premise is a unary rule over a leaf, and a leaf can be rebuilt at a smaller context (`refitRight`, `refitLeft`). All three bottom-headed heavy-versus-leaf shapes are settled by stripping the `⊥` the cut injects into the premise tails (`stripTail`, `stripHead`) and re-firing the root at the cut's own conclusion (`settled_of_sCut_botImpL`, `settled_of_sCut_botT`, `settled_of_sCut_botImpR` — the `botImpR` bottom-tail case closes without using the tail's `⊥`); the two-two pair settles whenever the cut formula is redundant in a conclusion context (`settled_of_pairTwoTwo_of_cut_redundant`, trimming it from the premise contexts), and its unconditional deep-dive shape closes outright. The family is consequently shrunk: `ObstructedFive` is exactly the two-two pairs whose cut formula is in *neither* context (`obstructedFive_iff`), the rung is restated on it (`settled_or_obstructedFive_of_premise_sum_le_four`), and a residual of weight at most ten now forces its premise weights to be exactly two and two (`cutResidual_weights_at_ten_five`) — the heavy-versus-leaf shape is gone from the boundary. The open cut's supplied rebuild is kernel-checked to be a genuine cut-free reduct of the same conclusion at the smaller weight (`openCut_reduct_cutfree`) — a reconstruction rather than a re-firing. `Scripture.Vedic.GbMDLResidualRoot` then takes the root-use `→R` row itself — the cut formula the principal of the left `→R` node, every explicit tail forbidden to carry it (`RootImpRRow`, from the exact invariant conjunction `rootImpR_invariants`) — and closes the whole matrix around three folds (`rootImpRRow_of_folds`): the escape reduct when `x → y` is already in the right context (`rowReduct_of_mem_right`, same premise, same tail), the congruence and every other root unconditional, the closed-conclusion case discharging outright, the fold at the parent's principal always available — the re-fired premise itself (`impRFold_self`) — and the escape reduct at the parent's *own rank* with the full tail (`escapeReduct_at_succ`). What remains is exactly the one-rank-step fold at an escape principal, the cut-root fold, or a direct reduct; the inhabited implication-free instance (`rootImpR_instance`) shows the escape principal may not exist at all, so the row is neither proved nor refuted, with every uniform route kernel-checked against it (`no_congr_drop`, `escapeReduct_cut`).

**The escape fold is not a rank problem, the ladder's rungs stop at weight three, and the residual is pinned.** `Scripture.Vedic.GbMDLEscapeFold` reframes the escape route: erasure reaches the `→R` premise transitively and trims the cut formula out at the row's own rank (`impRFold_of_notUses` — the passive shape needs no rank step and no whole-tail bookkeeping), while the escape construction itself is rank-inadequate by a lower bound (`escapeCut_scrk_eq`: every reduct it returns carries the cut's exact rank), so no descent was ever needed where erasure applies. The exact residual is named: `DeepUseFold` — an escape principal whose right premise *essentially uses* the cut formula — with an inhabited kernel-checked instance where the row's data holds, the premise uses the cut formula, and both the fold and the row reduct exist. `Scripture.Vedic.GbMDLCutFold` closes one of the three routes outright: the right premise an `→L` at the cut formula reducts the row at rank `k` (`rowReduct_R_sImpL_root`, the two retained subformula cuts composed), and the cut-root fold is exactly its two premise obligations (`cutFold_iff_premises`) — new derivations, not transports of the inner premises, whose route through the cut on `a` costs exactly the successor rank and whose one named ingredient at that rank (no-copy of the inner cut formula's subformulas in the left premise) is kernel-shown independent of the row's data. The row now rests exactly on the two parent-shaped folds (`rootImpRRow_of_residualFolds`). `Scripture.Vedic.GbMDLStripeSix` answers the reconstruction route negatively and definitively: the redundant-free family at atom cut formulas is exactly `Settled` ∪ `HardShape` (`atom_case`), and `HardShape` contains a kernel-checked weight-ten residual (`hard_cutResidual`) — so the unconditional rung at weight sum four is *false*, not merely unclaimed: every stripe ladder beyond the third rung stops, permanently. Within the hard shape — both premises `→R` over leaves, the cut formula in the left tail and the right body, avoiding both contexts — the surviving frontier is the settled/residual split, with the foreign-tail obstruction kernel-checked (`no_cutfree_avoidAllBut_hardΔ`: no cut-free reduct of the weight-ten residual avoids all but the cut formula).

**The deep-use fold is valid unconditionally, the cut-root fold closes in two shapes at its own rank, and the hard-shape split is decided as proper and tail-sensitive.** `Scripture.Vedic.GbMDLDeepUseFold` re-opens the deep-use residual with the semantic side and finds that the essential use is not the obstruction: the fold's sequent is valid unconditionally (`sValid_escapeFold` — at a world where the cut formula is true the essential premise yields the consequent, where it is false the other premise yields a tail member; no rank, no deletion hypothesis, no component), validity lifts to a cut-free saturated derivation at rank zero (`sder_cutfree_of_sValid`), and the fold closes at the empty component at every rank (`deepUseFold_nil`) and at the cut formula in the left context for every component (`impRFold_of_mem_left`), so the row reduces exactly to the cut-root obligation and the deep-use residual (`rootImpRRow_of_cutFold_deepUseResidual`) — the remaining content is the component discipline `NoCopyAll S`, kernel-checked strictly stronger than derivability: it fails at a derivable segment (`not_noCopyDerivable_distinguished`). `Scripture.Vedic.GbMDLCutRoot` closes the cut-root fold at its own rank in two shapes — the inner cut passive in the cut formula (`cutFold_of_passive`, erasure of the cut formula from both inner premises) and the inner cut formula equal to the outer one (`cutFold_of_inner_eq`) — with the exact dichotomy fold-or-essential-use (`cutFold_or_essential`), the missing ingredient implied whenever the inner formula sits in the outer's subformula closure (`cutFold_succ_of_sub`), and both fold premises always cut-free derivable at rank zero (`foldPremises_rank_zero`). `Scripture.Vedic.GbMDLStripeSeven` decides the settled/residual split inside the hard shape: it is proper and tail-sensitive — the exact cut-node criterion (`hardShape_settled_iff`), every member settled or residual-shaped (`hardShape_settled_or_residual`), the two sides meeting at a single conclusion sequent (`same_conclusion_split`: the redundant-tail member settles by a weight-three reconstruction, `red_settled`, while every tail-minimal member over the canonical shape is a kernel-checked residual, `hardShapeMin_cutResidual`) — so no shape-level verdict exists, and the surviving frontier is the disciplined tail-free leaf sequents.

![The architecture of GbMDL syntactic cut elimination. Three routes leave the rank-zero strip: the commuting/merge route, closed at rank zero and refuted as a general principal-copy block; the deletion route, which closes the all-deletable class unconditionally and now supplies the maximal-rank rows of the full reduction; and the relocation route, whose rebuilt pairs settle the open cut. Two orange strips mark the remaining frontier: the `→R` rank step — the literal splice kernel-refuted, the corrected form sufficient, the live non-leaf case open — and the residual stripe, whose weight-nine band is now empty and whose floor has moved to ten.](../../output/figures/elimination.png){#fig:elimination width=95%}


**The multicut route.** `Scripture.Vedic.GbMDLMulticut` records how far the permutation route gets. At rank zero it closes: for a cut formula that is an atom or `⊥`, the cut is eliminated syntactically by structural induction on the left premise, with every rule that would discard the cut formula re-pointed to the cut's right context (`gderiv_atom_cut`, `gderiv_bot_cut`, `gderiv_rank_zero_cut`). The step to rank one is the obstruction: the contextual form of rule 4 that it needs is refuted in general (`four_context_not_invertible`), and the box instance of that principle is left open. The multicut relation itself — cutting many copies of one formula at once — is semantically sound and derives exactly the cut-free sequents (`gmulti_iff_gderiv`); that is a semantic equivalence, not an elimination procedure.

**Why the measure must be reified.** A cut-elimination argument needs a measure that sees the shape of a derivation. No such measure exists on `Der`: the relation is `Prop`-valued, so all proofs of a sequent are equal and every postulated `f : Der true Γ Δ → Nat` is constant (`derivation_measure_is_constant`). `GbMDLMulticut` therefore reifies derivations as the `Type`-valued `TDer`, on which `size` and the cut rank `crk` are computable: `size` strictly decreases along every rule premise, and `crk` bounds the maximal cut rank, zero when no cut remains. The measure landscape — the flat `Prop` measure beside the reified descent to the rank-zero strip that is closed — is drawn in the cut-rank figure below.

![The measure landscape of GbMDL cut elimination. A `Prop`-valued derivation admits no structural measure: all proofs of a sequent are equal, so every postulated `f : Der true Γ Δ → Nat` is constant (`derivation_measure_is_constant`), the flat line in the inset. Reifying derivations as `TDer` makes `size` and the cut rank `crk` computable; `size` strictly decreases along every rule premise, so the pair descends lexicographically to the rank-zero strip of atoms and `⊥`, where `GbMDLMulticut` eliminates the cut syntactically (`gderiv_rank_zero_cut`). The bands above rank zero are open: the rank step needs the contextual form of rule `4`, which is refuted in general (`four_context_not_invertible`), and its box instance is not proved.](../../output/figures/cutranks.png){#fig:cutranks width=92%}
**What blocks the rank step.** `Scripture.Vedic.GbMDLCutRank` proves the cumulative permutative route closed; `Scripture.Vedic.GbMDLSatVariant` rebuilds the calculus so the blocked commutations never arise; `Scripture.Vedic.GbMDLCutElim` assembles its full rule-pair case matrix ([@thm:gbmdl-cutelim]). `Scripture.Vedic.GbMDLSatStep` then pins the remaining link exactly: `SatStep` is equivalent to cut elimination itself, and the local single-formula invariant is refuted (`local_sat_preservation_false`) — so the syntactic endgame runs on the corrected subformula-closure invariant `SatCl` ([@thm:gbmdl-satcl]). The nested shapes close exactly when the sibling carries the inner subformula closure — a component that must be carried, not derived, whose c=b position is kernel-checked in both directions ([@thm:gbmdl-nested]) — and the input side is exactly single-cut admissibility for cut-free premises, its rank-zero fragment syntactic ([@thm:gbmdl-input]). The block that follows records the attack on both: passive cuts deleted, essential cuts isolated, and one class eliminated unconditionally ([@thm:gbmdl-frontier]). The pipeline figure below records the route; the cut-obstruction figure records where it stalls.

![The syntactic-cut-elimination record of GbMDL. Green, left: the kernel-checked territory — the rank-zero multicuts on both derivation types plus the saturated mirror (`sder_crk_zero`), the principal clashes of both calculi (the `mon_mon_clash` family and `smon_mon_clash`, `smon_d1_clash`, `smon_d2_clash_of_eq`, `sfour_st_clash`), the saturated route built and derivability-equivalent (`deriv_iff`, `impImp_reduce`), and the rank-step case matrix closed for all ranks (`cutElim_all`). Red, middle: the two commutation principles the cumulative rank step still needs and the kernel refutes — principal copying (`principal_copy_blocks`, `tder_strengthening_false`) and boxed-context erasure (`four_context_box_not_invertible`, `box_context_erasure_false`) — joined now by the local saturation-preservation route (`local_sat_preservation_false`) and by the nested component the parent cannot supply (`nestedL_obligation_false`). Dashed, right: the `SatStep` link — characterized exactly (`satStep_syntactic`: equivalent to cut elimination) and carried syntactically by the corrected `SatCl` invariant on the fragment, with the c=b position of the nested shapes as the kernel-checked remainder.](../../output/figures/cut_obstruction.png){#fig:cut-obstruction width=96%}

![The syntactic cut-elimination pipeline of GbMDL: the deep embedding, the reified measures, the saturated variant with its equivalence, the all-ranks case matrix, and the cut-free endgame — the `SatStep` link drawn on the state of the export: characterized and syntactic on the `SatCl` fragment; passive cuts deleted unconditionally and essential cuts isolated; and on the closed-cut class the endgame is unconditional, with the essential deep-use shape and the open cut as the kernel-checked gap.](../../output/figures/elim_pipeline.png){#fig:elim-pipeline width=96%}


**Prābhākara's and Kumārila's logics.** `Scripture.Vedic.LPr` and `Scripture.Vedic.LKu` [@vanberkel2023deontic] formalize the two later Mīmāṃsā deontic logics as deep embeddings over the bMDL core.

::: {.definition #def:lpr title="LPr⁺: Prābhākara's deontic logic"}
LPr⁺ extends S5 for a global necessity modality $U$ with dyadic obligation $O(\varphi/\theta)$ and prohibition $F(\varphi/\theta)$, governed by the six schemata AP1–AP6: monotonicity in the consequent content, the half-hen principles for both operators, congruence in the condition, and a restricted aggregation of compatible fixed duties. Its models are neighbourhood frames $\langle W, N_O, N_F\rangle$ satisfying the five conditions of the paper's Definition 2.
:::

::: {.theorem #thm:lpr-sound title="LPr⁺ is sound"}
Every theorem of LPr⁺ is valid in every LPr⁺-model (`Scripture.Vedic.LPr.soundness`); each axiom is valid on the matching frame conditions (`ap1_valid` through `ap6_valid`), and Lemma 1's formulas are derivable (`lemma1_1`, `lemma1_3`). The completeness converse is proved too — `Scripture.Vedic.LPrCompleteness.completeness` (`Valid φ → Deriv φ`): validity transports from LPr⁺ frames to LKu⁺ frames (`valid_embed`), the LKu⁺ canonical model supplies the derivation, and `deriv_erase` erases it back to an LPr⁺ derivation, the elective schemata mapping to LPr⁺ theorems.
:::

::: {.theorem #thm:lku-sound title="LKu⁺ is sound"}
Kumārila's logic LKu⁺ extends LPr⁺ with an elective operator $E(\varphi/\theta)$ and the axioms AK7–AK8 (`Scripture.Vedic.LKu.soundness`); an enjoined elective content is possible (`ak8_valid`), and the completeness converse is proved — `Scripture.Vedic.LKuCompleteness.completeness` assembles Lindenbaum's lemma, the canonical model and the truth lemma into `Valid φ → Deriv φ`.
:::

![The meta-theory proved for each Mīmāṃsā deontic calculus: bMDL, GbMDL, LPr⁺ and LKu⁺ as deep embeddings over the shared core, against soundness, completeness, cut admissibility and decidability. Filled cells are kernel-checked theorems; open cells are results recorded but not yet proved. `Scripture.Vedic.GbMDLCut` adds inner consistency, an explicit finite-model property and the EXPTIME bound; the 4/4 cut clash reduces kernel-checked (`GbMDLCutVariant.four_four_reduces`) and the contextual rule 4 is refuted outright, leaving the obligation-rule cases above rank zero.](../../output/figures/deontic.png){#fig:deontic width=92%}

## The LKu⁺ completeness path {#sec:lku-completeness}

The open half of [@thm:lku-sound] — completeness — is mechanized end to end in `Scripture.Vedic.LKuCompleteness` (issue #12 closed), and the three figures below walk the chain. First, Lindenbaum's lemma: every consistent set extends to a maximal one. The mechanization avoids Mathlib and Zorn's lemma altogether: the language is enumerated by an explicitly constructed surjection from the natural numbers (a Gödel numbering through the identity $2^a(2b+1)$, the least-number principle selecting the $k$-th valid code), and the extension decides one formula per round, keeping the consistency invariant — shown below. The same machinery now carries LPr⁺: since forgetting the elective structure turns an LKu⁺ frame into an LPr⁺ frame, validity transports toward the stronger logic, and the resulting derivation erases back (`Scripture.Vedic.LPrCompleteness.completeness`) — the converse half of [@thm:lpr-sound] closes as a corollary of the LKu⁺ chain.

![Lindenbaum's lemma by explicit enumeration: the computed surjection from natural numbers to formulas, and the two-case extension whose invariant is consistency.](../../output/figures/lindenbaum.png){#fig:lindenbaum width=92%}

Second, the canonical-frame foundations. The paper's Definition 5 places eight conditions on a frame's neighbourhood functions; for the canonical frames built from maximally consistent sets, six of the eight are kernel-checked on the full world set, plus the kernel of the aggregation condition — the status of each condition is shown below, named by the theorem that proves it. The one condition never mechanized on the full world set, `complF`, is proved directly on the generated submodel (`LKuCompleteness.classFrame_complF`, by complement exhaustion) — the only form completeness needs. The `inter` condition — the one the standard proof could not close — is kernel-checked on the full world set (`LKuInter.canonNo_inter`): its `dia`-witness is derivable from (AP1) and (AP3O), so the condition's nonemptiness premise is redundant.

![The eight frame conditions of the canonical construction, with each condition's kernel-checked theorem on the full world set and on the generated submodel, where all eight close in `LKuCompleteness`.](../../output/figures/canonical_frame.png){#fig:canonical-frame width=92%}

Third, the generated submodel. The universal modality is axiomatized as S5, so the accessibility relation is an equivalence relation — reflexive by T, symmetric by 5, transitive by 4 — and the completeness argument runs on a single equivalence class of the canonical model rather than on all maximal sets. On the class the relation is universal, which makes the global-universality semantics agree with class-universal membership, and the class-reflection lemma carries the finite-support argument through the deduction theorem, necessitation and K-distribution — shown below. The `inter` condition holds on the submodel as well (`LKuInter.classFrame_inter`), by the same derivable-witness mechanism rather than by a semantic witness: Appendix A of [@vanberkel2023deontic] asserts that all eight conditions hold for the canonical model but proves only one of them, and its vendored copy (CC BY 4.0) contains no `inter` proof. All eight conditions are now kernel-checked on the class (`LKuCompleteness.classFrame_LKuFrame`), the truth lemma is proved by induction on `φ`, and `completeness` (`Valid φ → Deriv φ`) closes the chain; nothing is assumed away, and no declaration in the path carries a `sorry`.

![The canonical model restricted to a URel-class: the world sets, the class machinery, and the completeness chain, every step of which is kernel-checked — all eight frame conditions, the truth lemma, and completeness close in `LKuCompleteness`.](../../output/figures/canonical_model.png){#fig:canonical-model width=92%}
