# Executable law and ritual (Layer 3) {#sec:law}

## Horn-clause legal chapters collapse to finite automata

Suppose a closed legal chapter is a finite set of propositional Horn clauses over *n* atomic facts. `Scripture.Core.Logic.Horn` proves four properties of such a chapter. Each holds for every theory, not only for examples:

1. **Bounded forward chaining.** Within *n* rounds a fixpoint is reached (`close_closed`). The proof counts established facts: a round either changes nothing or adds at least one fact, and at most *n* facts exist.
2. **Closure operator.** The closure contains its input (`close_extensive`) and lies below every closed superset (`close_least`).
3. **Order independence.** Establishing *a* and then *b*, closing after each step, gives the same state as the reverse order (`close_add_comm`). The verdict depends only on the set of established facts.
4. **Finite-automaton collapse.** The chapter is a deterministic automaton (`toDFA`) whose reachable states are closed fact sets (`toDFA_run_closed`), so at most 2ⁿ states matter.

These are the formal content of the claim that closed fiqh chapters collapse to finite-state machines under Horn theories [@abdelwahab2026alghasali]. Here the claim is proved for all finite Horn theories at once.

## Fiqh: the validity of prayer and elimination of candidate causes

The **validity of prayer** is a Horn chapter. The four acts of *wuḍūʾ* named in Q 5:6 (washing the face, washing the arms to the elbows, wiping the head, washing the feet) yield *wuḍūʾ*. *Wuḍūʾ*, the *qibla*, the entry of the prayer time, covering of the *ʿawra* and intention yield validity. Dropping the wiping of the head makes the prayer invalid (`invalid_without_wiping_head`). Facts presented in any order are accepted by the derived automaton.

The **ritual-purity automaton** has three states: *ṭāhir*, minor impurity and *janāba*. Whether *ghusl* also lifts minor impurity is a madhhab parameter, and it is load-bearing (`ghusl_alone_depends_on_madhhab`). The invariant `wudu_never_lifts_janaba` holds by induction over all event sequences: after a major nullifier, *wuḍūʾ* alone never permits prayer.

***Al-sabr wa al-taqsīm*** (probing and division) [@hallaq1997history] enumerates candidate ratios legis and eliminates every candidate that is not present exactly in the prohibited cases. With the classical case base and the majority view on intoxicating date-wine, only intoxication survives (`illa_is_intoxication`). With only grape wine and water on record, grape-origin survives alongside intoxication (`underdetermined_with_two_cases`). The inference is only as strong as its case base, and the theorem says so.

## Levitical purity as a guarded state monad with proof-carrying access

`LeviticalM` is a state monad over a sanctuary state, with transitions for:

- carcass contact, unclean until evening (Lev 11:24);
- childbirth, 7 and 40 days for a son and 14 and 80 for a daughter (Lev 12);
- corpse contact, with sprinklings on the third and seventh days (Num 19);
- exclusion from the camp (Num 12:14).

Access is guarded by **proof arguments**. Entering the holy of holies requires proofs of purity, of the high-priestly role and that the date is the tenth of the seventh month (Lev 16), so an unauthorized entry is an ill-typed term. Incense fire must come from the altar, and Nadab and Abihu's "strange fire" (Lev 10:1) is *unrepresentable* (`strange_fire_untypable`). The following regressions are checked by `decide`:

- Miriam is outside the camp on day 6 and readmissible on day 7;
- a carcass defiles until evening;
- without the third-day sprinkling there is no cleanness on the seventh day (Num 19:12);
- the bar for a daughter is twice that for a son.

## Talmudic argumentation: odd loops, time stamps and CF2

Dung's abstract argumentation frameworks [@dung1995acceptability] are encoded over `Fin n`, with Boolean checkers proved sound and complete for stable extensions. The central theorem (`acyclic_unique_stable`) is stated for a **rank-certified** framework, one in which every attack goes from lower to higher rank. Such a framework has **exactly one** stable extension, computed by a fuel-indexed labelling whose value is independent of the fuel. Uniqueness is proved by strong induction on rank.

For Talmudic disputes [@abraham2011loops; @abraham2014handling]:

- an **odd loop** (three positions in a cycle) has *no* stable resolution (`oddLoop_no_stable`), by exhaustive enumeration;
- an **even loop** (mutual invalidation) has exactly the two one-sided resolutions (`evenLoop_two_stable`);
- **temporal stamping** under *hilkheta ke-vatrai* ("the law follows the later authorities") keeps only attacks by a later authority on an earlier one. Every stamped dispute is rank-certified by reverse time and therefore has a unique ruling (`stamped_unique`).

Stable semantics leaves an odd loop with no resolution at all, which misdescribes a *sugya* that leaves a circular dispute open. The SCC-recursive semantics CF2 [@baroni2005scc] treats odd and even loops alike. On a single strongly connected component its extensions are the maximal conflict-free sets. Otherwise it recurses component by component, each restricted to the arguments that the choice made upstream leaves unattacked. `Scripture.Core.Logic.CF2` implements it over bitmasks with explicit fuel, so the kernel can enumerate:

- the odd loop has exactly three CF2 extensions, one per position, where stable semantics has none (`oddLoop_cf2`);
- the even loop keeps its two resolutions, and an acyclic chain its single grounded one (`evenLoop_cf2`, `chain_cf2`);
- over **all 512** attack relations on three arguments, self-attacks included, CF2 is never empty and contains every stable extension (`census_three`, decided by the kernel).

Rabbinic uncertainty is handled by rules, not probabilities [@gabbay2011uncertainty]. A doubt in a Torah-level matter is resolved stringently: an action is permitted only if every possible state permits it (`deoraita_conservative`). A doubt in a rabbinic matter is resolved leniently. A Torah-level permission implies the rabbinic one whenever some state is possible (`deoraita_implies_derabbanan`). In monetary law, majority never dislodges possession (`monetary_ignores_rov`).

## Kinyan: modes of acquisition, with the dispute located exactly

Mishnah Kiddushin 1:3–5 lists the acts that transfer ownership. Land and a Canaanite slave pass by money, deed or possession. Movables pass by pulling. A large animal passes by handing over. For a small animal the text records a dispute: R. Meir and R. Eliezer require lifting, and the Sages accept pulling. `Scripture.Talmudic.Kinyan` encodes only what the text lists, as a decidable `acquires : Opinion → Asset → Mode → Bool`, and proves one theorem per clause against the Hebrew and English of the Sefaria export.

- **The dispute is exactly where the text puts it.** Over all inputs, the two opinions differ precisely on a small animal by pulling or by lifting (`dispute_literal`). Sefaria's English renders the Sages as "by pulling *also*", while the Hebrew names only pulling. The reading is therefore a parameter, and under the inclusive reading the disagreement shrinks to the pulling cell alone (`dispute_inclusive`).
- **Specificity is non-monotonic.** Animals are movables, so the general rule of 1:5 ("only by pulling") and the animal rules of 1:4 overlap. The specific rules win, and refining "movable" to "animal" retracts conclusions (`specificity_defeats_general`).
- ***Agav* is monotone in the bundle.** Movables pass together with land acquired by money, deed or possession in the same act, never without land and never the other way round (`agav_requires_land`). Adding items to a deal never undoes an acquisition (`acquiredIn_mono`, a general proof).

## Mīmāṃsā deontics: the *śyena*, bMDL and a decidable sequent calculus

The Veda enjoins the *śyena* rite on one who desires to harm an enemy, and it also commands *na hiṃsyāt sarvā bhūtāni*: harm no living being. In Standard Deontic Logic with factual detachment, the two commands are jointly **inconsistent** on every serial frame (`sdl_syena_collapse`, a direct consequence of axiom D).

Following the Mīmāṃsā analysis [@ciabattoni2015mimamsa; @vanberkel2023deontic], we use preference-based dyadic obligation [@hansson1969deontic]. O(A/B) holds when every best B-world is an A-world. On finite ranked models the following hold:

- best worlds exist (`best_exists`), and D holds for each condition (`obl_D`);
- the two commands are jointly satisfiable, and there is no obligation of the absurd (`syena_consistent`);
- the conditioned obligation does not detach (`no_factual_detachment`);
- the performer's world violates the standing prohibition (`syena_performer_violates`), which is the Mīmāṃsā verdict that the performer incurs fault;
- abstention is a *better-not* configuration for the rite (`syena_better_not`; cf. @ciabattoni2025betternot).

Specificity separates the *śyena* from the *agnīṣomīya* animal sacrifice. A *duty* (*nitya*) restricts a general prohibition within its own domain, but an optional, desire-based rite (*kāmya*) does not. The kernel checks both verdicts (`agnisomiya_no_violation`, `syena_violation`). This module is a semantic reconstruction in the spirit of the cited calculi, not a port of them.

**bMDL as a deep embedding.** `Scripture.Vedic.BMDL` ports the logic itself. Basic Mīmāṃsā deontic logic extends S4 with a dyadic $O(\varphi/\theta)$ and three schemata drawn from Mīmāṃsā hermeneutics [@ciabattoni2015mimamsa]:

1. $(\Box(\varphi \to \psi) \wedge O(\varphi/\theta)) \to O(\psi/\theta)$, closure under necessary consequence;
2. $\Box(\psi \to \neg\varphi) \to \neg(O(\varphi/\theta) \wedge O(\psi/\theta))$, the "half-hen" principle that incompatible acts are not both enjoined under one condition;
3. $(\Box(\psi \leftrightarrow \theta) \wedge O(\varphi/\psi)) \to O(\varphi/\theta)$, substitution of necessarily equivalent conditions.

Formulas are a deep embedding. Models are the paper's m-frames, an S4 relation with a neighbourhood function satisfying five conditions, over `Fin n`. The Hilbert system is proved sound for every finite m-model (`soundness`), and the D-form $\neg O(\bot/\theta)$ is derived syntactically from axiom (2) (`deriv_D`). Kernel-checked deciders for the m-frame conditions, for tautologies and for validity in a finite model are each proved correct. On the *śyena*, $O(\neg\mathit{harm}/\top)$, $O(\mathit{\acute{s}yena}/\mathit{desire})$ and $\Box(\mathit{\acute{s}yena} \to \mathit{harm})$ are refuted by an actual bMDL derivation once the desire is necessary (`syena_conflict`). Without $\Box\mathit{desire}$, a two-world m-model satisfies all three, so bMDL does not refute them (`syena_consistent`), and the prohibition does not strengthen to the desire condition (`no_strengthening`). The formula set is our encoding of the case.

**The sequent calculus GbMDL.** `Scripture.Vedic.GbMDL` adds the paper's cut-free sequent calculus: the G3 propositional rules and the rules 4, T, Mon, D₁ and D₂, with sequents read as sets, so weakening and contraction are admissible. Every rule, cut included, is sound for finite m-models. Completeness of the *cut-free* calculus is proved with a canonical countermodel whose worlds are the saturated underivable sequents over the subformulas. Its neighbourhood function satisfies the five m-frame conditions precisely because Mon, D₁ and D₂ do not apply. Three consequences follow:

- cut is admissible (`cut_admissible`), proved semantically rather than by syntactic cut elimination;
- every Hilbert theorem has a cut-free derivation (`hilbert_embedding`);
- a non-theorem fails in a model with at most $4^n$ worlds for $n$ subformulas (`fmp`).

A saturation procedure over those finitely many sequents is proved sound and complete (`dec_iff`), so derivability and validity are decidable, and the kernel runs it on axioms T and 4 and on $\neg O(\bot/p)$. The translation from sequents back to the Hilbert system and the paper's EXPTIME bound are not mechanized. The later logics LPr and LKu [@vanberkel2023deontic] are not formalized, because their axioms could not be read from the build environment.
