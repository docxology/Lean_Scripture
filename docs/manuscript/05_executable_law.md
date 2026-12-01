# Executable law and ritual (Layer 3) {#sec:law}

## Horn chapters collapse to automata

Suppose a closed legal chapter is a finite set of propositional Horn clauses over *n* atomic facts. `Scripture.Core.Logic.Horn` proves four properties of such a chapter. Each holds for every theory, not only for examples:

1. **Bounded forward chaining.** Within *n* rounds a fixpoint is reached (`close_closed`). The proof counts established facts: a round either changes nothing or adds at least one fact, and at most *n* facts exist.
2. **Closure operator.** The closure contains its input (`close_extensive`) and lies below every closed superset (`close_least`).
3. **Order independence.** Establishing *a* and then *b*, closing after each step, gives the same state as the reverse order (`close_add_comm`). The verdict depends only on the set of established facts.
4. **Finite-automaton collapse.** The chapter is a deterministic automaton (`toDFA`) whose reachable states are closed fact sets (`toDFA_run_closed`), so at most 2ⁿ states matter.

These are the formal content of the claim that closed fiqh chapters collapse to finite-state machines under Horn theories [@abdelwahab2026alghasali]. Here the claim is proved for all finite Horn theories at once.

## Fiqh

The **validity of prayer** is a Horn chapter. The four acts of *wuḍūʾ* named in Q 5:6 (washing the face, washing the arms to the elbows, wiping the head, washing the feet) yield *wuḍūʾ*. *Wuḍūʾ*, the *qibla*, the entry of the prayer time, covering of the *ʿawra* and intention yield validity. Dropping the wiping of the head makes the prayer invalid (`invalid_without_wiping_head`). Facts presented in any order are accepted by the derived automaton.

The **ritual-purity automaton** has three states: *ṭāhir*, minor impurity and *janāba*. Whether *ghusl* also lifts minor impurity is a madhhab parameter, and it is load-bearing (`ghusl_alone_depends_on_madhhab`). The invariant `wudu_never_lifts_janaba` holds by induction over all event sequences: after a major nullifier, *wuḍūʾ* alone never permits prayer.

***Al-sabr wa al-taqsīm*** (probing and division) [@hallaq1997history] enumerates candidate ratios legis and eliminates every candidate that is not present exactly in the prohibited cases. With the classical case base and the majority view on intoxicating date-wine, only intoxication survives (`illa_is_intoxication`). With only grape wine and water on record, grape-origin survives alongside intoxication (`underdetermined_with_two_cases`). The inference is only as strong as its case base, and the theorem says so.

## Levitical purity as a guarded state monad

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

## Argumentation: loops and time stamps

Dung's abstract argumentation frameworks [@dung1995acceptability] are encoded over `Fin n`, with Boolean checkers proved sound and complete for stable extensions. The central theorem (`acyclic_unique_stable`) is stated for a **rank-certified** framework, one in which every attack goes from lower to higher rank. Such a framework has **exactly one** stable extension, computed by a fuel-indexed labelling whose value is independent of the fuel. Uniqueness is proved by strong induction on rank.

For Talmudic disputes [@abraham2011loops; @abraham2014handling]:

- an **odd loop** (three positions in a cycle) has *no* stable resolution (`oddLoop_no_stable`), by exhaustive enumeration;
- an **even loop** (mutual invalidation) has exactly the two one-sided resolutions (`evenLoop_two_stable`);
- **temporal stamping** under *hilkheta ke-vatrai* ("the law follows the later authorities") keeps only attacks by a later authority on an earlier one. Every stamped dispute is rank-certified by reverse time and therefore has a unique ruling (`stamped_unique`).

Rabbinic uncertainty is handled by rules, not probabilities [@gabbay2011uncertainty]. A doubt in a Torah-level matter is resolved stringently: an action is permitted only if every possible state permits it (`deoraita_conservative`). A doubt in a rabbinic matter is resolved leniently. A Torah-level permission implies the rabbinic one whenever some state is possible (`deoraita_implies_derabbanan`). In monetary law, majority never dislodges possession (`monetary_ignores_rov`).

## Mīmāṃsā deontics and the *śyena*

The Veda enjoins the *śyena* rite on one who desires to harm an enemy, and it also commands *na hiṃsyāt sarvā bhūtāni*: harm no living being. In Standard Deontic Logic with factual detachment, the two commands are jointly **inconsistent** on every serial frame (`sdl_syena_collapse`, a direct consequence of axiom D).

Following the Mīmāṃsā analysis [@ciabattoni2015mimamsa; @vanberkel2023deontic], we use preference-based dyadic obligation [@hansson1969deontic]. O(A/B) holds when every best B-world is an A-world. On finite ranked models the following hold:

- best worlds exist (`best_exists`), and D holds for each condition (`obl_D`);
- the two commands are jointly satisfiable, and there is no obligation of the absurd (`syena_consistent`);
- the conditioned obligation does not detach (`no_factual_detachment`);
- the performer's world violates the standing prohibition (`syena_performer_violates`), which is the Mīmāṃsā verdict that the performer incurs fault;
- abstention is a *better-not* configuration for the rite (`syena_better_not`; cf. @ciabattoni2025betternot).

Specificity separates the *śyena* from the *agnīṣomīya* animal sacrifice. A *duty* (*nitya*) restricts a general prohibition within its own domain, but an optional, desire-based rite (*kāmya*) does not. The kernel checks both verdicts (`agnisomiya_no_violation`, `syena_violation`). This module is a semantic reconstruction in the spirit of the cited sequent calculi, not a port of them.
