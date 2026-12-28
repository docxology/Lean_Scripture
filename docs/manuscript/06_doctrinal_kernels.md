# Non-classical logics and doctrinal kernels (Layer 4) {#sec:doctrine}

Layer 4 is permanently fragmentary by design. Every result either states its premises as explicit arguments (structures of axioms, frame conditions, model parameters) or depends on one of exactly two ledger entries (see *Verification and cognitive security*).

## Ontological arguments with every premise in the type

We use a shallow embedding of higher-order modal logic in the style of Benzmüller and Woltzenlogel Paleo [@benzmuller2013afp; @benzmuller2014ecai]:

- propositions are world predicates;
- properties are `D → W → Prop` over a constant domain;
- positivity is an intensional property of properties;
- the accessibility relation `R` is an explicit argument of every theorem.

Scott's axioms form a structure, `ScottAxioms R P`, taken as a hypothesis, so the premise set Γ is part of every statement [@sobel2004logic].

::: {.theorem #thm:scott title="Scott's argument in KB, with its collapse"}
For every accessibility relation $R$ that is symmetric and every positivity $P$ satisfying Scott's axioms: $\Box\exists x\,G(x)$ holds at every world (`scott_T3`), and so does $p \to \Box p$ for every proposition $p$ (`scott_modal_collapse`). The axioms have a model (`scott_consistent`).
:::

::: {.theorem #thm:anderson title="Anderson's emendation in KTB"}
For every reflexive and symmetric $R$ and every positivity satisfying Anderson's axioms, $\Box\exists x\,G(x)$ holds (`anderson_T3`); and there is a two-world model of all of them in which some proposition is true but not necessary (`anderson_avoids_collapse`).
:::

| Result | Frame condition | Declaration |
|---|---|---|
| Positive properties are possibly exemplified | none | `scott_T1` |
| Godlikeness is an essence of any Godlike being | none | `scott_T2` |
| Necessary existence $\Box\exists x\, G(x)$ | symmetry (KB) | `scott_T3` |
| Modal collapse: $p \to \Box p$ for every $p$ | symmetry (KB) | `scott_modal_collapse` |
| The axioms have a model | — | `scott_consistent` |
| Anderson: necessary existence | reflexive + symmetric (KTB) | `anderson_T3` |
| Anderson: a model with contingency | two-world universal frame | `anderson_avoids_collapse` |

: Ontological arguments with explicit frames.

The first two KB rows reproduce, in Lean 4, the Isabelle/HOL finding that S5 is not needed [@benzmuller2014ecai], and they agree with @benzmuller2026lean. They also confirm Sobel's objection: on the same frames Scott's premises remove all contingency. Anderson's emendation [@anderson1990emendations] keeps necessary existence on KTB frames. We construct a two-world model of all his axioms in which a contingent proposition is true but not necessary. That model is the precise sense in which the emendation "leaves room for free will". `Scripture.Biblical.Theology.Ontological` restates these results as the doctrinal claims they are usually taken to support, with the premises left visible.

**Gödel's original axioms are inconsistent.** Gödel's 1970 notes define an essence of $x$ without the conjunct that $x$ has it. The empty property is then vacuously an essence of everything (`empty_is_original_essence`), and necessary existence of a Godlike being would require something to have the empty property. Benzmüller and Woltzenlogel Paleo found this inconsistency with the prover LEO-II [@benzmuller2016ijcai].

::: {.theorem #thm:godel-original title="Gödel's original axioms are inconsistent"}
In every model of higher-order modal logic, on any accessibility relation whatever, axioms A1, A2, A3 and A5 with Gödel's original definition of essence yield `False` at every world (`godel_original_inconsistent`). The proof is constructive, uses no axioms at all, and derives the one structural fact it needs, that no world is a dead end (`no_dead_end`).
:::

So the argument fails already in K. Scott's corrected essence never admits the empty property (`empty_not_scott_essence`), and his axioms have a model ([@thm:scott]); Gödel's original axioms are satisfied only by the model with no worlds.

**The {{notes.modules}}-theory dataset with its premises made explicit.** @benzmuller2026lean renders in Lean 4 the {{notes.modules}} theories of the AFP entry *Notes on Gödel's Ontological Argument*: Gödel's 1970 axioms, Scott's and Anderson's variants, S5, S4 and K bases, possibilist and actualist quantifiers, and the "no evil" corollaries, with {{notes.theorems}} theorems. Every premise there is a Lean `axiom`, {{notes.axioms}} in all, which our Gate 2–3 would reject. `scripts/notes_port_check.py` ports the dataset mechanically into `Scripture.Biblical.Theology.Notes`. A signature constant (worlds, entities, accessibility, positivity) becomes a class held as a section variable. Each of the {{notes.premise_classes}} premises becomes a `Prop` class. A theorem takes a premise class as an instance binder exactly when the original theorem's `#print axioms` lists it. The {{notes.statements_only}} statements the original leaves to a countermodel or open become type-checked statements without proofs. Proofs are copied verbatim, the kernel accepts all {{notes.theorems}} with no axiom beyond Lean's three, and the authors' own {{notes.parse_examples}} parse-agreement checks pass against the port. The gain is that Γ now sits in each theorem's type, where the gate can read it. The inconsistency of Gödel's 1970 axioms carries no frame condition, so it holds in K, which agrees with `GodelOriginal`. Scott's necessary existence and modal collapse name symmetry as their only frame premise. In the S4 variant, $\Diamond\exists G \to \Box\exists G$ needs reflexivity and one axiom. CI regenerates the port from the vendored sources and requires byte equality.

## Anselm, Aquinas and the kalām: what each premise does

`Scripture.Biblical.Theology.Anselm` reconstructs *Proslogion* II in the free logic with definite descriptions of @oppenheimer2011simplification, with the semantics of the description stated explicitly: "that than which none greater can be conceived" denotes only if exactly one thing fits, and an atomic formula with an empty description is false.

::: {.theorem #thm:anselm title="One premise suffices"}
The premise "if that than which none greater can be conceived does not exist, then something greater than it is conceivable" alone implies that it exists (`exists_from_P2_alone`). It does so by forcing the description to denote (`P2_implies_denotes`), which already contains the claims that such a thing is conceivable and that it is unique (`P2_implies_P1`).
:::

::: {.proposition #prop:anselm-other title="The other premises do not carry the conclusion"}
The premises that such a thing is conceivable and that it is unique, without the one above, have a one-object model in which the description denotes a non-existent (`P1_P3_without_P2`); read *de re* ("every non-existent such thing has a greater conceivable thing"), the premise above holds in a model with nothing conceivable and yields neither denotation nor existence (`P2_de_re_insufficient`). All three premises together have a model (`premises_consistent`).
:::

The computationally discovered simplification is therefore a theorem about the description's semantics, which is where the argument's whole weight rests.

`Scripture.Biblical.Theology.FirstWay` states Aquinas's First Way over an arbitrary domain, with its premises as hypotheses.

::: {.theorem #thm:first-way title="An unmoved mover"}
If something is moved and the relation "moves" is well-founded, then there is an unmoved mover at the head of the chain of every moved thing (`first_mover_of`, `first_mover`). Read as "causes to begin to exist", the same theorem is al-Ghazālī's kalām argument for an uncaused cause (`kalam_first_cause`).
:::

::: {.proposition #prop:first-way-premises title="What each premise of the First Way does"}
(i) Well-foundedness already implies that nothing moves itself, so "whatever is moved is moved by another" is a consequence, not an independent premise (`regress_gives_other`). (ii) The no-regress premise is indispensable: on the natural numbers with each number moved by its successor, every other premise holds and there is no unmoved mover (`regress_indispensable`). (iii) The premises do not give one first mover: a finite well-founded model has two (`not_unique`).
:::

The identification "and this everyone understands to be God" thus needs a uniqueness premise that the argument as stated does not supply.

## Four truth values, a fifth, and the emptiness of emptiness

::: {.definition #def:fde title="First-degree entailment"}
Belnap–Dunn values are pairs (told true, told false) [@belnap1977useful; @dunn1976intuitive]. Negation swaps the pair, conjunction and disjunction act componentwise, and $t$ and $b$ are designated; $\Gamma \models \varphi$ when every valuation designating all of $\Gamma$ designates $\varphi$.
:::

::: {.proposition #prop:fde title="What FDE gives up"}
Explosion, excluded middle and disjunctive syllogism fail; modus tollens for the material conditional fails (countermodel $p = t$, $q = b$); double negation, addition and simplification hold (`explosion_fails` and companions). Strong Kleene K3 is the non-glut sub-matrix and LP the non-gap sub-matrix, each closed under all connectives (`k3_submatrix`, `lp_submatrix`).
:::

**The fifth value.** Priest adds an *ineffable* value *e* that is infectious: any compound with an *e* component takes the value *e* [@priest2010catuskoti]. The design brief claimed that this value "maps onto an existing corner".

::: {.theorem #thm:fifth-value title="The fifth value changes the logic"}
The ineffable value $e$, like $n$, is undesignated (`e_like_n_at_designation`), which is also the content of the corresponding theorem in @ariake2026buddhist. But addition $p \models p \lor q$ holds in FDE and fails in FDEₑ (`fifth_value_changes_logic`), while FDEₑ is conservative over FDE on valuations free of $e$ (`eval5_embeds`).
:::

So the brief's claim holds **only at the designation level**.

**Modal emptiness.** The four corners of the tetralemma (*is*, *is not*, *both*, *neither*) are exactly the four values (`koti_bijective`). Following the modal reading of Madhyamaka rejection of all four corners [@garfield1995fundamental; @chapman2026modal]:

::: {.definition #def:emptiness title="Emptiness"}
A thesis $\varphi$ is *empty* at a world when no corner holds of it necessarily:

\begin{equation}
\label{eq:emptiness}
T(\varphi) \;\triangleq\; \neg\Box(v\varphi{=}t)\wedge\neg\Box(v\varphi{=}f)\wedge\neg\Box(v\varphi{=}b)\wedge\neg\Box(v\varphi{=}n).
\end{equation}

Emptiness is internalized as an object-language operator *śūnya*, so it can be iterated.
:::

::: {.proposition #prop:sunya title="The emptiness of emptiness"}
On a five-world model, emptiness varies across worlds (`sunya_varies`); $T(T(\varphi))$ is satisfiable (`sunya_sunya_consistent`); and an empty thesis coexists with an undesignated one, so emptiness does not explode (`empty_not_explosive`).
:::

Modus tollens fails in object-level FDE, but it holds for reasoning *about* emptiness, because that reasoning takes place in Lean's classical metalanguage (`meta_modus_tollens`). This is the formal sense in which a modal catuṣkoṭi "keeps modus tollens".

## Dependent origination: cessation, conditionality and where linearity is used

`Scripture.Buddhist.Paticcasamuppada` formalizes the twelve links (*nidāna*) from ignorance to ageing-and-death and the specific-conditionality formula of Udāna 1.1–1.3: *imasmiṃ sati idaṃ hoti … imassa nirodhā idaṃ nirujjhati*, "when this is, that is … from the cessation of this, that ceases".

::: {.proposition #prop:asati title="The cessation clause is contraposition"}
For every family of links, the *asati* clause ("when this is not, that is not") is exactly the contrapositive of dependence ("that requires this") (`asati_iff_requires`).
:::

::: {.theorem #thm:cessation title="Cessation propagates forward"}
If each link requires its condition, the cessation of any link stops every later link (`cessation_forward`); in particular, with the cessation of ignorance, ageing-and-death ceases (`avijja_nirodha`). On a linear chain, the formula holding on every edge is equivalent to global arising together with global cessation (`idappaccayata_iff`).
:::

::: {.proposition #prop:conjunctive title="Where linearity is used"}
On an arbitrary conditionality graph, cessation propagates along every path whenever each result requires all of its conditions (`requires_reach`); it fails as soon as a result can arise from either of two conditions (`disjunctive_branch`).
:::

The doctrine's linear, or conjunctive, reading of *paccaya* is therefore a premise, and the kernel shows exactly where it is used.

## Sevenfold predication is not truth-functional

::: {.definition #def:bhanga title="Bhaṅga"}
Each standpoint (*naya*) assigns *true*, *false* or *non-assertible* (*avaktavya*). The *bhaṅga* of a proposition over a non-empty family of standpoints is the set of values it attains [@ganeri2002jaina; @priest2008jaina; @schang2013onevalued; @matilal1981jainism].
:::

::: {.proposition #prop:seven title="Seven predications"}
There are exactly $2^3 - 1 = 7$ *bhaṅga*s (`seven`), and all seven are realized (`bhanga_surjective`).
:::

::: {.theorem #thm:not-compositional title="Sevenfold predication is not truth-functional"}
There are two pairs of propositions with the same component *bhaṅga*s, both *asti-nāsti*, whose conjunctions have different *bhaṅga*s, *asti-nāsti* and *nāsti* (`not_compositional`).
:::

A seven-valued truth table therefore cannot replace the standpoint semantics: compounds must be evaluated standpoint by standpoint. *Syāt* is a possibility operator indexed by standpoints. It is not "anything goes": a proposition false from every standpoint is not "arguably true", and no standpoint is inconsistent (`syat_nontrivial`). The textbook pot argument evaluates three perspectives: the pot's own substance, place, time and form; another's; and both together. It yields the seventh *bhaṅga* (`pot_all_three`).

## Standpoint-indexed connectives: when the conjuncts' bhaṅgas suffice

`Scripture.Jain.Nayavada` resolves the non-compositionality of [@thm:not-compositional] by moving the connectives from *bhaṅga*s to standpoints: negation, conjunction and disjunction act *naya* by *naya*.

::: {.definition #def:joint title="Joint pattern"}
For propositions $p$ and $q$ evaluated over a family of standpoints, the *joint pattern* is the set of value pairs $(p(s), q(s))$ that occur at some standpoint $s$; the component *bhaṅga*s are its two projections (`bhanga_eq_marg₁`, `bhanga_eq_marg₂`).
:::

::: {.theorem #thm:joint title="Compounds are functions of the joint pattern"}
For every binary connective applied standpoint by standpoint, the *bhaṅga* of the compound is a function of the joint pattern (`compound_of_joint`), and negation is compositional on *bhaṅga*s, swapping true and false (`neg_compositional`). The two-standpoint families of [@thm:not-compositional] have equal projections and different joint patterns (`projection_forgets`).
:::

::: {.theorem #thm:determined title="When the conjuncts suffice"}
Over all 49 pairs of component *bhaṅga*s and all 511 non-empty joint patterns, the *bhaṅga* of a conjunction, and likewise of a disjunction, is determined by the components if and only if one component is single-valued (*asti*, *nāsti* or *avaktavya*) or the pair is {*asti-avaktavya*, *nāsti-avaktavya*}: 35 of the 49 pairs (`conj_determined_iff`, `disj_determined_iff`, `conj_determined_count`). The table holds for every family of standpoints (`determined_sound`), and every joint pattern is realized, so it is exact (`joint_realize`).
:::

An *asti* conjunct is neutral and a *nāsti* conjunct absorbing, for every family (`conj_asti_left`, `conj_nasti_left`).

## Navya-Nyāya outside `Prop`, and across a cubical bridge

Lean's `Prop` is proof-irrelevant: all proofs of a proposition are definitionally equal, so all identity proofs coincide (`uip`). For Navya-Nyāya, *how* two things are related is part of the content [@ingalls1951materials; @matilal1968negation]. Panday and Ghosh therefore move to cubical type theory [@panday2026cubical; @cohen2018cubical]. Inside Lean we keep intensional structure in `Type`:

::: {.proposition #prop:uip title="Prop collapses routes; Type keeps them"}
All proofs of an equality in `Prop` coincide (`uip`), so `Prop`-level reachability through different relations cannot be distinguished (`prop_routes_collapse`), while `Type`-valued relational paths through different relations are different objects (`routes_distinct`).
:::

- **Coextension without identity.** Cowness (*gotva*) and possessing a dewlap and the rest (*sāsnādimattva*) agree on the whole domain but are different properties (`coextension_without_identity`).
- **Delimited absence.** On ground that holds a red pot, "no pot *qua* pot" is false and "no pot *qua* blue pot" is true (`delimitor_matters`). The relation matters too: the pot is present by contact, not by inherence (`relation_matters`).
- **Double absence.** The absence of an absence holds exactly where its counterpositive holds (`double_absence`). A normalization that cancels paired absences preserves truth at every locus (`norm_sound`).
- **Inference.** Pervasion plus the reason's presence in the subject yields the conclusion (`anumana_valid`).

::: {.proposition #prop:vyapti title="Pervasion"}
Pervasion is asymmetric, as the red-hot iron ball shows (`vyapti_asymmetric`); a reason deviates exactly when pervasion fails (`savyabhicara_iff_not_vyapti`); and for a universally present property such as knowability, negative concomitance holds vacuously for every reason, so it cannot establish anything (`kevalanvayi_vyatireka_vacuous`).
:::

**A cubical bridge.** `Type` blocks the collapse but is not univalent, so an equivalence of two encodings is still not an equality. The `agda/` tree restates the Navya-Nyāya modules in Cubical Agda (Agda 2.8.0 with the cubical library at tag v0.9, every module under `--cubical --safe`, no postulates) and proves what Lean cannot state:

- Gaṅgeśa's definition of pervasion (*sādhyābhāvavad-avṛttitvam*) and the direct definition are equal *types*, so the smoke–fire pervasion carries over by transport (`vyapti≡gangesa`);
- one inference situation, encoded once over the Lean locus type and once as a two-bit row table, is a single point of the type of situations, and its pervasion results move across without re-proof (`situationPath`);
- two layouts of a qualified cognition (qualificand, qualifier, limitor, relation) are one type, and their truth conditions are one function along that path (`cognitionPath`, `truthPath`);
- the mutual-absence frame on pot and cloth is identical with itself in two provably different ways, trivially and by exchanging the relata, so frames do not form a set while the relata do (`¬isSetRelFrame`).

The last item is identity of structure without h-set collapse, the point that Lean's UIP excludes. A separate CI workflow checks the tree with the pinned binary and library.

**Porting the signature theorems.** `agda/PandayGhosh/` ports the fifteen numbered theorems of @panday2026cubical, written from their statements alone (the paper is CC BY-NC-ND). Two hold as stated: compositionality by transport, and the collapse of depth-two relations under UIP, which CCHM avoids because its universe is not a set. Two hold under a reading the paper leaves implicit: categorial soundness needs category tags, and coextension without identity needs an anugama that carries data. Six fail as stated under the closest well-formed reading, and each has a kernel-checked counterexample and a corrected version:

- coextensive delimitors yield equal relation types (Theorem 6.1);
- double absence of `Bool` is not `Bool`, because the interval's definitional involution acts on paths, not on absence (Theorem 7.1);
- distinct pratiyogins can have equal absences unless the absence records what is absent (Theorem 7.2);
- "kevalānvayī implies anvaya-vyatirekī" is inhabited whenever the former is empty (Theorem 8.1);
- surjective exhaustion does not make paryāpti unique up to permutation (Theorem 11.1);
- distinction preservation fails for the bare encoding (Theorem 14.4).

The port also shows that the paper's NoUpādhi condition follows from the pervasion, and that its similarity type is uninhabitable under univalence. The paper's soundness, faithfulness and decidability theorems refer to semantics or proof systems it does not define, so they are not ported. These findings concern the statements as written. They do not touch the project of reading Navya-Nyāya in cubical type theory, which the corrected versions carry out.

## Dignāga's wheel of reasons: two valid cells out of nine

`Scripture.Buddhist.Hetucakra` formalizes Dignāga's wheel of reasons. A reason is classified by whether it is present in all, some or none of the similar instances (*sapakṣa*) and of the dissimilar instances (*vipakṣa*).

::: {.theorem #thm:hetucakra title="The wheel of reasons"}
Of the nine cells of the wheel, exactly {{dom.hetucakra.valid}} are valid, {{dom.hetucakra.contradictory}} contradictory and {{dom.hetucakra.inconclusive}} inconclusive (`wheel_counts`), and every cell is realized by some finite inference.
:::

A semantics over finite inferences explains the wheel.

::: {.proposition #prop:trairupya title="Valid and contradictory reasons"}
Over the known loci of a finite inference, a reason is valid exactly when it co-occurs with the property to be proved somewhere and every locus bearing the reason bears the property, the *anvaya* and *vyatireka* of the triple mark (`valid_iff`); it is contradictory exactly when it is pervaded by the property's absence (`contradictory_iff`).
:::

The textbook reasons about sound (produced, effort-born, knowable, audible) land in their traditional cells, and on the loci of the Navya-Nyāya module smoke proves fire while fire does not prove smoke (`agrees_with_vyapti`), in agreement with [@prop:vyapti].

![Dignāga's nine cells by verdict: presence of the reason in the similar and in the dissimilar instances, each cell marked valid, contradictory or inconclusive.](../../output/figures/hetucakra.png){#fig:hetucakra width=70%}

## Mohist *móu*: when parallel inference holds, and when it fails

The *Xiǎoqǔ* (*Mozi* 45) contrasts two inferences [@graham1978later]:

- "a white horse is a horse; riding a white horse is riding a horse" (*shì ér rán*, valid);
- "a robber is a person … killing a robber is not killing a person" (*shì ér bù rán*, invalid).

Following @liu2011ancient and @sun2020mou, validity tracks the monotonicity of the verb context:

- riding is existential and therefore upward monotone (`ride_monotone`), so the parallel inference goes through (`mou_valid_upward`);
- *shā rén* ("killing people"), read as the lexicalized, norm-laden category of homicide, is not monotone. Executing a robber was lawful, so it is not homicide, and the parallel inference fails (`robber_case`, `killLex_not_plain`);
- *zhōu* (comprehensiveness) appears as polarity. Loving people requires loving all of them and is antitone (`love_antitone`), while riding horses requires riding only some.

## The Daxue's eight steps and the rectification of names

`Scripture.Chinese.Daxue` takes the logical form of two Confucian chains, whose texts are in the committed `daxue` and `lunyu` shards. The *Daxue* states its eight steps twice: regressively, whoever would bring peace to the world must first order the state, and so on down to the investigation of things; progressively, things investigated, then knowledge extended, and so on up to the world at peace.

::: {.theorem #thm:daxue title="Both chains are needed"}
For chains of any length, the regressive form makes every step require the root, so a root in disorder leaves no branch in order (`regressive_reach`, `root_disorder`), and the progressive form makes the root suffice for every branch (`progressive_reach`). Together they make all steps pairwise equivalent (`both_equiv`, `daxue_equiv`), and neither does alone: a model with only the investigation of things achieved satisfies the regressive chain, and a model with only the world at peace satisfies the progressive one (`regressive_alone`, `progressive_alone`).
:::

::: {.proposition #prop:names title="Lunyu 13.3"}
The sorites on the rectification of names ("if names are not correct, speech does not accord …") is valid by transitivity (`sorites`) and is exactly the contrapositive of the regressive chain (`negChain_iff`); correct names are necessary for the people's ease but not sufficient, by a countermodel (`people_at_ease_needs_names`, `rectification_not_sufficient`).
:::

## The categorical syllogism and the Stoic indemonstrables

The categorical syllogism is the shared logic of scholastic, Avicennan and comparative debate. `Scripture.Core.Logic.Syllogistic` settles it by a complete census. The kernel cannot range over all models, so the module first proves a small-model property.

::: {.theorem #thm:venn title="Eight regions decide the syllogism"}
The truth of a categorical proposition about $S$, $M$ and $P$ depends only on which of the eight Venn regions are occupied, and every occupancy pattern is realized by a model; hence a syllogistic form is valid over all finite models if and only if it is valid on all 256 occupancy patterns (`validB_iff`).
:::

::: {.theorem #thm:syllogistic-census title="The syllogistic census"}
Of the {{dom.syllogistic.forms}} mood–figure forms, exactly {{dom.syllogistic.valid_import}} are valid when terms are non-empty (existential import) and {{dom.syllogistic.valid_no_import}} without it (`census`). The valid ones are exactly the named moods from Barbara to Calemos, and the {{dom.syllogistic.import_dependent}} that need import, among them Darapti and Felapton, are recovered by name (`named_valid`, `darapti_needs_import`).
:::

![The mood–figure forms by validity: each cell is one mood in one figure, marked valid without import, valid only with existential import, or invalid.](../../output/figures/syllogistic.png){#fig:syllogistic width=100%}

`Scripture.Stoic.Indemonstrables` formalizes Chrysippus's five indemonstrable argument forms, the base of the Stoic logic of propositions that Patristic authors inherited.

::: {.theorem #thm:indemonstrables title="The five indemonstrables"}
Each of the five indemonstrables is valid for every substitution of formulas in two-valued semantics (`ind1`–`ind5`); the fourth (either $p$ or $q$; $p$; therefore not $q$) is valid only when "either … or" is read exclusively (`fourth_needs_exclusive`); and affirming the consequent has a countermodel (`affirming_consequent_invalid`).
:::

::: {.theorem #thm:first-thema title="Chrysippus's first thema"}
If premises $\Gamma, \varphi$ entail $\psi$, then $\Gamma$ and $\neg\psi$ entail $\neg\varphi$ (`first_thema`); applied to the first indemonstrable it yields the second (`ind2_from_ind1`).
:::

Validity of concrete arguments is decided by enumerating the valuations of their atoms (`validB_iff`).

## Trinitarian grammar: relations of origin under a quotient

::: {.proposition #prop:naive-trinity title="Naive identity collapses"}
If "the Father is God" and "the Son is God" are read as identities, the Father and the Son are identical, contradicting the distinction of persons (`naive_identity_collapse`).
:::

::: {.theorem #thm:one-god title="One God under the quotient"}
If "is God" maps a person into the quotient of the hypostases by consubstantiality, then each person is God (`each_is_God`), there is exactly one God (`one_God`), and the persons remain three.
:::

This uses only Lean's built-in `Quot.sound`, and it excludes both modalism and Arianism (cf. @vaninwagen1988three).

The *filioque* is an explicit Boolean parameter.

::: {.proposition #prop:filioque title="Opposed relations need the filioque"}
If persons are distinguished only by opposed relations of origin (*ST* I q.36 a.2), the eastern model fails to distinguish Son and Spirit and the western model succeeds (`opposed_relations_need_filioque`).
:::

Under the weaker premise that differing origin profiles suffice, both models succeed (`profiles_distinguish`). Which premise to adopt is the theological question. The formalization makes the choice visible; it does not decide it.

## The Mūl Mantar: oneness as a premise, timelessness as invariance

`Scripture.Sikh.Mulmantar` formalizes the opening of the Japji Sahib, whose text is the first unit of the committed `japji` shard. The initial numeral in *Ik Oankar* is read as *exactly one* creator. It is a hypothesis of the theorems that use it, never an axiom.

::: {.proposition #prop:ik title="Ik is a substantive premise"}
The premise that there is exactly one creator has a model (`ik_satisfiable`), and it fails both in a model with no creator and in one with two (`ik_not_valid`); so it is not a logical truth. Under it, every attribute of the creator holds of whatever is the creator (`ik_unique`, `ik_transfer`).
:::

::: {.theorem #thm:akal title="Timelessness as invariance"}
The opening slok, true in the beginning, through the ages, now and hereafter, is equivalent to truth at every time (`slok_iff_always`). For any type of times, reading *akāl* as invariance under change of time, truth now gives truth always (`akal_now_always`), and conversely (`always_akal`).
:::

::: {.proposition #prop:lakh title="Pauṛī 1: repetition and invariants"}
If a method preserves an invariant that excludes the goal, no number of repetitions of it reaches the goal (`repetition_never_reaches`); "though one think a hundred thousand times" is the instance (`lakh_var`).
:::

The nine attributes of the Mūl Mantar are recorded in textual order, three of them privative (`mul_mantar_shape`); the traditional outline of the Japji Sahib is recorded but, since the shard addresses lines by page, not checked against it.

## Premises in comparative readings

A chain can hide an interpretive step. The Gītā moves from *smṛtivibhrama* to *smṛtibhraṃśa*. The reading in `Scripture.Dharmic.Gita` makes their connection a separate rule. Removing it preserves the earlier term and leaves ruin underdetermined (`without_bridge`). A different problem occurs with *ekatra* in the Yoga Sūtras. If the practices must share an object, then even pairwise sharing can fail to supply that object (`pairwise_insufficient`).

::: {.theorem #thm:horn-consequence title="Finite proofs and countermodels"}
For a finite propositional Horn theory and a set of starting facts, an atom holds in every extending model exactly when it has a finite proof tree. When the atom fails this test, the closure of the starting facts is an extending model that omits it.
:::

A closed valuation satisfies each clause (`models_iff_closed`). Induction on a proof tree establishes soundness. Conversely, each successful round can be unfolded into finite subproofs (`iter_derives`). The least closed extension gives completeness and the separating model (`complete`, `separating_model`). The omission trials below use [@thm:horn-consequence] with a different theory or starting set in each trial.

The comparison also distinguishes the kinds of claim under study. In the Daodejing reading, indirect reachability does not insert a direct occurrence of the verb for generation (`mediated`). In the discourse about the reeds, support runs in both directions. The pair alone cannot start a derivation (`cycle_needs_seed`). The Avot reading instead pairs two absences. A general principle turning such a pair into positive equivalence would be as strong as double-negation elimination (`upgrade_iff_dne`). These are conditional results about the selected encodings.

## Multiple routes to the same conclusion

A single deletion can miss a dependency. In the witness model of Deuteronomy, each listed witness can be removed individually, yet removing a pair blocks the threshold (`every_single_loss_survives`, `two_losses_block`). Distinct reports from one person do not supply distinct witnesses (`same_person`). The oath reading separates alternative performances from the condition governing the fast. Unobserved performance alone leaves inability unproved (`no_closed_world`).

::: {.theorem #thm:horn-support title="Minimal supports and cuts"}
A removal of starting facts blocks the goal exactly when it meets every inclusion-minimal sufficient set of starting facts.
:::

The theorem `blocks_iff_hits` follows by pruning any remaining successful sublist to a minimal one (`prune`). Conversely, any untouched support still suffices by monotonicity. The theorem concerns removal of facts with the rules held fixed. A separate result (`within_iff`) bounds proof depth by simultaneous inference rounds.

The comparison in the Yasna addresses a scope ambiguity in Mills’s English rendering. Under local scope the second performance can suffice alone (`separating_performance`). Given mental recall the two readings agree on every consequence (`with_recall`). Euclid supplies a mathematical comparison. Equalities via common standards yield equal sums (`two_standards`), while the converse has a numerical counterexample (`not_invertible`). These comparisons distinguish logical structure from historical claims about the sources.

## When does an interpretation make a difference?

Consider the opening images of the Japjī stanza about cleansing. Dust on the body is paired with washing in water. Soiled cloth is paired with soap. The passage then speaks of a stained understanding and devotion to the Name. Suppose an indexer retains every expression but drops the connection between each condition and its treatment. A search for *water* and *stained understanding* would then report a complete pair. The matched reading rejects that join.

In `Scripture.Sikh.Cleansing`, a starting fact records an image in a report. The goal asks whether the report contains at least one complete pair. Theorem `exact_pairs` characterizes the result on a single condition and a single treatment. The relaxed rule accepts all combinations. The matched rule accepts precisely those with equal indices. Adding dust to the report makes the two readings agree, because water now has a matching condition. Both rule systems are monotone, yet their *disagreement* can disappear as evidence grows. Neither result describes a person's spiritual state.

### Finding the smallest example

::: {.definition #def:separator title="Directional separator"}
For readings sharing a vocabulary and an ordered list of distinct starting atoms, a separator from $A$ to $B$ is a minimal support for the goal of $A$ on which $B$ fails to force its goal (`Comparison.separators`).
:::

::: {.theorem #thm:separation title="A complete test for goal preservation"}
Every starting sublist that separates the verdicts in one direction contains a separator in that direction (`shrink`). Consequently preservation on all starting sublists holds if and only if the list of separators is empty (`empty_iff`).
:::

Write $A(S)$ and $B(S)$ for the consequences at the designated goal of two readings on the same input $S$. A directional counterexample satisfies $A(S)$ while $B(S)$ fails. Take a minimal support $T$ of $A$ inside $S$. If $B(T)$ held, monotonicity would give $B(S)$. Thus $T$ is itself a counterexample. The Lean proof `Comparison.shrink` justifies searching the supports of the successful reading. Theorem `witness_models` gives a derivation on that side and a Boolean countermodel on the other.

The input restriction in [@thm:separation] matters. A stronger question allows arbitrary inputs and asks about every atom.

::: {.theorem #thm:clause-validation title="Preservation on arbitrary inputs"}
For finite positive Horn theories on a common vocabulary, the target preserves every consequence of the source on every starting valuation if and only if each source clause head follows in the target from its body (`validates_iff_all`).
:::

To see this, take each rule in the source, supply just its body to the target and check that the target forces its head. Every target model then satisfies every source rule. Conversely, reverse inclusion of model classes makes each of these tests succeed (`validates_iff_models`). This is equivalent to preservation of all consequences (`validates_iff_all`). The small example `projected_is_weaker` supplies a counterexample to the converse from goal agreement alone.

### Keeping track of what changes

The Laws of Hammurabi offer a historical legal comparison. Johns distinguishes eye and limb injuries and varies the response with the way the injured person is described. The function `Remedies.remedy` retains both inputs. In the matching-retaliation cases one can recover the injury from the response. The monetary responses lose that information (`recovers_injury_iff`). The exact response still determines the status category within this table (`recovers_status`). The explorer asks only whether the one-mina clause applies. Theorem `table_agrees` checks that projection against every row of the table. Dropping the status condition would admit an isolated injury report. The categories follow this English edition and carry no normative endorsement.

In the Tattvārthasūtra [@jain2018tattvartha], the antecedent of *tat* is taken to be the right vision just discussed. The particle *vā* separates spontaneous and acquired origins. With knowledge and conduct held fixed, a report of either origin licenses the path in the disjunctive reading. Requiring both reports removes both routes individually (`spontaneous_suffices`, `acquired_suffices`). If right vision is supplied directly the difference disappears (`vision_without_origin_report`). That last experiment lies outside the chosen starting list and illustrates why the input vocabulary matters.

The Yasna pair compares two possible scopes in a translation. The other pairs deliberately discard an index, a guard or a disjunction. They test the cost of specific transcription or modeling errors. They provide no ranking of traditions and no estimate of how often those errors occur in scholarship.

## The ledger: one axiom, zero open goals

::: {.axiom #ax:creation title="Creation, Gen 1:1"}
`fiat_creation : {F : CreationFrame // ExNihilo F}`, registered as P-BIB-CREATION.
:::

Its type is inhabited by an explicit model (`exNihilo_satisfiable`), so admitting [@ax:creation] is consistent relative to Lean's foundations. Every theorem that uses it, such as `in_the_beginning` and `creator_uncreated`, shows the axiom under `#print axioms`. An axiom-free conditional form that takes `ExNihilo F` as a hypothesis is also provided.

::: {.claim #claim:eschaton title="Eschatology, Rev 22:20"}
"Surely I come quickly": the maranatha promise, carried as the explicit premise argument `Promise.witnessed` (P-BIB-ESCHATON); `come_lord_jesus` derives the verse's response conditionally on it.
:::
The kernel certifies the claim's logical status rather than faking a derivation: `promise_not_forced` shows the promise is not logically forced (an empty time-frame refutes its universality), `promise_consistent` shows it is satisfiable, and no declaration depends on `sorryAx`: the gate fails the build on any `sorry` anywhere in the library.

