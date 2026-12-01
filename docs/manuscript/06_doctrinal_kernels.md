# Non-classical logics and doctrinal kernels (Layer 4) {#sec:doctrine}

Layer 4 is permanently fragmentary by design. Every result either states its premises as explicit arguments (structures of axioms, frame conditions, model parameters) or depends on one of exactly two ledger entries (see *Verification and cognitive security*).

## Ontological arguments with every premise in the type

We use a shallow embedding of higher-order modal logic in the style of Benzmüller and Woltzenlogel Paleo [@benzmuller2013afp; @benzmuller2014ecai]:

- propositions are world predicates;
- properties are `D → W → Prop` over a constant domain;
- positivity is an intensional property of properties;
- the accessibility relation `R` is an explicit argument of every theorem.

Scott's axioms form a structure, `ScottAxioms R P`, taken as a hypothesis, so the premise set Γ is part of every statement [@sobel2004logic].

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

**Gödel's original axioms are inconsistent.** Gödel's 1970 notes define an essence of $x$ without the conjunct that $x$ has it. The empty property is then vacuously an essence of everything (`empty_is_original_essence`), and necessary existence of a Godlike being would require something to have the empty property. Benzmüller and Woltzenlogel Paleo found this inconsistency with the prover LEO-II [@benzmuller2016ijcai]. `GodelOriginal.godel_original_inconsistent` proves it as an ordinary theorem: axioms A1, A2, A3 and A5 with the original definition, taken as hypotheses over an arbitrary model, yield `False` at every world. No frame condition is assumed, so the argument holds in K. The one structural fact it needs, that no world is a dead end, is itself derived from the axioms (`no_dead_end`). The proof is constructive and depends on no axioms at all. Scott's corrected essence never admits the empty property (`empty_not_scott_essence`), and his axioms have a model. Gödel's original axioms are satisfied only by the model with no worlds.

**The {{notes.modules}}-theory dataset with its premises made explicit.** @benzmuller2026lean renders in Lean 4 the {{notes.modules}} theories of the AFP entry *Notes on Gödel's Ontological Argument*: Gödel's 1970 axioms, Scott's and Anderson's variants, S5, S4 and K bases, possibilist and actualist quantifiers, and the "no evil" corollaries, with {{notes.theorems}} theorems. Every premise there is a Lean `axiom`, {{notes.axioms}} in all, which our Gate 2–3 would reject. `scripts/notes_port_check.py` ports the dataset mechanically into `Scripture.Biblical.Theology.Notes`. A signature constant (worlds, entities, accessibility, positivity) becomes a class held as a section variable. Each of the {{notes.premise_classes}} premises becomes a `Prop` class. A theorem takes a premise class as an instance binder exactly when the original theorem's `#print axioms` lists it. The {{notes.statements_only}} statements the original leaves to a countermodel or open become type-checked statements without proofs. Proofs are copied verbatim, the kernel accepts all {{notes.theorems}} with no axiom beyond Lean's three, and the authors' own {{notes.parse_examples}} parse-agreement checks pass against the port. The gain is that Γ now sits in each theorem's type, where the gate can read it. The inconsistency of Gödel's 1970 axioms carries no frame condition, so it holds in K, which agrees with `GodelOriginal`. Scott's necessary existence and modal collapse name symmetry as their only frame premise. In the S4 variant, ◇∃G → □∃G needs reflexivity and one axiom. CI regenerates the port from the vendored sources and requires byte equality.

## Four truth values, a fifth, and the emptiness of emptiness

**FDE.** Belnap–Dunn values are pairs (told true, told false) [@belnap1977useful; @dunn1976intuitive]. Negation swaps the pair, conjunction and disjunction act componentwise, and the values *t* and *b* are designated. We prove the following:

- explosion fails;
- excluded middle fails;
- disjunctive syllogism fails;
- **modus tollens for the material conditional fails** (countermodel *p = t*, *q = b*);
- double negation, addition and simplification hold;
- strong Kleene K3 is the non-glut sub-matrix and LP the non-gap sub-matrix, each closed under all connectives (`k3_submatrix`, `lp_submatrix`).

**The fifth value.** Priest adds an *ineffable* value *e* that is infectious: any compound with an *e* component takes the value *e* [@priest2010catuskoti]. The design brief claimed that this value "maps onto an existing corner". We prove that this holds **only at the designation level**: *e*, like *n*, is undesignated (`e_like_n_at_designation`), which is also the content of the corresponding theorem in @ariake2026buddhist. It is false for the logic: addition $p \models p \lor q$ holds in FDE and fails in FDEₑ (`fifth_value_changes_logic`). FDEₑ is conservative over FDE on valuations free of *e* (`eval5_embeds`).

**Modal emptiness.** The four corners of the tetralemma (*is*, *is not*, *both*, *neither*) are exactly the four values (`koti_bijective`). Following the modal reading of Madhyamaka rejection of all four corners [@garfield1995fundamental; @chapman2026modal], a thesis is *empty* at a world when no corner holds of it necessarily:

$$T(\varphi) \;\triangleq\; \neg\Box(v\varphi{=}t)\wedge\neg\Box(v\varphi{=}f)\wedge\neg\Box(v\varphi{=}b)\wedge\neg\Box(v\varphi{=}n).$$

Emptiness is internalized as an object-language operator *śūnya*, so it can be iterated. On a five-world model:

- emptiness varies across worlds (`sunya_varies`);
- **the emptiness of emptiness is satisfiable** (`sunya_sunya_consistent`);
- an empty thesis coexists with an undesignated one, so emptiness does not explode (`empty_not_explosive`).

Modus tollens fails in object-level FDE, but it holds for reasoning *about* emptiness, because that reasoning takes place in Lean's classical metalanguage (`meta_modus_tollens`). This is the formal sense in which a modal catuṣkoṭi "keeps modus tollens".

## Sevenfold predication is not truth-functional

In the Jain theory each standpoint (*naya*) assigns *true*, *false* or *non-assertible* (*avaktavya*). The *bhaṅga* of a proposition is the **set of values attained** over a non-empty family of standpoints. That set is a non-empty subset of three values, so there are exactly 2³ − 1 = 7 predications (`seven`), and all seven are realized (`bhanga_surjective`) [@ganeri2002jaina; @priest2008jaina; @schang2013onevalued; @matilal1981jainism].

The central result is **non-compositionality** (`not_compositional`). Two pairs of propositions can have the same component *bhaṅga*s, both *asti-nāsti*, while their conjunctions have different *bhaṅga*s, *asti-nāsti* and *nāsti*. A seven-valued truth table therefore cannot replace the standpoint semantics: compounds must be evaluated standpoint by standpoint. *Syāt* is a possibility operator indexed by standpoints. It is not "anything goes": a proposition false from every standpoint is not "arguably true", and no standpoint is inconsistent (`syat_nontrivial`). The textbook pot argument evaluates three perspectives: the pot's own substance, place, time and form; another's; and both together. It yields the seventh *bhaṅga* (`pot_all_three`).

## Navya-Nyāya outside `Prop`, and across a cubical bridge

Lean's `Prop` is proof-irrelevant: all proofs of a proposition are definitionally equal, so all identity proofs coincide (`uip`). For Navya-Nyāya, *how* two things are related is part of the content [@ingalls1951materials; @matilal1968negation]. Panday and Ghosh therefore move to cubical type theory [@panday2026cubical; @cohen2018cubical]. Inside Lean we keep intensional structure in `Type`:

- **Routes stay distinct.** `Type`-valued relational paths through different relations are different objects (`routes_distinct`). The corresponding `Prop`-level reachability statements cannot be distinguished (`prop_routes_collapse`).
- **Coextension without identity.** Cowness (*gotva*) and possessing a dewlap and the rest (*sāsnādimattva*) agree on the whole domain but are different properties (`coextension_without_identity`).
- **Delimited absence.** On ground that holds a red pot, "no pot *qua* pot" is false and "no pot *qua* blue pot" is true (`delimitor_matters`). The relation matters too: the pot is present by contact, not by inherence (`relation_matters`).
- **Double absence.** The absence of an absence holds exactly where its counterpositive holds (`double_absence`). A normalization that cancels paired absences preserves truth at every locus (`norm_sound`).
- **Inference.** Pervasion plus the reason's presence in the subject yields the conclusion (`anumana_valid`). Pervasion is asymmetric, as the red-hot iron ball shows (`vyapti_asymmetric`). The deviating reason is exactly the failure of pervasion (`savyabhicara_iff_not_vyapti`). For a universally present property such as knowability, negative concomitance holds vacuously for *every* reason and so cannot establish anything (`kevalanvayi_vyatireka_vacuous`).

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

## Mohist *móu*: when parallel inference holds, and when it fails

The *Xiǎoqǔ* (*Mozi* 45) contrasts two inferences [@graham1978later]:

- "a white horse is a horse; riding a white horse is riding a horse" (*shì ér rán*, valid);
- "a robber is a person … killing a robber is not killing a person" (*shì ér bù rán*, invalid).

Following @liu2011ancient and @sun2020mou, validity tracks the monotonicity of the verb context:

- riding is existential and therefore upward monotone (`ride_monotone`), so the parallel inference goes through (`mou_valid_upward`);
- *shā rén* ("killing people"), read as the lexicalized, norm-laden category of homicide, is not monotone. Executing a robber was lawful, so it is not homicide, and the parallel inference fails (`robber_case`, `killLex_not_plain`);
- *zhōu* (comprehensiveness) appears as polarity. Loving people requires loving all of them and is antitone (`love_antitone`), while riding horses requires riding only some.

## Trinitarian grammar: relations of origin under a quotient

If "the Father is God" and "the Son is God" are read as identities, transitivity makes the Father and the Son identical, contradicting the distinction of persons (`naive_identity_collapse`). On the quotient reading, "is God" maps a person into the quotient of the hypostases by consubstantiality. Then each person is God (`each_is_God`), there is exactly one God (`one_God`), and the persons remain three. This uses only Lean's built-in `Quot.sound`, and it excludes both modalism and Arianism (cf. @vaninwagen1988three).

The *filioque* is an explicit Boolean parameter. Under the Thomist premise that persons are distinguished only by *opposed* relations of origin (*ST* I q.36 a.2), the eastern model fails to distinguish Son and Spirit and the western model succeeds (`opposed_relations_need_filioque`). Under the weaker premise that differing origin profiles suffice, both models succeed (`profiles_distinguish`). Which premise to adopt is the theological question. The formalization makes the choice visible; it does not decide it.

## The only two ledger entries: one axiom, one open goal

**Creation.** Gen 1:1 is admitted as the single custom axiom, `fiat_creation : {F : CreationFrame // ExNihilo F}` (registered as P-BIB-CREATION). Its type is inhabited by an explicit model (`exNihilo_satisfiable`), so admitting it is consistent relative to Lean's foundations. Every theorem that uses it, such as `in_the_beginning` and `creator_uncreated`, shows the axiom under `#print axioms`. An axiom-free conditional form that takes `ExNihilo F` as a hypothesis is also provided.

**Eschatology.** Rev 22:20 ("Surely I come quickly") is the single `sorry`, `revelation_22_20` (registered as P-BIB-ESCHATON). It is stated over an `opaque` frame that the kernel cannot unfold. The gate requires that no other declaration depend on it, and `lake build` warns about it on every build. On its own terms an eschatological promise has no derivation yet, and the library does not fake one.
