# Abstract {#sec:abstract}

We describe **Lean_Scripture**, a Lean 4 library [@demoura2021lean4] that formalizes load-bearing structures of scriptural and philosophical-logical traditions: Biblical (Hebrew, Greek and Latin), Talmudic and Mishnaic, Islamic (Qurʾānic recitation, ḥadīth transmission, fiqh and Qurʾānic inheritance), Vedic (Pāṇinian grammar, Mīmāṃsā and the Upaniṣads), Navya-Nyāya, Buddhist (Pāli, Madhyamaka and Dignāga's logic), Jain, Chinese (Mohist, Yijing and the Confucian classics), Stoic logic as inherited by Patristic authors, Sikh (the Japji Sahib) and Latter-day Saint (the Book of Mormon) scripture, together with one oral-combinatorial corpus (Ifá). The library is organized as a strict five-layer dependency graph:

- **L0**: canon-parametric corpora;
- **L1**: grammars and recitation;
- **L2**: transmission and critical-apparatus graphs;
- **L3**: executable deontic, ritual and legal semantics;
- **L4**: non-classical logics and doctrinal kernels.

The design follows one rule. The kernel certifies derivability ($\Gamma \vdash \varphi$), never the truth of Γ. So no premise may stay hidden. The whole library compiles with no `sorry` and no custom axiom outside one registered Layer-4 premise; a claim no derivation can reach enters as an explicit hypothesis, and the kernel certifies its logical status instead. Every result either carries its premises in its type or depends on a premise registered in a public ledger. A metaprogram runs inside `lake build` and fails the build on any violation. It audited {{lean.declarations}} declarations across {{lean.modules.n}} modules for this paper.

This working manuscript describes a repository snapshot after the last archived release. The snapshot contains {{lean.lines}} lines of Mathlib-free Lean, with {{lean.theorems}} named theorems and {{lean.examples}} kernel-checked examples. Representative results:

- a certified partial bijection between Masoretic and Septuagint psalm numbering, and three liturgical calendars on one day axis: Easter proved a Sunday between 22 March and 25 April for every year, Hillel II's calendar with *lo ADU rosh* and its fourteen year types, and the tabular Hijri calendar as a certified bijection;
- a round-trip theorem for Open Scriptures Hebrew and Aramaic morphology codes, run over every code of the Westminster Leningrad Codex;
- termination and normal forms for a rule-ordered fragment of Pāṇinian sandhi, and a tripādī fragment of {{sutras.tripadi_all.n}} sūtras with retroflexion, contact assimilation, optional rules and accent; Piṅgala's *prastāra* as binary counting and Hemacandra's metres as Fibonacci numbers;
- one place-value law for Hebrew gematria, the Arabic *abjad* and Greek isopsephy, with Atbash proved an involution;
- a weak Menger duality showing that a shared narrator caps the corroboration of a ḥadīth at one, however many chains are counted, and a verified cut checker that makes such bounds exact, run on a real isnād dataset;
- kernel-counted agreement of five printed editions with the SBL Greek New Testament over all {{apparatus.john.units}} apparatus units of John;
- order independence and finite-automaton collapse for Horn-clause legal chapters, and exact Qurʾānic inheritance shares with proportional *ʿawl* and *radd*;
- unique resolution of time-stamped Talmudic disputes, against none for odd loops and two for even loops, and CF2 semantics, which resolves every three-argument dispute;
- the modes of acquisition of Mishnah Kiddushin, with its dispute located exactly;
- a consistent dyadic model of the Mīmāṃsā *śyena* controversy where Standard Deontic Logic is inconsistent, and basic Mīmāṃsā deontic logic as a deep embedding, with a sound, complete and decidable cut-free sequent calculus;
- Scott's ontological argument in KB with modal collapse, Anderson's emendation, which avoids collapse, an axiom-free proof that Gödel's original axioms are inconsistent, and a port of a {{notes.modules}}-theory ontological dataset in which all {{notes.axioms}} axioms become explicit hypotheses;
- Belnap–Dunn emptiness whose own emptiness is satisfiable, and Dignāga's wheel of reasons decided cell by cell;
- a complete census of the categorical syllogism under and without existential import, and Chrysippus's five indemonstrables with his first *thema*;
- Anselm's *Proslogion* II reduced to a single premise, and the First Way and the kalām argument with each premise's role separated by countermodels;
- Rabbi Ishmael's *kal va-ḥomer* with an exact *dayyo* cap, *gezerah shavah* as a congruence that does not compose, and the order-sensitivity of *kelal u-ferat*;
- standpoint-indexed connectives that decide exactly when the conjuncts' *bhaṅga*s fix a compound's, dependent origination with the conjunctive premise isolated, the Daxue's two chains, and the Mūl Mantar's oneness as a satisfiable but non-logical premise;
- a proof that Jain sevenfold predication is not truth-functional;
- Navya-Nyāya delimited absence kept outside proof-irrelevant `Prop`, with a Cubical Agda bridge in which identity of structure is not a proposition, and a port of a published cubical treatment that finds six of its fifteen theorems false as stated;
- Mohist *móu* inference as monotonicity.

We also ask what changes when a reader changes a rule. Across {{trials.comparisons}} pairs of readings, the same starting facts give different verdicts on {{trials.disagreements}} of {{trials.matched_inputs}} inputs. A proof reduces these disagreements to {{trials.separators}} minimal examples. One exposes a false pairing of images in the Japjī. Another isolates a condition in the Laws of Hammurabi.

Every theorem, axiom profile and proof size is also exported by Lean itself, as are censuses obtained by evaluating the formal definitions. The figures drawn from them show, for example, that all {{dom.af.acyclic}} acyclic attack relations on three arguments have exactly one stable extension, while only {{dom.af.stable.1}} of the {{dom.af.cyclic}} cyclic ones do. {{shards.count.Words}} corpora are rebuilt byte for byte from pinned upstream snapshots into {{shards.units}} stored rows with {{shards.distinct}} distinct content addresses, verified by a checker whose soundness is a kernel theorem. A pure-Lean SHA-256 cross-checks the content addresses produced by the Python ingester. A kernel-anchored gate accepts or rejects proposed formalizations, logged runs over {{gate4.candidates.n}} hand-written candidates and {{llm.candidates.n}} blind language-model proposals show what it catches. We also audited the design brief's own {{citations.items}} citations: all exist, and {{citations.partial}} needed correction. The same audit found that the brief's "fifth value collapses onto an existing corner" holds only at the designation level, and we prove that it fails at the level of consequence.

**Keywords:** Lean 4, formal verification, comparative philosophy of logic, textual criticism, ḥadīth authentication, deontic logic, paraconsistency, Navya-Nyāya, cognitive security
