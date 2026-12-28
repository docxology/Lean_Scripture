# Introduction {#sec:introduction}

## What a kernel can certify about scripture, and what it cannot

An interactive theorem prover checks one thing: that a conclusion follows from stated premises by the rules of its logic. Applied to sacred texts, that check is powerful and limited. It is powerful because traditions of scriptural reasoning already contain precise formal systems:

- grammars (Pāṇini's *Aṣṭādhyāyī*);
- transmission sciences (*ʿilm al-ḥadīth*, New Testament textual criticism);
- legal calculi (*uṣūl al-fiqh*, Talmudic argumentation, Mīmāṃsā hermeneutics);
- logics (Navya-Nyāya, the Buddhist *catuṣkoṭi*, Jain *syādvāda*, the Later Mohist canons).

These systems can be stated exactly and their consequences checked mechanically. It is limited because the kernel certifies **derivability, never truth**. It cannot confirm a historical claim, an inspiration claim or a metaphysical premise. It can only expose which premises a conclusion needs.

This paper takes that limitation as its design principle. The project's lasting contribution is not to "prove" any tradition. It is to make the premise set Γ of every doctrinal or interpretive conclusion *impossible to hide*. A theorem either lists its premises as explicit arguments in its type, or depends on a kernel axiom recorded in a public ledger (see *Verification and cognitive security*). The build fails otherwise.

## Why no single logic serves every tradition

No single classical logic can host these canons without distorting them. Each tradition exercises a different mathematical foundation:

- **Biblical** criticism needs dependent families of witnesses, partial alignments between versification schemes, and higher-order modal logic for philosophical theology.
- **Talmudic** reasoning needs argumentation frameworks with loops, plus rules for acting under doubt that are not probabilistic [@gabbay2011uncertainty; @abraham2014handling].
- **Islamic** jurisprudence needs Horn theories and automata [@abdelwahab2026alghasali], and ḥadīth authentication needs multi-path transmission graphs [@farooqi2024multiisnadset; @ghriss2025hadith; @aldoboni2026isnadguard].
- **Vedic** hermeneutics needs non-normal dyadic deontic logic [@ciabattoni2015mimamsa; @vanberkel2023deontic; @ciabattoni2025betternot].
- **Navya-Nyāya** needs non-extensional identity and relational structure that proof-irrelevant propositions erase [@panday2026cubical].
- **Buddhist** dialectic needs paraconsistent and paracomplete four-valued semantics [@belnap1977useful; @priest2010catuskoti].
- **Jain** philosophy needs standpoint-indexed predication [@ganeri2002jaina; @priest2008jaina].
- **Mohist** disputation needs monotonicity-sensitive inference [@liu2011ancient; @sun2020mou].
- **Scholastic, Avicennan and Stoic** argument needs categorical and propositional logics whose validity is decided by small models, and **Buddhist** epistemology needs Dignāga's classification of reasons.
- **Islamic inheritance** needs exact rational arithmetic with proportional reduction and return.

We therefore use Lean's dependent type theory as a *metalanguage*. It hosts deep and shallow embeddings of each object logic over explicit models, and keeps every frame condition in the theorem statements.

## Contributions, layer by layer

1. **Architecture** (see *Architecture*). A five-layer, one-way dependency graph with {{lean.modules.n}} registered modules. A kernel-side metaprogram enforces three things during `lake build`: layer order, the absence of `sorry` and custom axioms in Layers 0–3 with registered premises only in Layer 4, and zero `sorry`s anywhere in the library.
2. **Corpus and grammar layers** (see *Corpora and grammars*). A content-addressed binary corpus contract, with a pure-Lean SHA-256 that re-derives the Python ingester's identifiers. Certified versification alignments. Easter, Hillel II's calendar and the tabular Hijri calendar on one day axis. A round-trip theorem for OSHB morphology. Piṅgala's prosody and the letter-numeral systems of Hebrew, Arabic and Greek. A terminating, rule-ordered fragment of Pāṇinian sandhi. A decidable tajwīd partition. The Yijing and Ifá combinatorial indices.
3. **Transmission layer** (see *Transmission graphs*). Rank-certified acyclicity. A constructive weak Menger duality that discounts corroboration for overlapping chains. Typed isnād defects. A total witness-to-reading schema for two contested New Testament passages.
4. **Executable-law layer** (see *Executable law and ritual*). Horn closure as a closure operator with order independence and finite-automaton collapse. A ritual-purity automaton. *Al-sabr wa al-taqsīm*. Levitical purity as a guarded state monad. Dung argumentation, with the theorem that rank-certified (time-stamped) disputes have exactly one stable resolution, and CF2. The modes of acquisition of Mishnah Kiddushin. Qurʾānic inheritance with exact shares. Mīmāṃsā deontics, bMDL and its decidable sequent calculus.
5. **Doctrinal and non-classical layer** (see *Non-classical logics and doctrinal kernels*). Scott's and Anderson's ontological arguments with explicit frames, Gödel's original inconsistency, and a port of a published ontological dataset with every premise a hypothesis. Four- and five-valued paraconsistency with modal emptiness. Sevenfold predication. Intensional Navya-Nyāya structures, with a cubical bridge. Dignāga's wheel of reasons. The categorical syllogism and the Stoic indemonstrables. Mohist monotonicity. Trinitarian grammar. One registered axiom in Layer 4 and zero tracked open goals — the eschaton carried as an explicit hypothesis — exactly as the design brief prescribes.

   The comparative readings ask which changes in a premise affect the conclusion. For example, the Japjī associates each cleansing image with a particular condition. Dropping those associations changes which pairs an indexer can retrieve. A general procedure supplies minimal examples for every failure of preservation on a given set of inputs.

6. **Statistics** (see *Statistics and visualizations*). Figures drawn from Lean reports include declaration statistics, axiom profiles and proof sizes from a metaprogram, and domain censuses (psalm alignment, hexagram dynamics, sandhi junctions, all three-argument argumentation frameworks, syādvāda compositionality, a five-logic validity profile) obtained by evaluating the formal definitions.
7. **Epistemic hygiene** (see *Verification and cognitive security*). An axiom ledger generated from the kernel, a kernel-anchored gate for machine-proposed formalizations, and a citation audit of the project's own design brief (see *Scope, corrections and future work*).

Among these contributions, six results are novel findings rather than infrastructure, and each is certified by a named artifact: six of a published cubical treatment's fifteen theorems are false as stated (counterexample and corrected version given); Gödel's original ontological axioms are inconsistent, proved with no ontological axioms at all; Anselm's simplified argument needs only one premise; the deontic logic GbMDL is sound, complete and decidable with cut admissible; exact corroboration certificates are extracted from a real multi-chain isnād corpus; and the eschatological promise is carried as an explicit hypothesis — certified not logically forced, certified consistent, and its liturgical response derived conditionally — leaving the library with zero `sorry`s. They are shown below.

![Novel findings, each with its certification: the badge names the artifact — a kernel-checked theorem, a kernel-certified certificate set, or a counterexample — that carries the finding.](../../output/figures/novel_findings.png){#fig:novel-findings width=100%}

All claims in this paper are tied to declarations in `docs/FORMALIZATION_MAP.md`, whose `file:line` anchors are regenerated from source in CI.
