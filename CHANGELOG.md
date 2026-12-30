# Changelog

This project follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/)
and uses [calendar versions](docs/guides/versioning-and-releases.md) for new development.

## [Unreleased]

## [2026.12.30] (planned)

- Document the manuscript variable reader as `manuscript_variable_keys` and retain `placeholders` as an alias.
- Separate the development version from the archived paper and software citation for v0.3.0.
- Require setuptools 77.0.3 or later for the SPDX license string in the build metadata.

- Compare paired readings on identical inputs. Show minimal counterexamples, prove all-atom preservation by clause validation, and visualize the distribution of disagreements.
- Add the numbered Laws of Hammurabi in Johns’s edition, Japjī cleansing analogies and Tattvārthasūtra origin readings. Extend the manuscript, citation trails and reproducibility audit.
- Correct authored theorem counts, quotient classifications, proof rankings, quotation validation, revision-log drift and convergence plots.

### Added

- Finite Horn proof trees, semantic completeness and countermodels for missing premises. The [offline explorer](docs/readings.html) and [guide](docs/READINGS.md) compare readings across scriptural and philosophical texts.
- Minimal support and blocking set duality, bounded proof depth, and exhaustive starting-fact and two-rule trials. New studies cover Deuteronomy, Qurʾān 5:89, Analects 8.2, Euclid and competing readings of Yasna 19.6.
- Pinned Greek definitions, postulates and common notions from Euclid I, a Mills excerpt, and two new manuscript figures for combinations and proof depth.
- A pinned Nidānasaṃyutta selection, the opening sequence of Daodejing 42 in the sample, and two figures comparing premise omissions and single-fact trials.

### Fixed

- Separate stored rows from globally distinct addresses. Reject ambiguous loci, malformed payload layouts and duplicate editorial keys. Verify theorem identity against the compiled declaration inventory. Pair omission preserves the original indices in either order.

- The kernel gate now rejects missing registered imports, duplicate registrations and invalid layers. The source check also verifies the umbrella imports and source files.
- CI checks the published manuscript snapshots against the canonical sections. The Lean reader test measures the expected sample size from the source and retrieves the Daodejing passage by its content address.
- Proof links skip preceding blank lines. Sample ingestion rejects ambiguous loci and non-integer paths. The cover checks glyph coverage before drawing multilingual openings.

## [0.3.0] — 2026-12-13

The first public release, archived on Zenodo with a DOI.

### Added

- Zenodo archiving: the concept DOI 10.5281/zenodo.25168404 covers every release, and
  this release is 10.5281/zenodo.25168405. `docs/manuscript/config.yaml` carries both
  (`publication.doi`, `version_doi`, `version_record`), so the paper's cover prints the
  concept DOI; `CITATION.cff` carries them as identifiers.
- `src/doc_facts.py` and `scripts/doc_facts.py`: generated fact blocks in `README.md`,
  `docs/README.md`, `docs/FINDINGS.md` and `docs/HANDOFF.md`, rendered from the
  manuscript's variables plus per-tradition module and theorem counts, with `--check` in
  CI and a failing control in the tests.
- A `release` section in `manuscript_vars.yaml` (version, repository, DOIs), used by the
  paper's new *Availability* section.
- `NOTICE.md`: an index of the third-party terms recorded beside each dataset.
- CI checks the documentation facts, the release statistics (with full tag history) and
  the source manifest.

### Changed

- `README.md` rewritten for a public audience: badges, citation, BibTeX, mixed-license
  terms and related links; every count is generated.
- `docs/FINDINGS.md`, `docs/HANDOFF.md` and `TODO.md` rewritten as present-state documents.
- `release_stats.py` measures every release tag reachable from `HEAD` except a tag on
  `HEAD` itself, so it covers minor versions and stays valid once a release is tagged.
- American spelling throughout the repository's own text, comments and generated data
  (vendored upstream files are unchanged); the Agda bridge's `Colour` type is now `Color`.
- The paper states the no-`sorry` rule in the present tense.

### Fixed

- All 28 Lean warnings: deprecated `if_pos`/`if_neg`/`dif_pos`/`dif_neg` replaced by
  their `ite_eq_*`/`dite_eq_*` successors, unused hypotheses renamed `_`, unused `simp`
  arguments removed. `lake build` now finishes with no warnings.
- Stale counts and the retired open goal in `AGENTS.md`, `docs/AGENTS.md`,
  `docs/README.md`, `docs/PREMISES.md` and `lean/README.md`.

## [0.2.35] — 2026-12-12

### Added

- `Scripture.Vedic.GbMDLEssRows` (Layer 3, 1055 lines): DelCut alone suffices for the
  deletable class (`rowReduct_of_delCut` — the `AllDel` conjuncts redundant); the
  frontier is unchanged (`frontierEssRows_iff_frontierFailRows`); every non-deletable
  both-essential row is one of four census shapes
  (`frontierEssRows_iff_censusRows`), with the rank axis pinned at exactly the
  successor rank (`recut_rank_succ`) and the universe axis excluded
  (`essRows_residual_meets_univ`); the census instance is inhabited with every named
  route failing (`ess_verdict`, `ess_routes_fail`).
- `Scripture.Vedic.GbMDLFoldConstr` (Layer 3, 1013 lines): the fold premises are
  exactly the two `BranchClosed` closed forms over `sub c ++ S`
  (`cutFold_iff_branchClosed_pair`); the tail discipline is equivalent to its
  restriction to the subformula universe deficit (`foldTail_deficit_iff`); a new
  alphabet-avoids-universe route closes the fold at every rank
  (`cutFold_of_alphabet_off_univ`, non-vacuous via `fr_row`/`fr_cutFold`); every
  canonical transport route is kernel-refuted (`no_construct_of_erasure`,
  `validity_not_sufficient_foldPremise`); the rank axis is closed
  (`foldPremises_at_succ`).
- `Scripture.Vedic.GbMDLCandList` (Layer 3, 949 lines): the uniform finite
  candidate list — every rank-at-most-k formula over the end atoms plus one fresh
  atom — with the fresh-atom collapse taming the contravariance that refuted the
  naive alphabet closure (`branchClosedA_map`); `branchClosed_uniform`/
  `branchClosed_iff_candList`; the exact closed form decidable at every alphabet,
  rank and context pair (`branchClosed_decidable`); both exact branch obligations
  decided with no extra hypotheses (`leftBranch_decidable`,
  `rightBranch_decidable`); the escape instance bounded uniformly
  (`branchClosedA_fresh_uniform`).

## [0.2.34] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLFailRows` (Layer 3, 813 lines): the erased passive
  premise is itself a reduct — same conclusion, the passive premise's cut
  rank, saturation and the component preserved, no tail conjured, no
  discipline consumed (`rowReduct_of_passive_side`) — so every failing
  re-firing or nested row closes under the discipline or the passive other
  side (`leftImpL_row_of_avoid_or_passive` and its four siblings); the
  occupied failing row is resolved (`obs_failing_row_resolved`); the
  cut-elimination step for all ranks is exactly the fail-rows frontier — the
  undisciplined rows with both premises using the cut formula, plus the
  deletable cuts outside `AllDel`
  (`satClSStep_all_iff_frontierFailRows`) — a range inhabited by a true,
  fold-positive instance (`ess_frontierFail_antecedents`).
- `Scripture.Vedic.GbMDLBranchObl` (Layer 3, 894 lines): the two branch
  obligations are exactly the pair of outer-subformula-closed fold premises
  (`branchPair_iff_foldPremises`) — a datum that never mentions `Q` — and
  they follow from the row's own premises without any tail closure whenever
  a component is passive or the consequent lies in the shared context
  (`branchPair_of_passive_y`, `branchPair_of_passive_x`,
  `branchPair_of_mem_y`); the direct merge of the two inner premises is
  structurally impossible (`no_shared_left`); no inhabited row with a failing
  branch is known or refuted.
- `Scripture.Vedic.GbMDLBranchTerm` (Layer 3, 1361 lines): the bounded branch
  recursion terminates on the set-equality quotient of its state space —
  decidable at every finite candidate list, alphabet, rank and context pair
  (`branchClosedA_decidable`, via the finite canonical fixpoint `iter3` over
  the subformula-closed universe) — while the list-level context growth is
  kernel-shown unbounded (`state_space_infinite`); the only remaining step
  for the exact criterion is the uniform finite candidate list
  (`branchClosed_decidable_of_bound`, `leftBranch_decidable_of_bound`), not
  termination.

## [0.2.33] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLStrengthened` (Layer 3, 686 lines): the cut-elimination
  step strengthened with the tail discipline on both hypothesis and conclusion
  sides (`SatClSStepTail`) closes the node-size induction with the five
  disciplined rows consuming the strengthened hypothesis
  (`cutStepUpTo_all_of_frontierTail`); the component-carrying step for all
  ranks is exactly the strengthened frontier
  (`satClSStep_all_iff_frontierTail`); where the invariant breaks is
  kernel-checked — the component grows by the cut formula's subformulas while
  the cut formula sits at the head of the premise context, so the discipline
  cannot be pushed through the cut rule
  (`seqAvoid_premise_left_impossible`/`_right_impossible`), with an inhabited
  row exhibiting the failing discipline
  (`refireRow_discipline_not_implied`).
- `Scripture.Vedic.GbMDLSibling` (Layer 3, 822 lines): the nested-cut rows'
  sibling closure is supplied on exactly two routes — from the row data when
  the inner cut formula sits in the outer's subformulas
  (`leftCut_sibling_of_mem_sub`), and under the trace certificate
  (`leftCut_sibling_of_trace`) — with a family lower bound: the canonical
  nested reduct is saturated iff the sibling closure holds and every cut on
  the inner formula over a merge against the sibling requires it
  (`leftCutComm_satCl_iff_sibling_of_row`,
  `bCutMerge_satCl_imp_sibling_left`); no global lower bound exists (both
  witnesses' obligations hold by cut-free derivations).
- `Scripture.Vedic.GbMDLEssLeftRoot` (Layer 3, 1394 lines): in the essential
  left-root compound shape the branch is exactly its strong-premise form
  (`leftBranch_iff_strongPremise`); new erasure and weakening routes compose
  (`cutFold_of_passive_y`, `cutFold_of_passive_x`, `cutFold_of_mem_y`); the
  implication-left cell is inhabited with the closure failing and the fold
  true (`rl_instance`); the transport fails at exactly the inner formula's
  subformulas outside the outer's at the right premise's premise — no
  congruence or compression repairs it.

## [0.2.32] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLObligationPairs` (Layer 3, 1318 lines): all three
  obligation-root pairs — `Mon`/`Mon` including the tail-meeting case,
  `Mon`/`D₁`, `Mon`/`D₂` in all principal configurations — are theorems at
  every rank and component with no tail hypothesis
  (`obligationRootPair_reduct`); the boxed-context tail discipline was an
  artifact of the canonical merged construction, not of the rows
  (`tailDiscipline_not_determined`); the cut-elimination step for all ranks is
  now equivalent to the frontier with the obligation pairs removed
  (`satClSStep_all_iff_frontierMinusObligation`).
- `Scripture.Vedic.GbMDLCopyRows` (Layer 3, 1314 lines): the matrix complement
  is exactly the five live-use copying rows (`leftCopyRow_census`); the three
  re-firing rows are conditional on the residual at their strictly-smaller
  inner cuts plus the tail avoidance at the commutant (kernel-shown not
  implied); the two nested-cut rows are conditional on the sibling subformula
  closure at the grown component — a component deficit, not a rank step; all
  five close unconditionally on the disjoint-universe fragment; the rows are
  self-similar descent steps with no new cut formula.
- `Scripture.Vedic.GbMDLBranchBound` (Layer 3, 1080 lines): every branch
  admits a finite candidate list of cut formulas of rank at most the budget
  (`branchClosed_iff_exists_branchClosedA`), with the exact derivational
  content (`branchClosedA_iff_deriv`); on the settled fragments the bound
  lands with no candidates at all — both branches at rank zero decidable
  through the bounded recursion (`branchClosed_zero_atom_decidable`,
  `leftBranch_zero_atom_bounded_decidable`); the uniform subformula candidate
  list is kernel-shown not implied (`not_cutsWithin_alphabet_freshW` — a
  cut-ful escape instance whose cut formula leaves the end sequent's
  universe).

## [0.2.31] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLEndgame` (Layer 3, 812 lines): the cut-elimination
  step for all ranks is **exactly** the frontier cut
  (`satClSStep_all_iff_frontierCut`) — the implication and box principal rows
  are theorems at every rank and component
  (`cutDeletion_of_principal_impR`, `cutDeletion_of_principal_box`), every
  root-pair instance at an implication or a box is one of those two rows
  (`principalPair_reduct`), the obligation-monotonicity row closes under the
  boxed-context tail discipline (`cutDeletion_of_principal_mon`), both
  contraction rows and the whole deletion class are theorems, and the
  disjoint-universe fragment is settled unconditionally at every rank
  (`satClSStep_of_avoid_univ`); the exact remaining frontier is the live-use
  copying rows, the obligation-root pairs, and the deletable cuts outside
  `AllDel` — rank-uniform.
- `Scripture.Vedic.GbMDLBranchDecide` (Layer 3, 610 lines): the naive alphabet
  closure for the branch recursion is kernel-refuted at rank zero by a
  cut-free branch-shaped instance (`not_alphabet_closure`,
  `alphabet_closure_false` — the forbidden alphabet is contravariant in the
  canonical tails), so decidability of the exact criterion requires a finite
  bound on the cut candidates; over the settled fragment the exact rank-zero
  criterion is a shared atom or a bottom on the left, decidable
  (`branchClosed_zero_atom_iff`, `branchClosed_zero_atom_decidable`, and both
  branches at rank zero).
- `Scripture.Vedic.GbMDLEssCompound` (Layer 3, 1175 lines): the essential
  compound shape is **inhabited with the fold true in both root shapes**
  (`mr_instance`, `lr_instance`, `essCompound_inhabited` — one with the
  off-universe closure failing via the branch closed form); a new closed
  route emerges on the right-root side by re-firing the outer
  right-implication (`cutFold_of_mem_right_of_mem_sub`,
  `cutFold_of_mem_right_of_offSub`); the residual is the left-root shape with
  no route data plus the deep essential uses.

## [0.2.30] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLRefutedEdge` (Layer 3, 766 lines): the strictly-deep
  dichotomy decided on the non-inhabitation side — no strictly-deep row data
  sits at the refuted transfer target (`not_strictDeepInhabited_refuted`); in
  fact no use of the cut formula at all, the only possible use being an
  implication-left node along a cut spine whose saturation forces its premise
  tail into the singleton escape context, unsound in the one-world
  all-atoms-false frame (`not_uses_row_shape`, `false_of_sder_esc_left`); the
  residual's only located refuting edge is eliminated
  (`refuted_edge_eliminated`), leaving the residual pinned to
  `SatClSStep` and `InputSatClUniform` with no known counterexample anywhere.
- `Scripture.Vedic.GbMDLBranchGeneral` (Layer 3, 1039 lines): the branch is
  exactly its rule-by-rule closed form `BranchClosed` over the forbidden
  alphabet with canonical tails and a rank-bounded cut constructor, sound and
  complete in both directions (`leftBranch_iff_branchClosed`); the cut-free
  transplant is a decidable-per-budget sufficient criterion composing to the
  fold (`leftBranch_of_allowedCutFree`, `cutFold_of_allowedCutFree`);
  validity alone is kernel-refuted as sufficient
  (`validity_not_sufficient`).
- `Scripture.Vedic.GbMDLGenShape` (Layer 3, 1435 lines): every Q-free family
  is generic in the inner formula; the compound census adds seventeen fresh
  shapes with the freshness condition forced by the inner implication's tail
  discipline; the coverage folds compose with the essential dichotomy
  (`compound_census_coverage`); and the next weight band closes — every cut
  with premise-weight sum at most four and a compound inner formula is
  settled (`settled_of_premise_sum_le_four_of_nonAtom`), every residual of
  weight at most ten has an atom cut formula
  (`cutResidual_atom_of_weight_le_ten`), and a compound-headed residual
  weighs at least eleven (`cutResidual_weight_ge_eleven_of_nonAtom`).

## [0.2.29] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLStrictDeep` (Layer 3, 790 lines): the strictly-deep
  surface is **inhabited** — a kernel-checked instance satisfies the residual's
  whole hypothesis list with a fold-positive witness
  (`sd_strictDeepInhabited`, `strictDeepInhabited_exists`); the root census is
  complete (`deepUse_root_shape`, the eight root iffs — cut roots never
  root-use, boxed roots carry deep uses with no passivity), so no root-level
  decomposition closes the residual; the only located refuting edge is the
  refuted transfer target, giving an exact open dichotomy
  (`rankedStrictDeep_forbids_refuted`,
  `not_row_at_refuted_of_satClSStep_of_inputSatCl`).
- `Scripture.Vedic.GbMDLQFree` (Layer 3, 1351 lines): twelve new shape
  families close the cut-root fold Q-free (shared atoms, conclusion
  implications with atomic consequents, box shapes, the double implication
  modulo one avoidance condition, five right-principal families, the atomic
  inner formula, the `x = c`/`y = c` degeneracies), composed into fifteen fold
  theorems including the mixed passive shapes; the branch pair implies the
  fold under no closure hypothesis (`cutFold_of_branchPair_no_closure`); the
  off-universe closure is pinned exactly — determined on `sub a`, equal to the
  full `sub c` closure, sufficient, not necessary, and not a function of the
  row's shape data (`offSub_boundary`, `offSub_closure_independent`).
- `Scripture.Vedic.GbMDLLeafSeq4` (Layer 3, 1114 lines): the closed form
  `CutFree T Γ Δ k` — a budget-indexed cut-free search with one constructor
  per root rule and the discipline compiled into the contexts — characterizes
  exactly the cut-free derivations whose tails lie in the alphabet
  (`cutFree_iff_deriv_le`, both directions including the previously open
  completeness direction `cutFree_complete`); the criterion over
  one-implication contexts becomes settled iff a tail principal, a leaf test,
  or the bounded search (`settled_iff_tail_or_leaf_or_cutFree`); the settled
  counterexample satisfies the new disjunct while failing the other three
  (`sq_criterion_only_cutFree`), the canonical residual fails it
  (`hard_cutResidual_leaf_cutFree`), and the split is decidable
  (`settled_decidable_frag1`).

## [0.2.28] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLBranchBuild` (Layer 3, 1362 lines): the two branch
  obligations are exactly their derivational core — validity of the branch
  sequent, cut-free and saturated at rank zero on every inhabited row — plus
  the two tail-closure groups (`leftBranch_content`,
  `leftBranchCore_nil_iff_sValid`); six context shapes close the cut-root fold
  at rank `k` for every component (`cutFold_of_bot_mem`, `cutFold_of_atom_mem`,
  `cutFold_of_atom_right_mem`, `cutFold_of_sT_bot_mem`, `cutFold_of_atom_eq`,
  `cutFold_of_selfImp_mem`); every route through `Q` costs exactly the
  off-`sub a` closure (`cutFold_of_q_closure`); the rank-zero refutation is
  unrealizable at an inhabited row (`not_satClS_distinguished`).
- `Scripture.Vedic.GbMDLDeepBranch` (Layer 3, 755 lines): the escape branch is
  the row's own premise — free, but the uniform branch-to-fold construction is
  the cut on `a` itself, of rank exactly the successor
  (`escapeBranch_of_row`); the root-use shapes are theorems at the row's own
  rank (`impRFold_of_usesRoot`, via the component cuts); the ranked deep-use
  residual is exactly its strictly-deep part
  (`rankedDeepUseFoldResidual_iff_rankedStrict`); the residual is a theorem
  unconditionally wherever `S` avoids the target's subformula universe
  (`impRFold_of_avoid_univ`).
- `Scripture.Vedic.GbMDLLeafSeq3` (Layer 3, 1322 lines): the disciplined
  implication leaf closes exactly when `⊥ ∈ Γ`, the cut atom sits in `Γ`, or
  `atom u ∈ Γ` with `atom u` already in an explicit tail
  (`exists_cutfree_singleton_imp_disciplined_iff`); the criterion extends to
  both principals in the one-implication fragment with a decidable split
  (`settled_iff_tail_or_leaf_frag2`, `settled_decidable_frag2`); settled is
  exactly the existence of a disciplined cut-free reconstruction of smaller
  weight, for arbitrary contexts (`settled_iff_disciplined_cutfree`),
  collapsing over atomic `Γ`.

## [0.2.27] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLTargetRank` (Layer 3, 527 lines): the rank drop — a
  rank-`k` component-avoiding derivation of the fold's target yielding a
  rank-zero one — follows from the component-carrying cut-elimination step
  (`targetRankDrop_of_satClSStep`) and, with the carried input closure, yields
  the deep-use residual exactly (`deepUseFoldResidual_of_satClSStep_of_inputSatCl`);
  unconditionally it holds when the component is disjoint from the target's
  subformula universe (`foldTargetTransfer_drop_of_avoid_univ`), at the empty
  component, and at the bottom and initial leaf targets, while every
  counterexample must have positive rank and meet that universe.
- `Scripture.Vedic.GbMDLEssentialRoot` (Layer 3, 1200 lines): the
  implication-left-root shape's fold at rank `k` is exactly its two branch
  obligations — tail-disciplined derivations of `x :: Γ ⊢ y :: c :: Δ` and
  `x :: c :: Γ ⊢ y :: Δ` (`foldLeft_of_leftBranch`, `foldRight_of_rightBranch`,
  closed converse `leftBranch_of_foldLeft_closed`); the branch sequents are
  necessary in every root shape (`leftTail_of_cutFold`); the row supplies the
  tail closure on `sub a` (`noCopy_Q_of_mem_sub_a`); the root-use census pins
  implication use at the two implication rules only; the frontier instance
  satisfies both branches while failing the old closure (`es_frontier`).
- `Scripture.Vedic.GbMDLLeafSeq2` (Layer 3, 1361 lines): identity completeness
  extends exactly one implication layer on the left
  (`exists_cutfree_frag1_iff`, via the hypothesis-closure relation), with the
  singleton right implication (`exists_cutfree_imp_right_iff`), the generalized
  leaf no-go (`no_cutfree_leaf_imp`), and the widened criterion
  (`settled_iff_tail_or_leaf_frag1`); the criterion is false beyond, by a
  kernel-checked counterexample over a self-implicational left context
  (`frag1_left_context_breaks_criterion`).

## [0.2.26] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLDeepUseTransfer` (Layer 3, 577 lines): the deep-use
  residual is exactly the rank-parameterized target transfer on the inhabited
  `→R` row shapes (`deepUseFoldResidual_iff_targetTransfer`); the rank-zero
  transfer implies it (`deepUseFoldResidual_of_rankZeroOnInhabited`) and the
  missing converse is exactly the rank drop; the data-free transfer premise is
  kernel-refuted at the fold's own target (`not_foldTransferAtAllTargets`) —
  valid and cut-free derivable, yet carrying no rank-zero `S`-avoiding
  derivation (`not_noCopyDerivable_refutedSegment`).
- `Scripture.Vedic.GbMDLCutEssential` (Layer 3, 1021 lines): the cut-root
  obligation is exactly its essential restriction
  (`cutFoldObligation_iff_essential`); the contraction side closes at rank `k`
  (`cutFold_of_mem_left`); the `→L`-root shape closes at rank `k` under the
  right-premise tail closure (`foldLeft_of_sImpL_root`) and unconditionally
  when `c ∈ sub a` (`cutFold_of_both_sImpL_roots_of_mem_sub`); the canonical
  cut route is pinned at exactly the successor rank
  (`scrk_cut_route_eq_of_rank_succ`), and an inhabited instance carries
  essential use with failing closures while the fold still holds at the row's
  rank (`es_instance`).
- `Scripture.Vedic.GbMDLLeafSeq` (Layer 3, 1301 lines): identity completeness
  on atomic sequents (`exists_cutfree_atomic_iff`), the atomic leaf no-go
  (`no_cutfree_of_atom_tail`), and the tail-alphabet criterion
  (`settled_iff_tail_or_leaf`) decide the hard-shape split as a bounded search,
  hence decidable (`settled_decidable`); the redundant tail and the
  exposed-principal member settle (`red_settled_leaf`, `self_settled`) and the
  tail-minimal member is a residual (`hard_cutResidual_leaf`).

## [0.2.25] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLDeepUseFold` (Layer 3, 780 lines): the essential use is
  not the obstruction — the deep-use fold's sequent is valid unconditionally
  (`sValid_escapeFold`), validity lifts to a cut-free saturated derivation at
  rank zero (`sder_cutfree_of_sValid`), the fold closes at the empty component
  at every rank (`deepUseFold_nil`) and at the cut formula in the left context
  for every component (`impRFold_of_mem_left`), and the root-use `→R` row
  reduces exactly to the cut-root obligation and the deep-use residual
  (`rootImpRRow_of_cutFold_deepUseResidual`); the remaining content is the
  `S`-avoiding tail discipline `NoCopyAll S`, kernel-checked strictly stronger
  than derivability (`not_noCopyDerivable_distinguished`).
- `Scripture.Vedic.GbMDLCutRoot` (Layer 3, 593 lines): the cut-root fold holds
  at its own rank when the inner cut is passive in the cut formula
  (`cutFold_of_passive`) and when the inner formula is the outer one
  (`cutFold_of_inner_eq`), with the exact dichotomy fold-or-essential-use
  (`cutFold_or_essential`), the missing ingredient implied whenever the inner
  formula sits in the outer's subformula closure (`cutFold_succ_of_sub`), and
  both fold premises always cut-free at rank zero (`foldPremises_rank_zero`).
- `Scripture.Vedic.GbMDLStripeSeven` (Layer 3, 754 lines): the settled/residual
  split inside the hard shape is proper and tail-sensitive — the exact
  cut-node criterion (`hardShape_settled_iff`), every member settled or
  residual-shaped (`hardShape_settled_or_residual`), the two sides meeting at
  one conclusion sequent (`same_conclusion_split`), every tail-minimal member a
  kernel-checked residual (`hardShapeMin_cutResidual`), and the redundant-tail
  member settled by a weight-three reconstruction (`red_settled`).

## [0.2.24] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLEscapeFold` (Layer 3, 680 lines): the escape fold is
  not a rank problem — erasure reaches the `→R` premise transitively and trims
  the cut formula out at the row's own rank (`impRFold_of_notUses`), while the
  escape construction is rank-inadequate by a lower bound (`escapeCut_scrk_eq`:
  every reduct it returns carries the cut's exact rank). The exact residual is
  `DeepUseFold` — an escape principal whose right premise essentially uses the
  cut formula — with an inhabited kernel-checked instance (`inst_row_instance`).

- `Scripture.Vedic.GbMDLCutFold` (Layer 3, 686 lines, 23 declarations): the
  `→L`-at-`a` root is a theorem at rank `k` (`rowReduct_R_sImpL_root`); the
  cut-root fold is exactly its two premise obligations (`cutFold_iff_premises`),
  the cut-on-`a` route costing exactly `k+1`, its one named ingredient at that
  rank kernel-shown independent of the row's data (`cf_no_left_closure`); the
  row rests exactly on the two parent-shaped folds
  (`rootImpRRow_of_residualFolds`).

- `Scripture.Vedic.GbMDLStripeSix` (Layer 3, 1453 lines): the redundant-free
  family at atom cut formulas is exactly `Settled` ∪ `HardShape` (`atom_case`),
  and `HardShape` contains a kernel-checked weight-ten residual
  (`hard_cutResidual`) — the unconditional rung at weight sum four is *false*,
  not merely unclaimed: every stripe beyond the third rung stops, permanently.

### Changed

- Figure labels and registry captions refreshed: the family is the settled
  union of the hard shape, whose named member is the weight-ten residual.

## [0.2.23] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLStripeFive` (Layer 3, 1066 lines): the obstructed family
  attacked on the leaf-rebuild device — a weight-≤2 premise is a unary rule over
  a leaf, and a leaf rebuilds at a smaller context (`refitRight`/`refitLeft`).
  All three bottom-headed shapes are settled by stripping the injected `⊥` from
  the premise tails and re-firing the root at the cut's own conclusion
  (`settled_of_sCut_botImpL`/`-botT`/`-botImpR`); the two-two pair settles
  whenever the cut formula is redundant in a conclusion context
  (`settled_of_pairTwoTwo_of_cut_redundant`); the family shrinks to
  `ObstructedFive` — exactly the two-two pairs with the cut formula in neither
  context (`obstructedFive_iff`) — with the rung restated on it, a residual of
  weight at most ten forcing premise weights two and two
  (`cutResidual_weights_at_ten_five`), and the open cut's rebuild kernel-checked
  a genuine cut-free reduct (`openCut_reduct_cutfree`).

- `Scripture.Vedic.GbMDLResidualRoot` (Layer 3, 992 lines, 54 declarations):
  the root-use `→R` row — `RootImpRRow`, built on the exact invariant
  conjunction (`rootImpR_invariants`) — closes its whole matrix around three
  folds (`rootImpRRow_of_folds`): the escape reduct when `x → y` is already in
  the right context (`rowReduct_of_mem_right`), the cut-root fold, or the direct
  reduct. The fold at the parent's principal is always available
  (`impRFold_self`), the escape classes (`⊤`, `p → p`) are theorems, the escape
  re-firing exists at the parent's own rank with the full tail
  (`escapeReduct_at_succ`), and the inhabited implication-free instance
  (`rootImpR_instance`) shows the escape principal may not exist. Remaining: the
  one-rank-step escape fold, the cut-root fold, or a direct reduct at the
  `→L`-at-`a` root.

### Changed

- Figure labels and registry captions refreshed: the obstructed family is now
  exactly the two-two pairs avoiding both contexts, the bottom heads settled,
  the root-use row one rank step wide.

## [0.2.22] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLResidual` (Layer 3, 16 declarations): the residual's
  `→R` row reduces to a shared-context splice — `SharedSplice`, sufficient
  for the row (`spliceStep_of_sharedSplice`) — and the splice is
  kernel-refuted as a *uniform* sufficient condition (`not_sharedSplice`: at
  the live-use counterexample the spliced derivant would be an undecidable
  atom-to-atom sequent), while the instance's own row conclusion still has a
  cut-free reduct (`sharedSpliceCounter_reduct`). The remaining live case is
  the root-use `→R`, where every explicit tail must avoid the cut formula.
- `Scripture.Vedic.GbMDLStripeFour` (Layer 3, 961 lines): the stripe ladder's
  fourth rung on the closable family — a leaf premise supplies exactly the
  weakening datum the premise's last rule needs (`settled_of_sCut_of_left_light_of_right_three`
  and the `ax`-premise row), every cut with premise-weight sum at most four
  is settled or in the named `Obstructed` family
  (`settled_or_obstructed_of_premise_sum_le_four`), the boundary is exact
  (`cutResidual_obstructed_of_weight_le_ten`: a residual of weight at most
  ten is obstructed, its shape pinned), the obstructed members are
  kernel-inhabited (`obstructed_openCut`, the `⊥`-head witnesses), and on the
  closable family every residual weighs at least eleven
  (`cutResidual_weight_ge_eleven_of_not_obstructed`).
- The figure labels and registry captions refreshed to the reduction and the
  floor of ten; the floor-ten reference constant registered.

### Changed

- The roadmap row and the frontier prose state the narrowed splice route and
  the fourth rung. **v0.2.22**.

## [0.2.21] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLFullElim` (Layer 3, 35 declarations): the full rank
  step is an exact equivalent reduction — `SatClSStep` for every rank holds
  iff every non-deletable essential cut admits a same-conclusion reduct of
  smaller rank (`satClSStep_all_iff_residualCut`) — assembled by strong
  induction on size (`satClSStep_of_cutDeletion`), with every row whose cut
  formula is not copied into a premise tail closed at maximal rank and no
  class hypothesis (`cutDeletion_of_left_sImpR` and its dual, the box and
  modal rows, both contractions); the deletion-class row carries
  `GbMDLInnermost`'s endgame into the reduction (`cutDeletion_of_delCut`),
  and the endforms compose on the residual
  (`gderiv_cut_elimination_of_residualCut`); the unconditional endgame is the
  semantic route, labeled as such (`gderiv_cut_elimination_semantic`).
- `Scripture.Vedic.GbMDLCutStripe` (Layer 3, 19 declarations): the weight-nine
  stripe is empty — every cut of weight at most nine is settled
  (`settled_of_weight_le_nine`), the residual floor moves to ten
  (`cutResidual_weight_ge_ten`), and the ladder rung that iterates the
  argument is proved once, in general form (`cutResidual_weight_ge_of_stripe`:
  if every cut with premise-weight sum at most `k` is settled, every residual
  weighs at least `k+7`). The weight-ten boundary is attained by the open cut
  (`openCut_at_ten`), settled through its supplied rebuild.
- The elimination-architecture figure `fig:elimination`: the three routes
  (commuting/merge, deletion, relocation), where each closes, and the two
  residual positions with their current attack routes.
- `GbMDLCutResidual`'s docstring record corrected: the stripe case split it
  left unmechanized is mechanized in `GbMDLCutStripe`.

### Changed

- The roadmap row and the frontier prose state the exact reduction and the
  new threshold. **v0.2.21**.

## [0.2.20] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLInnermost` (Layer 3, 2,246 lines): the deletion route
  closes the same-conclusion endgame on its own class. All twenty deletion rows
  are reproved with all three measures at once — rank at most the maximum of
  the two premises, cut count at most the sum (strictly below the node,
  `delCut_cutCount_lt`), size at most the maximum — with `SatClS` and every
  `NoCopy` obligation carried (`EraseData`, the twenty `*_sharp` rows), and an
  innermost-first strong induction on size runs the elimination: from the
  all-deletable class alone a same-conclusion reduct at every rank
  (`allDel_reduce`), the `SatClSStep` conclusion without the rank hypothesis
  (`allDel_step`), and syntactic cut elimination with no semantic ingredient
  (`gderiv_of_allDel`, `gderiv_of_allPassive`). The boundary is exact
  (`not_delCut_iff`), and the nested c=b witness — the derivation that refuted
  the merge-based recovery — is in the class and is eliminated
  (`gderiv_nested_parent`): the residual isolated in `GbMDLNestedCut` is a
  residual of the commuting proof of the rank step, not of the cut.
- `Scripture.Vedic.GbMDLImpRSplice` (Layer 3, 46 declarations): the right side
  of the merged-conclusion step is corrected, not closed. The literal
  `GbMDLCbB.ImpRSplice` is kernel-refuted (`impRSplice_false`): a live-use
  counterexample satisfies every hypothesis at rank one with no spliced
  premise, and the obstruction is characterized generally
  (`not_spliceBody_of_countervaluation` — one world satisfying the spliced
  left context and falsifying every non-component member of the merged
  context), so rule relocation cannot repair the route. The residual is
  repaired as `ImpRSpliceGen`, read off the merged context: sufficient for
  the `→R` row (`impRRow_of_ImpRSpliceGen`), strictly weaker than the literal
  form (`spliceGenBody_of_spliceBody`), closed in the passive case and at both
  leaf classes, with its live non-leaf case coinciding with the `→R` row of
  `SatClSStep`.
- `Scripture.Vedic.GbMDLCutResidual` (Layer 3): the residual is floored and
  emptied on a fragment. A residual is a lower bound — every cut-free
  empty-tailed proof of its conclusion is at least as heavy as the cut node
  (`cutResidual_lower_bound`); any inhabitant weighs at least the
  kernel-checked weight floor (`cutResidual_weight_ge_nine`) — everything
  lighter is settled — and `CutResidual` has no inhabitant at any
  `DerBounded 7` conclusion, a fragment strictly exceeding the closed class
  (`cutResidual_not_derBounded`, `settled_of_derBounded`,
  `derBounded_seven_nonclosed_rich`).
- A new frontier figure (`fig:frontier`): the deep-use case matrix, the
  Settled class with its two clauses and the open-cut rebuild, and the two
  named residuals, qualitative throughout.

### Fixed

- The docstring record in `GbMDLCbB`: the literal `ImpRSplice` is refuted, and
  the build-order route is the generalized splice.

## [0.2.19] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLDeepUse` (Layer 3, 1289 lines): the essential
  deep-use case attacked in the same-conclusion discipline — the
  first-rule dichotomy (`UsesRoot`/`UsesBelow`), the case matrix
  `RectLeft`/`RectRight` deleting every non-copying row outright and the
  copying rows exactly under passivity, the `4` row closing by deletion
  without the contextual inversion, the three obstructed rows
  kernel-named (the merged commutant loses the conjured component), and
  the descent `erase_first_deep` with rank non-increasing and the full
  invariant preserved.
- `Scripture.Vedic.GbMDLOpenCut` (Layer 3, 719 lines): the class
  `Settled` — every cut node either a closed cut or a rebuilt pair of
  strictly smaller weight — closed under every rule with the measured
  endgame (`cutfree_le_of_settled`, `gderiv_of_settled`); the
  variant-level open cut is settled through its two-node rebuild
  (`settled_sderOpenCut`, weight 2 < 10), so `relocation_gap` no longer
  blocks the class endgame; the exact residual `CutResidual` with the
  dichotomy `settled_or_residual`, no inhabitant constructed;
  `badCutFree_openCut` corrects the `Der`-level reading.

### Fixed

- `GbMDLPromote` §5's informal claim that the open cut lies outside
  `BadCutFree` is corrected: at the `Der` level the class transports
  (sequent property, proof irrelevance); the honest residual lives at
  the `SDer` nodes.

## [0.2.18] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLNonRoot` (Layer 3, 773 lines): the descent into
  non-root cuts closes unconditionally — `erase_first_passive` finds the
  first `Uses`-passive cut anywhere below the root by a size induction
  whose rebuilds keep explicit tails verbatim, erasing it with rank
  non-increasing and every `NoCopy` obligation preserved; the trace
  discipline generalizes (`noCopyAll_sub_of_traceOK`) and the five
  obligation principal clashes close with rank bound, `SatCl` and the
  component in hand (the six `*_trace` lemmas).
- `Scripture.Vedic.GbMDLPromote` (Layer 3, ~780 lines): the promotion of
  the four context-carrying children (`→R`, `→L`, `T`, `Cut`) built
  relative to an explicit weakening datum `CtxLe` — tails verbatim,
  every obligation transported as an iff — and the unconditional version
  kernel-refuted: `CtxLe` at every shell is equivalent to the shell's
  principal already occurring in its conclusion, which every introduction
  violates; no promotion sits above a cut; `openCut_boundary` pins the
  exact remaining shape.

### Changed

- Manuscript section 05 gains the frontier follow-up; section 09 and
  HANDOFF updated. Version 0.2.18.

## [0.2.17] — 2026-12-11

### Added

- `Scripture.Vedic.GbMDLCbB` (Layer 3, 1608 lines): the component-trace
  discipline closing the nested merge reducts unconditionally; every
  commutation proven component-lossy; the passive/essential dichotomy —
  passive cuts deleted by erasure with the same cut rank and full invariant,
  the essential cut isolated; the `→R` splice a theorem for passive
  premises; every trim sound.
- `Scripture.Vedic.GbMDLInputSat` (Layer 3, 1852 lines): the additive
  support closure (same conclusion, shape and rank preserved); the
  antitone-tail refutations; the slack witness and its correct rule-
  relocation witness; the generalized relocation operator with termination;
  the discharge calculus; and the unconditional class endgame
  (`gderiv_of_badCutFree`).

### Changed

- Manuscript section 05 gains the `thm:gbmdl-frontier` formalism;
  cut-elimination prose and figure labels updated to the dichotomy state;
  roadmap rows (09), TODO and HANDOFF updated. Version 0.2.17.

## [0.2.16] — 2026-12-10

### Added

- `Scripture.Vedic.GbMDLNestedCut` (Layer 3, 1372 lines): the nested-cut
  commutation shapes characterized exactly — the reduct is `SatCl` iff the
  sibling premise avoids the inner formula's whole subformula closure — with
  the component's non-derivability kernel-refuted, the two-component invariant
  `SatClS` closing both shapes when carried, its endgame transfer, and the
  c=b position kernel-obstructed in both directions.
- `Scripture.Vedic.GbMDLInput` (Layer 3, 802 lines): the input side
  decomposed exactly as single-cut admissibility for cut-free premises,
  equivalent to the saturated rank step plus the input closure; the
  rank-zero fragment syntactic; the identity-tail shortcut and both tail
  repairs kernel-refuted.

### Changed

- Manuscript section 05 gains the `thm:gbmdl-nested` and `thm:gbmdl-input`
  formalisms; the cut-elimination prose and both figure captions are
  rewritten to the characterized state; roadmap rows (09), TODO and HANDOFF
  updated. Version 0.2.16.

## [0.2.15] — 2026-12-10

The `SatStep` link is characterized exactly, the local route is refuted, and
the syntactic endgame is rerouted through the subformula-closure invariant.

### Added

- **The `SatStep` characterization** (`Scripture.Vedic.GbMDLSatStep`, 1044
  lines, kernel-checked, no sorries): `satStep_syntactic` proves that
  `SatStep` at every rank is *equivalent to cut elimination* for the
  saturated fragment (`satStep_zero_iff` — even the rank-zero instance is
  cut elimination), so no cheaper discharge exists; and the local
  single-formula invariant is kernel-refuted (`local_sat_preservation_false`
  with the `refL` countermodels) — the naive route is provably closed.
- **The corrected invariant `SatCl`**: closure over the cut formula's whole
  subformula set (`satCl_merge_iff`: a retained cut is `SatCl` exactly when
  both premises avoid `sub a`). Every principal clash's retained cuts are
  `SatCl`-closed (seven `*_satCl` theorems), and the induction delivers
  `SatClStep` with the syntactic endgame
  `gderiv_cut_elimination_of_satClStep` — no semantic lemma cited;
  `satClStep_of_satStep` (no loss) and `satClStep_iff_cutfree`.
- **New figure** `fig:elim-pipeline`: the syntactic cut-elimination
  architecture as a presence-gated pipeline (deep embedding → reification →
  saturation → all-ranks case matrix → cut-free endgame), with the `SatStep`
  link drawn on the export's state; the cut-obstruction figure's open panel
  is now outcome-conditional.

### Changed

- Manuscript section 05 gains the `thm:gbmdl-satcl` formalism and its
  cut-elimination prose is rewritten to the characterized state; roadmap
  rows (09), TODO and HANDOFF updated. Version 0.2.15.

## [0.2.14] — 2026-12-10

The saturated variant's full rank-step case matrix is proved for all ranks;
one syntactic link (`SatStep`) remains, isolated and supplied semantically.

### Added

- **The GbMDL saturated rank-step assembly** (`Scripture.Vedic.GbMDLCutElim`,
  1225 lines, kernel-checked, no sorries): the full heterogeneous case matrix
  `cutElim_all : ∀ k, CutElim k` — `ax`/`botL` outright, imp/imp by two
  retained subformula cuts (`impImp_reduce`), `4`/`T` through the variant's
  `sfour_st_clash` (`4`/`4` is not a principal pair in the non-cumulative
  calculus), the five obligation clashes at the merged boxed context, every
  non-principal pair by permutation, nested cuts with a retained cut; the
  saturated rank-zero base `sder_crk_zero`; and the endgame transports
  `gderiv_of_saturated` / `gderiv_of_deriv` (every derivable GbMDL sequent
  has a cut-free derivation), unconditional through the semantic
  `satStep_semantic`. The syntactic `SatStep` lemma — `NoCopy`-preservation
  of the retained subformula cuts — is stated, isolated and documented as
  the one remaining link.
- **Gate 4 round 9**: four fresh candidates (jubilee calendar identity,
  gāyatrī prosody recurrences, Barbara with an explicit countermodel,
  additive gematria laws), all anchors verified against the pinned shards,
  all four accepted by the gate — 18 records over 9 rounds, all converged.

### Changed

- The cut-obstruction figure now shows five proved groups (including the
  saturated route and the all-ranks case matrix) and the open panel points
  at `SatStep` rather than the built route; manuscript section 05 gains the
  `thm:gbmdl-cutelim` formalism and its prose is rewritten; roadmap rows
  (09), TODO and HANDOFF updated. Version 0.2.14.

## [0.2.13] — 2026-12-10

Both Mīmāṃsā completeness converses are closed, and the saturated-variant
route for GbMDL's syntactic cut elimination is built.

### Added

- **LPr⁺ completeness** (`Scripture.Vedic.LPrCompleteness`, kernel-checked,
  no sorries): validity transports from LPr⁺ frames to LKu⁺ frames
  (`valid_embed` over `forget`), the LKu⁺ canonical model supplies the
  derivation, and `deriv_erase` erases it back — all 18 constructors, the
  elective schemata mapping to LPr⁺ theorems (`deriv_k_dia` from (K) and
  necessitation). `completeness : Valid φ → Deriv φ`; the roadmap's LPr⁺
  converse is closed.
- **The GbMDL saturated variant** (`Scripture.Vedic.GbMDLSatVariant`, 981
  declarations' worth of kernel-checked content, no sorries): the `SDer`
  calculus with membership-parametric conclusions and explicit tail/subsat
  premises makes the `→L`/`→R`/`T`/`4` premises non-cumulative, so the two
  commutation principles the cumulative rank step needs — and the kernel
  refutes (`principal_copy_blocks`, `box_context_erasure_false`) — never
  arise at the rule level. The variant is derivability-equivalent to GbMDL
  (`deriv_iff`) and sound (`SDer.sound`); its obligation principal clashes
  (`smon_mon_clash`, `smon_d1_clash`, three D2 configurations) and the
  `4`/`T` clash (`sfour_st_clash`) close at cut rank `k+1`. The remaining
  rule-pair assembly (`CutElim (k+1)`) and `NoCopy`-preservation are
  documented build-ordered in the module docstring.
- **New figure** `fig:cut-obstruction`: the syntactic-cut-elimination record
  of GbMDL — kernel-checked territory, the two kernel-refuted commutation
  principles, and the now-constructed saturated-variant route — gated on
  declaration presence in the kernel export.

### Changed

- The deontic meta-theory matrix marks completeness proved for both LPr⁺
  and LKu⁺ (the LKu⁺ cell was stale at "open"); cover spacing defects fixed
  on measured extents; manuscript section 05's cut-elimination and
  LKu/LPr prose rewritten to the new state; roadmap rows (09), TODO and
  HANDOFF updated. Version 0.2.13.

## [0.2.12] — 2026-12-10

LKu⁺ completeness is proved end to end; GbMDL's rank step advances to the
assembly, with both candidate closing principles kernel-refuted.

### Added

- **LKu⁺ completeness** (`Scripture.Vedic.LKuCompleteness`, kernel-checked,
  no sorries): all eight frame conditions transfer to the URel-generated
  submodel (`classFrame_upO` … `classFrame_nonE`, assembling with
  `LKuInter.classFrame_inter` into `classFrame_LKuFrame`), the truth lemma
  `Sat (classFrame w0) (canonVal w0) φ w ↔ w.val.set φ` is proved by
  induction on `φ` via `class_reflects` and `URel_class_universal`, and
  `completeness` (`Valid φ → Deriv φ`) closes the chain. LPr⁺'s converse
  remains documented open.
- **`GbMDLCutRank`** (46 declarations over the shared `GbMDL` namespace): the
  TDer-reified rank-zero base closes (`tder_crk_zero`,
  `tder_multicut_rank_zero`) and all obligation-rule principal clashes reduce
  (`mon_mon_clash`, `mon_d1_clash`, three D2 configurations). The rank-step
  assembly is delivered conditionally (`step_of_cutElim`,
  `gderiv_of_cutElim`); both candidate closing principles — principal
  copying and boxed-context erasure — are kernel-refuted
  (`principal_copy_blocks`, `tder_strengthening_false`,
  `box_context_erasure_false`), so the naive permutation induction provably
  cannot close, and the Lellmann–Pattinson saturated-variant route remains
  the documented path.
- The deontic figure gains a "Syntactic cut · the 4/4 case" panel; the
  canonical-frame and canonical-model figures show all eight conditions
  closed on the generated submodel and the completeness chain fully solid.
- Cover and the three graphical abstracts redesigned (three-tier cover
  header, tiled theorem mosaic with layer bands, per-tradition layer-mix
  glyphs, print-size refinements).

### Changed

- Manuscript section 05's completeness-path section rewritten to the closed
  state; roadmap rows (09), TODO and HANDOFF updated.
## [0.2.11] — 2026-12-10

The `inter` condition closes; GbMDL's rank step gets its kernel-checked
reduction; the measure landscape gets its figure.

### Added

- **The `inter` frame condition is closed** (`Scripture.Vedic.LKuInter`, ten
  declarations, kernel-checked, no sorries): the `dia`-witness the standard
  proof wants is *derivable* from (AP1) and (AP3O) (`dia_and_mem_of_ob_top`),
  the condition's nonemptiness premise is redundant (`inter_hyp_redundant`),
  and the condition holds on the full canonical world set (`canonNo_inter`)
  and on the generated submodel (`classFrame_inter`). (AP6)'s `◊(φ∧ψ)`
  conjunct is likewise derivable, not an extra premise.
- **GbMDL rank-step reduction** (`GbMDLCutVariant`, fourteen declarations over
  the shared `Scripture.Vedic.GbMDL` namespace): the 4/4 principal cut clash
  reduces kernel-checked (`four_four_reduces`, `four_four_finish`) via the
  idempotence of the boxed context; the rank-zero base is generalized to the
  context-merging multicut (`gderiv_multicut_rank_zero`); the box instance of
  the contextual inversion is refuted (`four_context_box_not_invertible`);
  the premise-sharing shadow rule 4 is refuted as unsound
  (`premise_sharing_four_unsound`). The build order for the remaining rank
  step is in the module's docstring.
- **Reach-witness cut checker** (`Scripture.Core.Provenance.Menger`): `checkCutBy`
  states a cut's soundness against an explicit reachable set (source inside, target
  outside, one-pass closure over the edges), and `checkCutBy_sound` kernel-checks that
  this implies the blind-closure checker, via `le_reach_of_closed` and the closure
  monotonicity lemmas.
- **`fig:cutranks`** (`cutranks.png`): the measure landscape of cut elimination —
  the constant-measure impossibility for `Prop`-valued derivations against the
  reified `TDer` descent to the rank-zero strip.

### Changed

- The whole-corpus bundle remains certified via `Scripture.Islamic.Generated.CorpusFlow`
  (checked flow decomposition with explicit witness lists). The `IsnadCerts`-side
  reach-witness checker was upgraded to a boolean `List.all` closure (flat in the
  edge count, with a kernel-checked bridge from the witness form), and validity,
  disjointness and bounds are now emitted as explicit membership inversions; the
  cut check still exhausts the elaborator's recursion budget on the 231-element
  membership list, so that bundle stays in its own module.
- `evidence.py`'s theorem counter reads the kernel export instead of a line regex
  (the regex undercounted declarations with a preceding attribute line).
- Manuscript roadmap rows (05, 09), the canonical-frame figure and the HANDOFF/TODO
  open-work rows updated to the new state.

## [0.2.10] — 2026-12-09

Roadmap closure: the blocked items resolved to terminal states, round 8 of the
loop, and the counterexample census figure.

### Added

- **Round 8** (`data/gate4/loop/round8/`): two candidates accepted
  first-pass — the Daxue's eight-step chain as a type-level order with
  structural closure and a documented order-sensitivity countermodel
  (anchors at Daxue 1.1 and 1.2), and the Shijing's first stanza as a
  symmetric self-free pairing with the sufficiency of both virtues and
  explicit single-virtue insufficiency witnesses (anchors at Shijing 1.1 and
  1.5). All fourteen candidates across eight rounds converged.
- **`fig:panday-ghosh`** (`panday_ghosh.png`, data
  `data/stats/panday_ghosh.json`): the Cubical Agda port's census — nine
  theorems verified as stated, six false as stated, each with a
  counterexample and a corrected version.

### Changed

- The roadmap's blocked items resolved to terminal states (the owner
  delegated the license and scope calls): Kanseki closed as out of scope
  (no license stated anywhere; coverage carried by the licensed Chinese
  shards), the observed-calendar visibility model closed as out of scope
  (no certifying observational data; the structural band is mechanized),
  the Pāṇini remainder closed pending licensed accented sources, and the
  `inter` condition reclassified as open research — nothing external blocks
  it.

## [0.2.9] — 2026-12-09

Revision-loop round 7 and the release ladder.

### Added

- **Round 7** (`data/gate4/loop/round7/`): Itivuttaka 1's abandoning of greed
  as an understanding-entailment invariant over reachability (anchors at
  Iti 1:2 and Iti 1:3) and Mengzi 1:1's redirection from profit to
  benevolence and righteousness with profit-alone insufficiency carried as
  an explicit premise (anchors at Mengzi 1.1 and 1.2). All twelve candidates
  across seven rounds converged; the Mengzi pass was corrected once on an
  instance-inference error and accepted on revision.
- **`fig:release-ladder`** (`release_ladder.png`) and its generator
  `scripts/release_stats.py` (`data/stats/releases.json`): modules,
  theorems, tests and figures measured at each release tag — the module
  surface froze at the registrations, and the cadence since adds proofs and
  figures. New tests in `tests/test_release_stats.py`.

## [0.2.8] — 2026-12-09

Revision-loop round 6 and a coverage map of the library.

### Added

- **Round 6** (`data/gate4/loop/round6/`): two candidates accepted first-pass —
  Analects 1.1 as a joy that survives the disjunction of recognition (known
  or not, the joy holds; 人不知而不慍 as the not-resenting conditional) and
  MMK 1.1's eight negations as one conjunction over conditions. All ten
  candidates across six rounds converged.
- **`fig:coverage-matrix`** (`coverage_matrix.png`): every authored theorem

  counted by its top-level namespace and its audit layer — the coverage map
  of the library, in the statistics section.

## [0.2.7] — 2026-12-09

Revision-loop round 5: the loop's convergence rate gets its own figure.

### Added

- **Round 5** (`data/gate4/loop/round5/`): two candidates from verified shard
  openings — Yoga Sūtra 1.2's *nirodha* as an idempotent stilling whose
  every iterate after the first equals the first (anchor *yogaś
  cittavṛttinirodhaḥ* at YS 1.2) and Zhongyong 1's three-link definitional
  chain with the way's invariance marked two-sided — on the way nothing
  departs, and what departs was never on the way (anchor
  天命之謂性，率性之謂道，修道之謂教 at Zhongyong 1.1). Both accepted; all
  eight candidates across five rounds converged.
- **`fig:loop-convergence`** (`loop_convergence.png`): candidates by the
  round of acceptance — the loop closes each candidate the round its proof
  is right.

## [0.2.6] — 2026-12-09

Revision-loop round 4: the loop's full trajectory now has its own figure.

### Added

- **Round 4** (`data/gate4/loop/round4/`): two candidates from the verified
  shard openings — the Dhammapada's opening couplet as two same-shaped
  conditionals with non-crossing branches (`corrupted_yields_suffering`,
  `peaceful_yields_happiness`, `branches_do_not_cross`; anchor
  *Manopubbaṅgamā dhammā* at Dhp 1) and 1 Nephi 1:1's first-person
  attestation as a length-one chain, the transmission layer's shortest
  (`first_person_chain_length`, `hearsay_longer`, `one_is_minimum`; anchor
  "I, Nephi, having been born of goodly" at 1 Nephi 1:1). Both accepted; the
  first Nephi pass was rejected twice on proof errors and revised, the
  verdicts logged — the loop's behavior as documented.
- **`fig:loop-trajectory`** (`loop_trajectory.png`): one lane per candidate,
  one column per round, green discs for acceptances, red crosses for
  rejections, a ring at convergence, dashed rails through later rounds;
  embedded in the statistics section beside the loop paragraph.

### Fixed

- The TODO's ṇatva line: the non-adjacent-trigger scan (`natvaAux`'s armed
  state, `ramena`) was already mechanized in `Tripadi` — the item now reads
  as done; the real remaining gaps are 8.3.60–63 and accent, both requiring
  source texts not yet vendored.

### Tests

- 253 pass; the gates audit 15,057 declarations with no `sorryAx`.

## [0.2.5] — 2026-12-09

Gate-4 revision-loop round 3, with the loop plumbed into the figures.

### Added

- **Round 3 of the proposer-sees-verdicts loop** (`data/gate4/loop/round3/`):
  two new candidates proposed in light of round 2's verdicts — the oneness of
  Zech 14:9 read as the exclusion of a second (`oneness_excludes_second`,
  `oneness_iff_exclusion`, over the Trinitarian module's `Ousia` model) and
  the permission-conditionality of Q 2:102 (`harm_needs_permission`, the
  contraposition of the verse's own hypothesis). Both are accepted by the
  gate with their anchors verified against the pinned corpora; the loop
  reports all candidates converged.
- The loop's numbers now flow through the standard pipeline:
  `manuscript_vars.py` gains a `loop` section, GA2's Gate-4 stage reports the
  revision-loop line, and GA3's verdicts panel shows all four runs
  (hand-written, blind model, iterated model, revision loop). The statistics
  section describes the loop.

## [0.2.4] — 2026-12-09

Cover and graphical-abstract redesign, and the liturgical month-indexing.

### Changed

- **Cover** (`fig_cover`): a novel-findings strip with certification badges
  (from `data/novel_findings.yaml`, the certificate counts from
  `data/stats/mis.json`), and the openings strip now keeps only the corpora
  whose scripts render correctly on the running machine — the lines that
  would be dropped as mis-shaped leave no dead rows.
- **Graphical abstracts**: GA1's canvas is taller (the last row no longer
  clips), empty cells render nothing, and each cell's certified result is
  wrapped to three lines; GA2's pipeline cards no longer collide.

### Added

- **Liturgical month-indexing** (`Core/Calendar/HebrewMonths`, 8 new
  declarations): the civil month lengths rotate to begin at Nisan as a
  certified permutation (`liturgicalLengths_sum`), Nisan is 30 days in every
  one of the six year types (`nisan_always_full`), a leap year shifts Nisan's
  civil position from seventh to eighth (`nisan_leap_shift`), and the running
  first-of-month counts fill the year exactly (`monthStarts_last`,
  `monthStarts_head`), with `foldl_add_sum` as the general fold lemma. Four
  new formalization-map claims; the manuscript's calendar section states the
  mechanization and narrows the calendar open item to the visibility model.

### Tests

- 253 pass; the kernel gates audit 15,057 declarations with no `sorryAx`.

## [0.2.3] — 2026-12-09

Zero sorries: the library's last tracked open goal is retired, and the
manuscript highlights the project's novel findings.

### Changed

- **The eschaton carried as a hypothesis, not a `sorry`**
  (`Scripture.Biblical.Theology.Eschatology`). `revelation_22_20` — the
  repository's single tracked `sorry` since round 1 — is replaced by
  `Promise.witnessed`, an explicit premise argument (P-BIB-ESCHATON,
  reclassified open-goal → hypothesis in `docs/PREMISES.md`). The kernel now
  certifies the claim's logical status instead of faking a derivation:
  `promise_not_forced` (the promise is not logically forced — an empty
  time-frame refutes its universality), `promise_consistent` (it is
  satisfiable), and `come_lord_jesus` (the verse's maranatha response derived
  conditionally on the promise). `sorryAllowance` is empty and Gate 3 fails
  the build on any `sorryAx` anywhere; the gate reports
  "no sorryAx" at 15,043 audited declarations.
- The premise-discipline specification, the verification chapter, the
  premise-ledger supplement and the architecture chapter state the zero-sorry
  discipline; the cover's ledger stage and the figures adapt from data.

### Added

- **Novel-findings figure** (`fig:novel-findings`,
  `data/novel_findings.yaml` + `fig_novel_findings`): six finding-cards, each
  with its certification badge — the Panday–Ghosh counterexamples, Gödel's
  original inconsistency in plain K, Anselm's one-premise reduction, GbMDL's
  soundness/completeness/decidability, the 400 kernel-checked Menger
  certificates on 14,155 real sanad chains (counts formatted from
  `data/stats/mis.json`), and the zero-sorry eschaton. Referenced and
  enumerated in the introduction's contributions section.
- Three formalization-map claims for the new eschatology theorems.

### Tests

- 253 pass (98.6% branch coverage of `src/`); the ledger, premises and
  domain-facts guards updated to the zero-sorry world.

## [0.2.2] — 2026-12-08

Two merged rounds: the canonical-model machinery (PR #23) and the roadmap
closures (PR #24). 111 registered modules, 14,904 declarations audited by the
kernel gates, one registered axiom and one tracked sorry; 23 pinned corpora.

### Added

- **LKu⁺ canonical-model machinery** (issue #12). Lindenbaum's lemma
  (`Scripture.Vedic.Lindenbaum`), canonical-frame foundations
  (`Scripture.Vedic.LKuCanonical`) and the generated-submodel frame
  (`Scripture.Vedic.LKuCanonicalModel`) are kernel-checked with no `sorry`s.
  Completeness is reduced to the single `inter` condition
  (`completeness_of_inter`): its standard proof needs the `dia`-witness
  `∃ u, u(φ∧ψ)`, which the condition's own `∃ v, X v ∧ Y v` hypothesis does not
  determine for the canonical ∃⊆-neighborhood definition. The vendored JLLI
  paper (`data/upstream/jlli2023/`, CC BY 4.0) confirms the definitions but does
  not give the `inter` proof, so the gap stays documented open rather than closed
  by assumption.
- **Pāṇini** (`Scripture.Vedic.Tripadi3`, 31 theorems): the vārttika making
  8.4.45 obligatory before nasal suffixes, decided end-to-end (etat murāriḥ →
  etan murāriḥ); 8.2.36 ff., 8.4.4 ff. and 8.4.59 with 8.3.23 feeding; with
  flags off the module reproduces Tripadi2's outputs and traces on all 31
  regression strings. 8.2.66 ff. and 8.4.62 are recorded out of scope for the
  substitution abstraction, with reasons in the module docstring.
- **Calendars and prosody**: `Scripture.Core.Calendar.HebrewMonths` (11
  theorems — the keviah fixes the whole month pattern, month lengths sum to the
  year length, every month 29 or 30 days, AM 5785 anchor) and
  `Scripture.Vedic.PingalaSankhya` (7 theorems — saṅkhyā agrees with the meru
  and its rows sum to 2ⁿ over the prastāra; recitation time is additive).
- **GbMDL cut-elimination probe** (`Scripture.Vedic.GbMDLCutSynth`, 6
  theorems): rule 4's premise is never initial and stays non-invertible even
  when Δ = [], while impL/impR/T are invertible in the cut-free calculus — the
  naive permutative route is closed on kernel-checked ground and the semantic
  cut-admissibility argument stands.
- **Gate 4 iterated rounds** (`data/gate4/llm2/`): a proposer-sees-verdicts
  round with two revisions observed and two candidates accepted (the stride-11
  Hijri leap-window invariant with the 1446 AH anchor, and the shared Semitic
  root ḥ-d d of value 13 in both scripts); accepted material is registered as
  `Scripture.Generated.Gate4Iter1`.
- **Visualizations**: the cover gains a data-computed hero strip and a rounded
  theorem mosaic; the Sankey nodes are rounded; every Gate 4 figure carries all
  three runs (hand-written, blind model, iterated model).


## [0.2.1] — 2026-12-07

Incremental release carrying issue #11. No Lean module, declaration, theorem,
corpus or claim count changed, and the kernel invariants of §4 of `HANDOFF.md`
are unchanged from `0.2.0`; this release adds verification tooling only.

### Added

- **Gate 4 revision loops** (issue #11). A revision-loop harness
  (`src/gate4_loop.py`, with the thin CLI `scripts/gate4_loop.py`) drives a
  candidate through successive Gate 4 revisions, recording per-round convergence
  and a per-round summary. The demonstration committed under `data/gate4/loop/`
  genuinely converges rather than passing by construction: round 1 is rejected on
  a real citation error — its anchor quote is absent from the pinned
  `mishnah_berakhot` shard — and round 2 corrects the anchor against the pinned
  corpus and is accepted. A CI check and a unit-test suite for the new module
  accompany it.

### Kernel invariants (unchanged)

The registered axiom (`Scripture.Biblical.Theology.Creation.fiat_creation`), the
tracked sorry (`revelation_22_20`), the layer registration and the audited
declaration count are unchanged from `0.2.0`.

## [0.2.0] — 2026-12-07

First tagged and published release. `0.1.0` was the initial packaging version
and was never tagged or published; `0.2.0` is the first live release and cuts
from the verified `main` state.

### Added

- **Hijri calendar parameterisation** (issue #9). A `Scheme` structure
  parameterises the leap-pattern offset and the epoch. The offset-independent
  structural theorems — `daysBefore_split`, `yearLength`, `cycle` (30 years =
  10631 days for every offset) and `isLeap_periodic` — are proved generically.
  The Friday, Thursday and rotated schemes are instantiated; the Thursday-epoch
  anchor (1 Muḥarram 1 AH = Thursday 15 July 622 Julian, JDN 1948439) is
  verified by `decide`, not assumed. The closed-form inverse is documented as
  offset-14-specific rather than claimed generically.
- **Pingala row numbering.** `rowNo` with the mutual-inverse pair
  `rowNo_nasta` / `rowNo_uddista`, closing the 1-based row-numbering gap.
- **Pingala base-case verifications.** `matraWords_zero`, `matraWords_one`,
  `fib_small`, `matra_count_small`, and the meru boundary corollary
  `meru_beyond_diagonal`.
- **Hebrew month-gap arithmetic.** `conj_gap_identity` and
  `conjunction_gaps_month_sized`: consecutive mean conjunctions are always 29
  or 30 days apart (the ḥaser / kesidrah dichotomy).
- **Formalization map** extended to 207 claims, each registered against a real
  compiled declaration.
- **Roadmap issues #8–#17** scoping the remaining open work by tier.

### Changed

- Documentation synced to measured state: README, `docs/FINDINGS.md` and
  `docs/README.md` declaration / theorem / claim / test counts regenerated from
  `data/evidence.json`.
- Manuscript: a JDN shared-axis architecture note, a Hijri parameterisation
  note, and honest rescoping of the Pingala and calendar prose.

### Fixed

- CI `stats.py --check` staleness: `data/stats/declarations.jsonl` and
  `summary.json` regenerated so the kernel-gate audit matches the Lean sources.

### Kernel invariants (unchanged)

- 103 registered modules; exactly one registered axiom (`fiat_creation`);
  exactly one tracked `sorry` (`revelation_22_20`); zero unapproved axioms.

## [0.1.0] — initial packaging (never tagged)

Initial five-layer Lean 4 formalization: corpus shards, statistics, figures and
the manuscript pipeline. Never tagged or published; superseded by `0.2.0`.
