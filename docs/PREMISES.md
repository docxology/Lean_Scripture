# Premise registry (Layer 4)

Lean's kernel certifies derivability, Γ ⊢ φ. It never certifies the truth of Γ.
Every confessional, philosophical or interpretive premise that a Layer-4 result
depends on is registered here. Each premise has one of three forms:

- **hypothesis**: a premise passed as an explicit argument (a `structure` of
  axioms or a frame condition). It appears in the theorem's type, and
  `#print axioms` stays at Lean's foundational three. This is the default.
- **axiom**: a premise admitted as a kernel `axiom`. It is allowed only in
  Layer 4. It must come with a satisfiability witness, and it shows up in the
  `#print axioms` output of every theorem that uses it.
- **open-goal**: a statement admitted with `sorry`. The specification allows
  none (`sorryAllowance` is empty), so no row has this kind; it stays defined so
  the registry check refuses one.

The machine-readable counterpart is `lean/Scripture/Audit/Layers.lean`
(`registeredAxioms`, `sorryAllowance`). The build fails if any declaration uses
an axiom not listed there (`Scripture.Audit.Check`). `scripts/check_layers.py`
fails if this table and the Lean registry disagree on any **axiom** or
**open-goal** row. Foundational axioms (`propext`, `Quot.sound`,
`Classical.choice`) are allowed everywhere and are not premises in this sense.

| ID | Lean name | Kind | Statement | Used by | Satisfiability / containment |
|---|---|---|---|---|---|
| P-READING-HORN | `Scripture.Core.Logic.Consequence.Forces` | hypothesis | A valuation satisfies the selected implications and starting facts in a [reading](READINGS.md). | `verdict`, `separating_model`, `blocks_iff_hits`, `within_iff` | The least closure satisfies the premises. An intermediate round may still omit consequences. The all-true valuation also satisfies them. |
| P-READING-AVOT | `Scripture.Talmudic.Flour.stable_equivalence` | hypothesis | The two absence claims are equivalent and the positive propositions are stable under double negation. | `stable_equivalence` | Both propositions can be true. The proof `upgrade_iff_dne` exposes the cost of dropping stability in general. |
| P-ONT-SCOTT | `Scripture.Core.Logic.Modal.ScottAxioms` | hypothesis | Scott's A1–A5 (positivity, Godlikeness, essence, necessary existence) | `scott_T1`…`scott_modal_collapse`, `Ontological.*` | `scott_consistent` (a one-world model) |
| P-ONT-ANDERSON | `Scripture.Core.Logic.Modal.AndersonAxioms` | hypothesis | Anderson's emended axioms (1990) | `anderson_T1`…`anderson_T3`, `Ontological.god_necessarily_exists_anderson` | `anderson_avoids_collapse` (a two-world model) |
| P-FRAME-KB | `Scripture.Core.Logic.Modal.Symmetric` | hypothesis | Accessibility is symmetric | `scott_T3`, `scott_modal_collapse` | Any symmetric frame |
| P-FRAME-T | `Scripture.Core.Logic.Modal.Reflexive` | hypothesis | Accessibility is reflexive | `anderson_T2`, `anderson_T3` | Any reflexive frame |
| P-BIB-EXNIHILO | `Scripture.Biblical.Theology.Creation.ExNihilo` | hypothesis | Creation *ex nihilo* as a property of a frame | `in_the_beginning_conditional` | `exNihilo_satisfiable` |
| P-BIB-CREATION | `Scripture.Biblical.Theology.Creation.fiat_creation` | axiom | Some frame satisfies `ExNihilo` (Gen 1:1) | `genesis`, `in_the_beginning`, `creator_uncreated` | `exNihilo_satisfiable`: the axiom's type is inhabited, so admitting it is consistent relative to Lean's foundations |
| P-BIB-ESCHATON | `Scripture.Biblical.Theology.Eschatology.Promise.witnessed` | hypothesis | ∃ t, Christ returns at t (Rev 22:20), as an explicit premise argument | `come_lord_jesus` | `promise_not_forced` (not derivable) and `promise_consistent` (satisfiable) certify the claim's logical status; no `sorryAx` anywhere |
| P-TRIN-HOMOOUSIOS | `Scripture.Biblical.Theology.Trinity.Consubstantial` | hypothesis | All three hypostases are of one substance | `each_is_God`, `one_God` | Built-in `Quot.sound` only |
| P-TRIN-FILIOQUE | `Scripture.Biblical.Theology.Trinity.origin` | hypothesis | The Spirit proceeds from the Father (and the Son), as a Boolean parameter | `opposed_relations_need_filioque` | Both values are modeled |
| P-MIM-PREF | `Scripture.Vedic.Mimamsa.M` | hypothesis | Ranking: no desire ≺ efficacious rite ≺ abstention under desire | `syena_consistent`, `no_factual_detachment` | Explicit three-world model |
| P-FIQH-MADHHAB | `Scripture.Islamic.Fiqh.ptrans` | hypothesis | Whether *ghusl* also lifts minor impurity (madhhab parameter) | `ghusl_alone_depends_on_madhhab` | Both values are modeled |
| P-FIQH-NABIDH | `Scripture.Islamic.Fiqh.wineCases` | hypothesis | Intoxicating *nabīdh* is prohibited (majority view) | `illa_is_intoxication` | `underdetermined_with_two_cases` shows what the result rests on |
| P-ISNAD-MINAGE | `Scripture.Islamic.Isnad.linkVerdict` | hypothesis | Minimum hearing age (default 5) | `malik_shafii_ahmad_certified` | A parameter, not a constant |
| P-ISNAD-TAWATUR | `Scripture.Core.Provenance.Corroboration.grade` | hypothesis | The *tawātur* threshold (scholars propose 4, 5, 10, 12, 40, 70, …) | `intentions_gharib` | A parameter, not a constant |

## Rules

1. A Layer-4 theorem states its premises in its type, unless one of them is a
   registered **axiom** or **open-goal** above.
2. Adding a kernel axiom requires all three of the following:
   - an entry in this table;
   - an entry in `registeredAxioms`;
   - a satisfiability witness for the axiom's type.
3. A second `sorry` anywhere fails the build.
4. Layers 0–3 may use no premise of kind **axiom** or **open-goal**.
