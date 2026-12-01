/- gate4
id: mimamsa-codana-laksana-dharma
tradition: vedic
debate: 'Jaimini PMS 1.1.2 — dharma is the beneficial purpose (artha) indicated by injunction (codanā); Śabara: the śyena is enjoined yet is not dharma because it is anartha, and perception cannot indicate dharma'
claimed_layer: 3
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- ref: PMS 1.1.2
  note: not in the pinned corpora
-/
import Scripture.Vedic.Mimamsa

/-!
# Pūrvamīmāṃsāsūtra 1.1.2 — *codanālakṣaṇo 'rtho dharmaḥ*

"Dharma is a purpose (*artha*) whose mark (*lakṣaṇa*) is injunction (*codanā*)."
Two conditions, both necessary:

1. **codanā** — dharma is indicated by a Vedic injunction; nothing else (in
   particular not perception, PMS 1.1.4) can indicate it;
2. **artha** — it is beneficial.  Śabara's commentary on this sūtra takes up the
   *śyena* ("one practising sorcery should sacrifice with the śyena"): it is
   enjoined, but it is *anartha*, since the harm it brings is prohibited
   (*na hiṃsyāt*), so it is not dharma.

**Model.** The library's norm base (`Scripture.Vedic.Mimamsa.norms`, worlds
0 = ordinary life, 1 = the *agnīṣomīya* animal rite, 2 = the *śyena*) supplies the
injunctions and the prohibition; `violations` decides sin with *lex specialis* for
duties.  Then:

* `codanaLaksana w`: some positive injunction (*vidhi*) applying at `w` prescribes
  what is done there;
* `artha w`: no norm is violated at `w`;
* `dharma w := codanaLaksana w && artha w`.

The kernel checks that the *agnīṣomīya* is dharma, the *śyena* is enjoined but not
dharma, ordinary life is blameless but not dharma, dharma holds exactly at the
*agnīṣomīya* (`dharma_iff`), and no function of the perceptible feature
(killing/harming) yields dharma (`perception_cannot_indicate_dharma`).  The
preference-based dyadic semantics of `Scripture.Core.Logic.Deontic` gives the same
verdict on the *śyena*: a conditional obligation that does not detach and is
"better not" done (`syena_codana_without_dharma`).
-/

namespace Gate4.LLM.MimamsaCodanaLaksanaDharma

open Scripture.Core.Logic.Deontic
open Scripture.Vedic.Mimamsa

/-- The positive injunctions (*vidhi*) of the norm base: all but the general
prohibition *na hiṃsyāt*, which heads the list. -/
def vidhis : List (Norm 3) := norms.tail

theorem vidhis_kinds : vidhis.map (·.kind) = [.nitya, .kamya] := by decide

/-- Indicated by injunction: some vidhi whose condition holds at `w` prescribes what
is done at `w`. -/
def codanaLaksana (w : Fin 3) : Bool := vidhis.any fun n => n.cond w && n.content w

/-- Beneficial (not *anartha*): no norm is violated at `w`. -/
def artha (w : Fin 3) : Bool := (violations norms w).isEmpty

/-- PMS 1.1.2. -/
def dharma (w : Fin 3) : Bool := codanaLaksana w && artha w

/-- The *agnīṣomīya*, an enjoined duty that restricts the prohibition, is dharma. -/
theorem agnisomiya_is_dharma : dharma 1 = true := by decide

/-- **Śabara on the śyena**: enjoined, but anartha, hence not dharma. -/
theorem syena_enjoined_not_dharma :
    codanaLaksana 2 = true ∧ artha 2 = false ∧ dharma 2 = false := by
  decide

/-- Ordinary life is blameless but not enjoined: artha without codanā is not dharma. -/
theorem ordinary_not_dharma :
    artha 0 = true ∧ codanaLaksana 0 = false ∧ dharma 0 = false := by
  decide

/-- Both marks are necessary for dharma. -/
theorem dharma_needs_both :
    ∀ w : Fin 3, dharma w = true → codanaLaksana w = true ∧ artha w = true := by
  decide

/-- In this model dharma holds exactly at the *agnīṣomīya*. -/
theorem dharma_iff (w : Fin 3) : dharma w = true ↔ w = 1 := by
  revert w
  decide

/-- **Perception cannot indicate dharma** (PMS 1.1.4).  The perceptible act — killing
or harming — is the same in the agnīṣomīya and the śyena, yet their dharma-status
differs, so no function of it yields dharma. -/
theorem perception_cannot_indicate_dharma :
    ¬ ∃ f : Bool → Bool, ∀ w : Fin 3, dharma w = f (killsOrHarms w) := by
  rintro ⟨f, hf⟩
  have h1 := hf 1
  have h2 := hf 2
  have e1 : dharma 1 = true := by decide
  have e2 : dharma 2 = false := by decide
  have k1 : killsOrHarms 1 = true := by decide
  have k2 : killsOrHarms 2 = true := by decide
  rw [e1, k1] at h1
  rw [e2, k2] at h2
  rw [← h1] at h2
  cases h2

/-- **The deontic reading agrees.**  The śyena injunction is a conditional obligation
given the desire to harm, it does not detach into an unconditional one, it is
"better not" done — and it is not dharma. -/
theorem syena_codana_without_dharma :
    Obl M syena desire = true ∧ Obl M syena top = false ∧ betterNot M syena top = true ∧
    dharma 2 = false :=
  ⟨syena_consistent.1, no_factual_detachment.2, syena_better_not, syena_enjoined_not_dharma.2.2⟩

end Gate4.LLM.MimamsaCodanaLaksanaDharma
