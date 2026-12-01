/- gate4
id: dhammapada-1-mind-precedes
tradition: buddhist
debate: 'Dhp 1 "mind precedes phenomena": the causal conditional (corrupted mind → suffering follows) and its contrapositive reading, versus the invalid converse and inverse'
claimed_layer: 4
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- shard: dhp
  ref: Dhp 1
  quote: Manopubbaṅgamā dhammā
-/
import Scripture.Core.Logic.Modal

/-!
# Dhammapada 1 — the conditional and its contrapositive

*Manopubbaṅgamā dhammā, manoseṭṭhā manomayā; manasā ce paduṭṭhena bhāsati vā
karoti vā, tato naṃ dukkham anveti, cakkaṃ va vahato padaṃ.*
"Mind precedes phenomena; mind is their chief, they are mind-made.  If one speaks
or acts with a corrupted mind, suffering follows one, as the wheel the foot of the
ox that draws the cart."  Dhp 2 is the twin verse: with a serene (*pasanna*) mind,
happiness follows "like a shadow that never leaves".

**Model.** A causal frame with a successor relation `causes`; "suffering follows"
is `box causes dukkha` from `Scripture.Core.Logic.Modal` — suffering at every
causal successor of the deed, as inescapable as the wheel behind the ox.  Dhp 1 is
taken as a premise schema (`Dhp1`), never as an axiom.

* `dhp1_iff_contrapositive`: Dhp 1 is equivalent to its contrapositive reading —
  if a deed has some causally possible outcome free of suffering, it was not done
  with a corrupted mind (the backward direction uses classical logic);
* `dhp1_not_converse`, `dhp1_not_inverse`: Dhp 1 does not license "suffering
  follows, so the mind was corrupted", nor "the mind was not corrupted, so no
  suffering follows" — suffering may have other conditions;
* `twin_verses_consistent`: Dhp 1 and Dhp 2 hold together in a model where both
  antecedents are instantiated and suffering and happiness exclude each other.
-/

namespace Gate4.LLM.Dhammapada1MindPrecedes

open Scripture.Core.Logic.Modal

/-- Dhp 1 as a premise: a deed (speech or action) done with a corrupted mind is followed
by suffering at every causal successor. -/
def Dhp1 {W : Type} (causes : W → W → Prop) (corrupt deed dukkha : W → Prop) : Prop :=
  ∀ w, corrupt w → deed w → box causes dukkha w

/-- Dhp 2 as a premise: a deed done with a serene mind is followed by happiness. -/
def Dhp2 {W : Type} (causes : W → W → Prop) (serene deed sukha : W → Prop) : Prop :=
  ∀ w, serene w → deed w → box causes sukha w

/-- Detachment: from a corrupted deed, suffering at any outcome. -/
theorem dhp1_detach {W : Type} {causes : W → W → Prop} {corrupt deed dukkha : W → Prop}
    (h : Dhp1 causes corrupt deed dukkha) (w : W) (hc : corrupt w) (hd : deed w)
    (v : W) (hv : causes w v) : dukkha v :=
  h w hc hd v hv

/-- **Contrapositive reading.** Dhp 1 holds iff every deed with a causally possible
suffering-free outcome was done without a corrupted mind. -/
theorem dhp1_iff_contrapositive {W : Type} (causes : W → W → Prop)
    (corrupt deed dukkha : W → Prop) :
    Dhp1 causes corrupt deed dukkha ↔
      ∀ w, deed w → dia causes (fun v => ¬ dukkha v) w → ¬ corrupt w := by
  constructor
  · intro h w hd hpos hc
    obtain ⟨v, hv, hnd⟩ := hpos
    exact hnd (h w hc hd v hv)
  · intro h w hc hd v hv
    apply Classical.byContradiction
    intro hnd
    exact h w hd (⟨v, hv, hnd⟩ : ∃ u, causes w u ∧ ¬ dukkha u) hc

/-- **The converse is not licensed**: suffering may follow a deed done without a
corrupted mind (one world, everything caused, nothing corrupted, suffering everywhere). -/
theorem dhp1_not_converse :
    ¬ ∀ (W : Type) (causes : W → W → Prop) (corrupt deed dukkha : W → Prop),
      Dhp1 causes corrupt deed dukkha → ∀ w, deed w → box causes dukkha w → corrupt w := by
  intro h
  exact h Unit (fun _ _ => True) (fun _ => False) (fun _ => True) (fun _ => True)
    (fun _ hc _ => False.elim hc) () trivial (fun _ _ => trivial)

/-- **Nor is the inverse**: an uncorrupted mind does not guarantee that suffering does
not follow. -/
theorem dhp1_not_inverse :
    ¬ ∀ (W : Type) (causes : W → W → Prop) (corrupt deed dukkha : W → Prop),
      Dhp1 causes corrupt deed dukkha → ∀ w, deed w → ¬ corrupt w → ¬ box causes dukkha w := by
  intro h
  exact h Unit (fun _ _ => True) (fun _ => False) (fun _ => True) (fun _ => True)
    (fun _ hc _ => False.elim hc) () trivial (fun hc => hc) (fun _ _ => trivial)

/-! ## The twin verses together -/

/-- States: a deed done with a corrupted mind, a deed done with a serene mind, and the
two fruits. -/
inductive St | corruptDeed | sereneDeed | pain | ease
  deriving DecidableEq, Repr

def causesS : St → St → Prop
  | .corruptDeed, .pain => True
  | .sereneDeed, .ease => True
  | .pain, .pain => True
  | .ease, .ease => True
  | _, _ => False

def corruptS : St → Prop
  | .corruptDeed => True
  | _ => False

def sereneS : St → Prop
  | .sereneDeed => True
  | _ => False

def deedS : St → Prop
  | .corruptDeed => True
  | .sereneDeed => True
  | _ => False

def dukkhaS : St → Prop
  | .pain => True
  | _ => False

def sukhaS : St → Prop
  | .ease => True
  | _ => False

/-- **Dhp 1 and Dhp 2 are jointly consistent**, non-vacuously (each antecedent is
instantiated) and with suffering and happiness mutually exclusive. -/
theorem twin_verses_consistent :
    Dhp1 causesS corruptS deedS dukkhaS ∧ Dhp2 causesS sereneS deedS sukhaS ∧
    corruptS .corruptDeed ∧ sereneS .sereneDeed ∧ (∀ s, ¬ (dukkhaS s ∧ sukhaS s)) := by
  refine ⟨?_, ?_, trivial, trivial, ?_⟩
  · intro w hc _ v hv
    cases w <;> cases v <;> first | trivial | exact False.elim hc | exact False.elim hv
  · intro w hs _ v hv
    cases w <;> cases v <;> first | trivial | exact False.elim hs | exact False.elim hv
  · rintro s ⟨h1, h2⟩
    cases s <;> first | exact False.elim h1 | exact False.elim h2

end Gate4.LLM.Dhammapada1MindPrecedes
