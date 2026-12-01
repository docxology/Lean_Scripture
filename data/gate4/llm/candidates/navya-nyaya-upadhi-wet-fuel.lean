/- gate4
id: navya-nyaya-upadhi-wet-fuel
tradition: navya-nyaya
debate: Navya-Nyāya — smoke is pervaded by fire, but the inverse inference "it has smoke because it has fire" is defeated by the upādhi of contact with wet fuel (ārdrendhana-saṃyoga)
claimed_layer: 4
proposer: language-model subagent (single-shot, unverified)
expected: none
anchors:
- ref: Tarkasaṃgraha, anumāna (upādhi)
  note: not in the pinned corpora
-/
import Scripture.NavyaNyaya.Vyapti

/-!
# The *upādhi*: why fire does not prove smoke

The stock inference *parvato vahnimān dhūmāt* ("the mountain has fire, because it
has smoke") rests on the pervasion of smoke by fire (`Vyapti.smoke_pervaded_by_fire`).
The inverse, *dhūmavān vahneḥ* ("it has smoke, because it has fire"), is the
textbook case of a reason with an *upādhi*: contact with wet fuel
(*ārdrendhana-saṃyoga*) accompanies every case of smoke but not every case of fire
(the red-hot iron ball has fire and no wet fuel).

**Definition** (the standard Nyāya definition): an upādhi of the inference from
`h` to `s` *pervades the sādhya* (`vyapti s u`) and *does not pervade the reason*
(`¬ vyapti h u`).

* `upadhi_defeats`: an upādhi refutes the pervasion (if `h` were pervaded by `s`,
  `h` would be pervaded by `u`, by transitivity);
* `wetFuel_is_upadhi`, `fire_does_not_prove_smoke`, `iron_ball_deviation`: the
  inverse inference fails, with the iron ball as the deviation;
* `vyapaka_absence`, `iron_ball_no_smoke`: the absence of the pervader proves the
  absence of the pervaded — where wet fuel is absent, smoke is absent;
* `no_upadhi_of_vyapti`, `smoke_to_fire_has_no_upadhi`: a sound inference admits
  no upādhi;
* `qualified_reason_valid`: fire *qualified by* wet-fuel contact is a sound reason
  for smoke;
* `exists_upadhi_iff`: on the bare definition an upādhi exists exactly when
  pervasion fails, because the sādhya itself always qualifies
  (`sadhya_is_trivial_upadhi`).  The tradition therefore needs further
  restrictions on admissible upādhis; wet-fuel contact is not the trivial one,
  since it differs from smoke at the lake (`wetFuel_not_sadhya`).

In the model, wet fuel is in contact with the mountain fire, the kitchen hearth,
and the lake shore (damp driftwood, no fire); the iron ball has none.
-/

namespace Gate4.LLM.NavyaNyayaUpadhiWetFuel

open Scripture.NavyaNyaya.Vyapti

/-- Contact with wet fuel (*ārdrendhana-saṃyoga*). -/
def wetFuel : Occ := fun l => l == .mountain || l == .kitchen || l == .lake

/-- `u` is an upādhi of the inference from `h` to `s`. -/
def upadhi (u h s : Occ) : Prop := vyapti s u ∧ ¬ vyapti h u

/-- **An upādhi defeats pervasion.** -/
theorem upadhi_defeats (u h s : Occ) (hu : upadhi u h s) : ¬ vyapti h s :=
  fun hv => hu.2 (fun l hl => hu.1 l (hv l hl))

/-- Wet-fuel contact is an upādhi of "it has smoke, because it has fire". -/
theorem wetFuel_is_upadhi : upadhi wetFuel fire smoke := ⟨by decide, by decide⟩

/-- Hence fire does not prove smoke. -/
theorem fire_does_not_prove_smoke : ¬ vyapti fire smoke :=
  upadhi_defeats wetFuel fire smoke wetFuel_is_upadhi

/-- The red-hot iron ball: fire without smoke, a deviating reason. -/
theorem iron_ball_deviation : savyabhicara fire smoke := ⟨.ironBall, rfl, rfl⟩

/-- The absence of the pervader proves the absence of the pervaded. -/
theorem vyapaka_absence (u s : Occ) (hv : vyapti s u) (l : Locus) (hu : u l = false) :
    s l = false := by
  cases hs : s l
  · rfl
  · have h := hv l hs
    rw [hu] at h
    cases h

/-- No wet fuel at the iron ball, so no smoke there. -/
theorem iron_ball_no_smoke : smoke .ironBall = false :=
  vyapaka_absence wetFuel smoke wetFuel_is_upadhi.1 .ironBall rfl

/-- A sound inference admits no upādhi. -/
theorem no_upadhi_of_vyapti (h s : Occ) (hv : vyapti h s) (u : Occ) : ¬ upadhi u h s :=
  fun hu => upadhi_defeats u h s hu hv

/-- The stock inference from smoke to fire has no upādhi. -/
theorem smoke_to_fire_has_no_upadhi (u : Occ) : ¬ upadhi u smoke fire :=
  no_upadhi_of_vyapti smoke fire smoke_pervaded_by_fire u

/-- Qualifying the reason by the upādhi repairs the inference: fire in contact with wet
fuel is pervaded by smoke. -/
theorem qualified_reason_valid : vyapti (fun l => fire l && wetFuel l) smoke := by decide

/-- On the bare definition the sādhya itself is an upādhi whenever pervasion fails. -/
theorem sadhya_is_trivial_upadhi (h s : Occ) (hn : ¬ vyapti h s) : upadhi s h s :=
  ⟨fun _ hl => hl, hn⟩

/-- On the bare definition, an upādhi exists exactly when pervasion fails. -/
theorem exists_upadhi_iff (h s : Occ) : (∃ u, upadhi u h s) ↔ ¬ vyapti h s :=
  ⟨fun ⟨u, hu⟩ => upadhi_defeats u h s hu, fun hn => ⟨s, sadhya_is_trivial_upadhi h s hn⟩⟩

/-- Wet-fuel contact is not the trivial upādhi: it differs from smoke at the lake. -/
theorem wetFuel_not_sadhya : wetFuel .lake = true ∧ smoke .lake = false := ⟨rfl, rfl⟩

end Gate4.LLM.NavyaNyayaUpadhiWetFuel
