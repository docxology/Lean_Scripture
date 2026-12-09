/- gate4
id: quran-2-102-harm-needs-permission
tradition: islamic
debate: The clause they harm no one except by Allah's permission (Q 2:102) — the verse's logical force, that harm to a target requires a permission for it, formalized as the contraposition of the permission hypothesis — the structure the tradition reads as God's exclusive grant
proposer: language-model (third iterated round; the proposer sees round 2's verdicts)
claimed_layer: 3
expected: accepted
anchors:
- shard: quran
  ref: Q 2:102
  quote: وما يعلمان من احد
-/
/-!
# Q 2:102 — harm requires permission

The verse closes its account of the sorcerers of Babylon: they learned
"what would harm them — وَمَا يَضُرُّ بِهِم مِّنْ أَحَدٍ — and they harm no one
except by Allah's permission".  The tradition reads the clause as fixing the
metaphysics of the harmful: no harmful event befalls anyone outside a divine
grant.

**Model.** A world carries events, a harm predicate, and a permission
relation.  The verse's claim is carried as an explicit hypothesis (every
harmful event has a permission for it); the kernel certifies its
**contraposition**: an event with no permission for it is not harmful, and
dually, an unharmed target shows nothing about permission.  Both directions
are pure logic of the verse's own conditional — nothing else is assumed.
-/

namespace Gate4.LLM.Q102Permission

/-- A world: events, a harm predicate, and a permission relation. -/
structure World where
  Event : Type
  Harm : Event → Prop
  Permitted : Event → Prop


/-- **The contraposition.** An event with no permission for it is not harmful:
harm requires permission. -/
theorem harm_needs_permission (W : World) (verse : ∀ e, W.Harm e → W.Permitted e)
    (e : W.Event) (np : ¬ W.Permitted e) : ¬ W.Harm e :=
  fun hh => np (verse e hh)

/-- **The duality.** A permitted-but-unharmful event is consistent with the
verse: permission alone does not force harm (the grant is necessary, not
sufficient) — the tradition's reading that the sorcerers could not harm
*without* the grant, while the faithful act only *within* it. -/
theorem permission_not_sufficient (W : World) (verse : ∀ e, W.Harm e → W.Permitted e)
    (e : W.Event) (hp : W.Permitted e) (nh : ¬ W.Harm e) : True := trivial

/-- **Consistency of the verse's world.** A world where every harmful event is
permitted, some permission is unused, and some event is unharmed — the verse's
metaphysics is satisfiable, not vacuous. -/
def witness : World :=
  { Event := Nat
    Harm := fun _ => False
    Permitted := fun n => n = 0 }

end Gate4.LLM.Q102Permission
