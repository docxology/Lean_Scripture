import Scripture.Core.Logic.Syadvada

/-!
# Layer 4 — Anekāntavāda applied: the pot, and the seven *naya*s

The textbook derivation: a pot (*ghaṭa*) *exists* with respect to its own
substance, place, time and form (*sva-dravya-kṣetra-kāla-bhāva*); it *does not
exist* with respect to another's; and asserting both at once is *avaktavya*,
inexpressible.  Evaluated over these three perspectives, "the pot exists"
yields the seventh predication *syād asti nāsti avaktavya*.

The seven *naya*s (*naigama, saṃgraha, vyavahāra, ṛjusūtra, śabda,
samabhirūḍha, evaṃbhūta*) are provided as a standpoint type, so any
valuation over them is automatically classified into one of the seven *bhaṅga*s.

Layer: **L4**.
-/

namespace Scripture.Jain.Saptabhangi

open Scripture.Core.Logic.Syadvada

inductive Perspective | own | other | simultaneous
  deriving DecidableEq, Repr

def perspectives : List Perspective := [.own, .other, .simultaneous]

/-- "The pot exists", by perspective. -/
def potExists : Perspective → V3
  | .own => .t
  | .other => .f
  | .simultaneous => .u

/-- The pot argument yields the seventh *bhaṅga*. -/
theorem pot_all_three : bhanga perspectives potExists = some .allThree := by decide

/-- Restricted to the own-perspective, the pot simply *is* (*syād asti*). -/
theorem pot_own_only : bhanga [Perspective.own] potExists = some .asti := by decide

/-- The seven *naya*s. -/
inductive Naya
  | naigama | samgraha | vyavahara | rjusutra | sabda | samabhirudha | evambhuta
  deriving DecidableEq, Repr

def nayas : List Naya :=
  [.naigama, .samgraha, .vyavahara, .rjusutra, .sabda, .samabhirudha, .evambhuta]

theorem seven_nayas : nayas.length = 7 := rfl

/-- Every valuation over the *naya*s receives a *bhaṅga*. -/
theorem naya_classified (val : Naya → V3) : (bhanga nayas val).isSome = true :=
  bhanga_total nayas val (by simp [nayas])

end Scripture.Jain.Saptabhangi
