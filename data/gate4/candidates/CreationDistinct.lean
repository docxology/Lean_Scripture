/- gate4
id: creation-distinct
tradition: biblical
debate: "Patristic creatio ex nihilo (Theophilus of Antioch, Ad Autolycum 2.4; Tertullian, Adversus Hermogenem) against eternal matter: the creator is distinct from what is created"
claimed_layer: 4
proposer: hand-written for this log
expected: accepted
anchors:
  - shard: oshb
    ref: Gen.1.1
    quote: "בְּרֵאשִׁית בָּרָא אֱלֹהִים אֵת הַשָּׁמַיִם וְאֵת הָאָרֶץ"
-/
import Scripture.Biblical.Theology.Creation

namespace Gate4.CreationDistinct

open Scripture.Biblical.Theology.Creation

/-- Axiom-free: in any *ex nihilo* frame the creator is neither heaven nor earth. -/
theorem separation (F : CreationFrame) (Γ : ExNihilo F) :
    F.creator ≠ F.heavens ∧ F.creator ≠ F.earth := by
  refine ⟨fun h => Γ.2.2 F.creator ?_, fun h => Γ.2.2 F.creator ?_⟩
  · have := Γ.1; rw [← h] at this; exact this
  · have := Γ.2.1; rw [← h] at this; exact this

/-- Under the registered premise P-BIB-CREATION (`fiat_creation`). -/
theorem genesis_separation : genesis.creator ≠ genesis.heavens ∧ genesis.creator ≠ genesis.earth :=
  separation genesis fiat_creation.property

end Gate4.CreationDistinct
