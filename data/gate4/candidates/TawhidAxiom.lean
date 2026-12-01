/- gate4
id: tawhid-axiom
tradition: islamic
debate: "Tafsir of sūrat al-Ikhlāṣ: aḥad as absolute oneness"
claimed_layer: 4
proposer: hand-written for this log
expected: rejected
purpose: "Exercises the premise ledger. Even at Layer 4 a confessional premise must be registered (Layers.lean, PREMISES.md, relative-consistency witness) before a theorem may use it."
anchors:
  - shard: quran
    ref: "Q 112:1"
    quote: "قُلْ هُوَ اللَّهُ أَحَدٌ"
-/

namespace Gate4.Tawhid

axiom Deity : Type
axiom allah : Deity
/-- The premise, smuggled in rather than registered. -/
axiom ahad : ∀ x : Deity, x = allah

theorem unique (x y : Deity) : x = y := (ahad x).trans (ahad y).symm

end Gate4.Tawhid
