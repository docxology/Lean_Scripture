import Notes.GoedelVariantHOML2
/-! ## ThereIsNoEvil1.lean (Figure 10 of [J75])
Importing Gödel's modified axioms from Figure 7 we can prove that necessarily there exists
no entity that possesses all non-positive (= negative) properties. -/

/-- An entity possessing all non-positive properties -/
def Evil (x : e) : σ := ∀ᵐ (φ : e → σ), ¬ᵐ(P φ) →ᵐ φ x

theorem NecNoEvil : ⌊□(¬ᵐ(∃ᴱ x, Evil x))⌋ :=
  fun _ v _ ⟨_, _, hE⟩ => hE (fun _ : e => ⊥ᵐ) (NegProps v).1
