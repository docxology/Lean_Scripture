import Notes.GoedelVariantHOML3
/-! ## ThereIsNoEvil2.lean (Figure 11 of [J75])
Importing Gödel's modified axioms from Figure 8 we can prove that necessarily there exists
no entity that possesses all non-positive (= negative) properties. -/

/-- An entity possessing all non-positive properties -/
def Evil (x : e) : σ := ∀ᵐ (φ : e → σ), ¬ᵐ(P φ) →ᵐ φ x

/-- Necessarily there is no actual Evil-like being.  The article presents this derivation
(Figure 11) as succeeding from `Ax1Gen` and `Ax2a`; the AFP source closes it with `oops`, no
trusted tactic having replayed the sledgehammer proof.  Here is one: at any world `v`,
`Ax1Gen` makes the universal property positive (as the conjunction of `∅`), so by the
exclusivity in `Ax2a` the empty property is not positive, and an Evil-like being would have
to possess it. -/
theorem NecNoEvil : ⌊□(¬ᵐ(∃ᴱ x, Evil x))⌋ := fun _ v _ ⟨_, _, hE⟩ =>
  have htop : P (fun _ : e => ⊤ᵐ) v :=
    Ax1Gen (fun _ => ⊥ᵐ) (fun _ => ⊤ᵐ) v
      ⟨fun _ h => h.elim, fun _ _ _ _ => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  have hnb : ¬ P (fun _ : e => ⊥ᵐ) v := fun hb =>
    (Ax2a (fun _ => ⊥ᵐ) v).2 ⟨hb, (show (~ᵐ(fun _ : e => ⊥ᵐ)) = (fun _ : e => ⊤ᵐ) by
      funext x v; simp) ▸ htop⟩
  hE (fun _ => ⊥ᵐ) hnb
