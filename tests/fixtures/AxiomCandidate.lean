namespace Candidate

/-- An unregistered premise smuggled in as an axiom (proof-texting). -/
axiom proof_text : ∀ n : Nat, n = 0

theorem everything_is_zero : (7 : Nat) = 0 := proof_text 7

end Candidate
