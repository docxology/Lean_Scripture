namespace Candidate

private theorem secret : True := trivial

/-- A public theorem whose proof goes through the private helper. -/
theorem public_claim : True := secret

end Candidate
