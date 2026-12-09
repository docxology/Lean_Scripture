/- gate4
id: yogasutra-1-2-mind-stilling
tradition: hindu
debate: The second sutra defines yoga as the stilling of the mind's fluctuations — formalized as an idempotent operation whose every iterate after the first equals the first, so a stilled state needs no second stilling
claimed_layer: 4
proposer: language-model (fifth iterated round; the proposer sees round 4's verdicts)
expected: accepted
anchors:
- shard: yogasutra
  ref: YS 1.2
  quote: yogaś cittavṛttinirodhaḥ
-/
/-!
# Yoga Sūtra 1.2 — the mind's stilling

"yogaś citta-vṛtti-nirodhaḥ" — yoga is the stilling of the mind's
fluctuations.  Read as an operation on states of mind, the stilling has the
shape the definition demands: once a state is stilled, stilling it again
changes nothing.  The formal content is small and exact:

1. **Idempotence.** `nirodha (nirodha s) = nirodha s` — the definition's
   hypothesis, stated as an explicit class so the kernel certifies what
   follows from it and nothing more.
2. **Convergence in one step.** Every iterate after the first equals the
   first: stilling twice, or n times, is stilling once.

The image of an idempotent map is its fixed-point set — that consequence is
pure set theory and is not claimed here; what the sūtra licenses is the
idempotence and its one-step consequence.  The YS's next sūtra ("then the
seer abides in its own nature", YS 1.3) is beyond this module: it is
recorded as the sūtra that follows, not formalized here.
-/

namespace Gate4.LLM.Yogasutra12MindStilling

/-- A stilling system: a type of mind-states and a stilling operation that
the Yoga Sūtra's definition makes idempotent. -/
class NirodhaSystem (State : Type) where
  nirodha : State → State
  nirodha_idempotent : ∀ s : State, nirodha (nirodha s) = nirodha s

/-- **Idempotence.** Restating the class hypothesis as a theorem for use. -/
theorem nirodha_idem {State : Type} [NirodhaSystem State] (s : State) :
    NirodhaSystem.nirodha (NirodhaSystem.nirodha s) = NirodhaSystem.nirodha s :=
  NirodhaSystem.nirodha_idempotent s

/-- The n-fold iterate of an endofunction, defined in place: the zero-fold
iterate is the identity, and the (n+1)-fold iterate is the stilling of the
n-fold one. -/
def iterate {State : Type} (f : State → State) : Nat → State → State
  | 0, s => s
  | n + 1, s => f (iterate f n s)

/-- **Convergence in one step.** Iterating the stilling `n` more times after
its first application adds nothing: every iterate from the first onward is
the first stilling. -/
theorem iterate_constant {State : Type} [NirodhaSystem State] (s : State)
    (n : Nat) : iterate NirodhaSystem.nirodha (n + 1) s = NirodhaSystem.nirodha s := by
  induction n with
  | zero => rfl
  | succ k ih => rw [iterate, ih, nirodha_idem]

end Gate4.LLM.Yogasutra12MindStilling
