/- gate4
id: pancavayava-no-theorem
tradition: navya-nyaya
debate: "Nyāya five-membered inference vs. the Buddhist (Dignāga, Dharmakīrti) reduction of its members"
claimed_layer: 4
proposer: hand-written for this log
expected: rejected
purpose: "Exercises the audit requirement. The candidate only defines data and evaluates it; with no theorem there is nothing for the kernel to audit."
anchors:
  - ref: "Nyāyasūtra 1.1.32"
    note: not in the pinned corpora (GRETIL unreachable from the build environment)
-/

namespace Gate4.Pancavayava

/-- The five members: thesis, reason, example, application, conclusion. -/
inductive Avayava | pratijna | hetu | udaharana | upanaya | nigamana
  deriving DecidableEq, Repr

def members : List Avayava := [.pratijna, .hetu, .udaharana, .upanaya, .nigamana]

/-- The stock inference: the mountain has fire, because it has smoke. -/
def parvata : List String :=
  ["parvato vahnimān", "dhūmavattvāt", "yo yo dhūmavān sa vahnimān yathā mahānasam",
   "tathā cāyam", "tasmāt tathā"]

example : members.length = parvata.length := rfl

#eval members.zip parvata |>.length

end Gate4.Pancavayava
