import Scripture.Vedic.Panini

namespace Candidate

open Scripture.Vedic.Panini

/-- A proposed derivation: *rāma + īśa → rāmeśa* (6.1.87 guṇa). -/
theorem rama_isa : sandhi "rāma" "īśa" = iast "rāmeśa" := by decide

end Candidate
