import Lake
open Lake DSL

/-!
# Lean_Scripture

Five-layer (L0–L4) formalization of scriptural and philosophical-logical
traditions.  The package is Mathlib-free: every module builds on the Lean 4
core library alone, so a cold `lake build` stays fast and the axiom ledger is
not polluted by library-level choices.  The toolchain pin lives in
`lean-toolchain`.
-/
package «Scripture» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «Scripture» where
  globs := #[.andSubmodules `Scripture]

/-- Runtime reader for the packed corpus blob (`data/corpus/sample.bin`). -/
lean_exe «scripture-lookup» where
  root := `Scripture.Core.Corpus.LookupMain
