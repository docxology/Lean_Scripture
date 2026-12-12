import Lean

/-!
# Audit — layer registry and premise ledger allowances

The single source of truth for which module lives in which layer, which
custom axioms are registered confessional premises, and which declaration may
depend on `sorryAx`.  `docs/PREMISES.md` mirrors these lists for human readers;
`tests/test_premises_sync.py` checks that the two agree.
-/

namespace Scripture.Audit

open Lean

/-- Axioms built into Lean's foundations, allowed everywhere. -/
def standardAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

/-- Registered confessional premises admitted as kernel axioms (Layer 4 only). -/
def registeredAxioms : List Name := [`Scripture.Biblical.Theology.Creation.fiat_creation]

/-- Declarations allowed to depend on `sorryAx`: none, since v0.2.3 — the gate
fails the build on any `sorryAx` occurrence anywhere. -/
def sorryAllowance : List Name := []

/-- Module → layer.  Every `Scripture.*` module outside `Scripture.Audit` must appear here. -/
def layers : List (Name × Nat) := [
  -- L0: canon-parametric corpus
  (`Scripture.Core.Corpus.Tradition, 0),
  (`Scripture.Core.Corpus.Locus, 0),
  (`Scripture.Core.Corpus.PartialIso, 0),
  (`Scripture.Core.Corpus.SHA256, 0),
  (`Scripture.Core.Corpus.Blob, 0),
  (`Scripture.Core.Corpus.Generated.Sample, 0),
  (`Scripture.Core.Corpus.LookupMain, 0),
  (`Scripture.Biblical.Versification, 0),
  (`Scripture.Core.Calendar.JDN, 0),
  -- L1: grammars, morphology, recitation, combinatorial indices
  (`Scripture.Biblical.Morphology, 1),
  (`Scripture.Vedic.Panini, 1),
  (`Scripture.Vedic.Tripadi, 1),
  (`Scripture.Vedic.Tripadi2, 1),
  (`Scripture.Vedic.Tripadi3, 1),
  (`Scripture.Vedic.SandhiInternal, 1),
  (`Scripture.Judaic.SeferYetzirah, 1),
  (`Scripture.Christian.Computus, 1),
  (`Scripture.Judaic.Calendar, 1),
  (`Scripture.Core.Calendar.HebrewMonths, 1),
  (`Scripture.Judaic.Cycle, 1),
  (`Scripture.Islamic.Hijri, 1),
  (`Scripture.Islamic.HijriSchemes, 1),
  (`Scripture.Vedic.Pingala, 1),
  (`Scripture.Vedic.PingalaSankhya, 1),
  (`Scripture.Judaic.Gematria, 1),
  (`Scripture.Generated.Gate4Iter1, 1),
  (`Scripture.Islamic.Abjad, 1),
  (`Scripture.Christian.Isopsephy, 1),
  (`Scripture.Islamic.Tajwid, 1),
  (`Scripture.Chinese.Yijing, 1),
  (`Scripture.Oral.Ifa, 1),
  -- L2: transmission and apparatus graphs
  (`Scripture.Core.Provenance.Graph, 2),
  (`Scripture.Core.Provenance.Corroboration, 2),
  (`Scripture.Core.Provenance.Menger, 2),
  (`Scripture.Biblical.Apparatus, 2),
  (`Scripture.Biblical.Generated.ApparatusJohn, 2),
  (`Scripture.Islamic.Isnad, 2),
  (`Scripture.Islamic.Generated.IsnadCerts, 2),
  (`Scripture.Islamic.Generated.IsnadMIS, 2),
  (`Scripture.Islamic.Generated.CorpusFlow, 2),
  -- L3: executable deontic, ritual and legal semantics
  (`Scripture.Core.Logic.Horn, 3),
  (`Scripture.Core.Logic.Argumentation, 3),
  (`Scripture.Core.Logic.CF2, 3),
  (`Scripture.Core.Logic.Deontic, 3),
  (`Scripture.Islamic.Fiqh, 3),
  (`Scripture.Islamic.Faraid, 3),
  (`Scripture.Biblical.Levitical, 3),
  (`Scripture.Talmudic.Sugya, 3),
  (`Scripture.Talmudic.Kinyan, 3),
  (`Scripture.Talmudic.Middot, 3),
  (`Scripture.Vedic.Mimamsa, 3),
  (`Scripture.Vedic.BMDL, 3),
  (`Scripture.Vedic.GbMDL, 3),
  (`Scripture.Vedic.LPr, 3),
  (`Scripture.Vedic.LKu, 3),
  (`Scripture.Vedic.GbMDLCut, 3),
  (`Scripture.Vedic.Lindenbaum, 3),
  (`Scripture.Vedic.LKuCanonical, 3),
  (`Scripture.Vedic.LKuCanonicalModel, 3),
  (`Scripture.Vedic.GbMDLCutSynth, 3),
  (`Scripture.Vedic.GbMDLMulticut, 3),
  (`Scripture.Vedic.LKuInter, 3),
  (`Scripture.Vedic.GbMDLCutVariant, 3),
  (`Scripture.Vedic.GbMDLCutRank, 3),
  (`Scripture.Vedic.LKuCompleteness, 3),
  (`Scripture.Vedic.LPrCompleteness, 3),
  (`Scripture.Vedic.GbMDLSatVariant, 3),
  (`Scripture.Vedic.GbMDLCutElim, 3),
  (`Scripture.Vedic.GbMDLSatStep, 3),
  (`Scripture.Vedic.GbMDLInput, 3),
  (`Scripture.Vedic.GbMDLNestedCut, 3),
  (`Scripture.Vedic.GbMDLCbB, 3),
  (`Scripture.Vedic.GbMDLInputSat, 3),
  (`Scripture.Vedic.GbMDLNonRoot, 3),
  (`Scripture.Vedic.GbMDLPromote, 3),
  (`Scripture.Vedic.GbMDLDeepUse, 3),
  (`Scripture.Vedic.GbMDLOpenCut, 3),
  (`Scripture.Vedic.GbMDLInnermost, 3),
  (`Scripture.Vedic.GbMDLImpRSplice, 3),
  (`Scripture.Vedic.GbMDLCutResidual, 3),
  (`Scripture.Vedic.GbMDLFullElim, 3),
  (`Scripture.Vedic.GbMDLCutStripe, 3),
  (`Scripture.Vedic.GbMDLResidual, 3),
  (`Scripture.Vedic.GbMDLStripeFour, 3),
  (`Scripture.Vedic.GbMDLResidualRoot, 3),
  (`Scripture.Vedic.GbMDLStripeFive, 3),
  (`Scripture.Vedic.GbMDLEscapeFold, 3),
  (`Scripture.Vedic.GbMDLCutFold, 3),
  (`Scripture.Vedic.GbMDLStripeSix, 3),
 (`Scripture.Vedic.GbMDLDeepUseFold, 3),
 (`Scripture.Vedic.GbMDLCutRoot, 3),
 (`Scripture.Vedic.GbMDLStripeSeven, 3),
 (`Scripture.Vedic.GbMDLDeepUseTransfer, 3),
 (`Scripture.Vedic.GbMDLCutEssential, 3),
 (`Scripture.Vedic.GbMDLLeafSeq, 3),
 (`Scripture.Vedic.GbMDLTargetRank, 3),
 (`Scripture.Vedic.GbMDLEssentialRoot, 3),
 (`Scripture.Vedic.GbMDLLeafSeq2, 3),
 (`Scripture.Vedic.GbMDLBranchBuild, 3),
 (`Scripture.Vedic.GbMDLDeepBranch, 3),
 (`Scripture.Vedic.GbMDLLeafSeq3, 3),
 (`Scripture.Vedic.GbMDLStrictDeep, 3),
 (`Scripture.Vedic.GbMDLQFree, 3),
 (`Scripture.Vedic.GbMDLLeafSeq4, 3),
  -- L4: non-classical logics and doctrinal kernels
  (`Scripture.Core.Logic.Modal, 4),
  (`Scripture.Core.Logic.FDE, 4),
  (`Scripture.Core.Logic.Syadvada, 4),
  (`Scripture.Core.Logic.Intensional, 4),
  (`Scripture.Core.Logic.Syllogistic, 4),
  (`Scripture.Buddhist.Hetucakra, 4),
  (`Scripture.Stoic.Indemonstrables, 4),
  (`Scripture.Buddhist.Catuskoti, 4),
  (`Scripture.Jain.Saptabhangi, 4),
  (`Scripture.Jain.Nayavada, 4),
  (`Scripture.Chinese.Daxue, 4),
  (`Scripture.Buddhist.Paticcasamuppada, 4),
  (`Scripture.Sikh.Mulmantar, 4),
  (`Scripture.NavyaNyaya.Padartha, 4),
  (`Scripture.NavyaNyaya.Vyapti, 4),
  (`Scripture.Chinese.Mohist, 4),
  (`Scripture.Biblical.Theology.Ontological, 4),
  (`Scripture.Biblical.Theology.GodelOriginal, 4),
  (`Scripture.Biblical.Theology.Anselm, 4),
  (`Scripture.Biblical.Theology.FirstWay, 4),
  (`Scripture.Biblical.Theology.Trinity, 4),
  (`Scripture.Biblical.Theology.Creation, 4),
  (`Scripture.Biblical.Theology.Eschatology, 4),
  -- L4: port of Benzmüller (2026), premises as hypotheses
  (`Scripture.Biblical.Theology.Notes.EvilDerivable, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML1, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML1AndersonQuant, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML1inS4, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML1poss, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML2, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML2AndersonQuant, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML2inS4, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML2poss, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML2possInS4, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML3, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML3AndersonQuant, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML3inS4, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML3poss, 4),
  (`Scripture.Biblical.Theology.Notes.GoedelVariantHOML3possInS4, 4),
  (`Scripture.Biblical.Theology.Notes.HOMLinHOL, 4),
  (`Scripture.Biblical.Theology.Notes.HOMLinHOLonlyK, 4),
  (`Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4, 4),
  (`Scripture.Biblical.Theology.Notes.ModalFilter, 4),
  (`Scripture.Biblical.Theology.Notes.ScottVariantHOML, 4),
  (`Scripture.Biblical.Theology.Notes.ScottVariantHOMLAndersonQuant, 4),
  (`Scripture.Biblical.Theology.Notes.ScottVariantHOMLinK, 4),
  (`Scripture.Biblical.Theology.Notes.ScottVariantHOMLinS4, 4),
  (`Scripture.Biblical.Theology.Notes.ScottVariantHOMLposs, 4),
  (`Scripture.Biblical.Theology.Notes.ScottVariantHOMLpossInS4, 4),
  (`Scripture.Biblical.Theology.Notes.SurjectiveCantor, 4),
  (`Scripture.Biblical.Theology.Notes.TestsHOML, 4),
  (`Scripture.Biblical.Theology.Notes.TestsHOMLinS4, 4),
  (`Scripture.Biblical.Theology.Notes.ThereIsNoEvil1, 4),
  (`Scripture.Biblical.Theology.Notes.ThereIsNoEvil2, 4)]

def layerOf (m : Name) : Option Nat := (layers.find? (·.1 == m)).map (·.2)

end Scripture.Audit
