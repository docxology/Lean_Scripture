import Scripture.Audit.Gate
import Scripture.Core.Corpus.Tradition
import Scripture.Core.Corpus.Locus
import Scripture.Core.Corpus.PartialIso
import Scripture.Core.Corpus.SHA256
import Scripture.Core.Corpus.Blob
import Scripture.Core.Corpus.Generated.Sample
import Scripture.Core.Corpus.LookupMain
import Scripture.Biblical.Versification
import Scripture.Core.Calendar.JDN
import Scripture.Biblical.Morphology
import Scripture.Vedic.Panini
import Scripture.Vedic.Tripadi
import Scripture.Vedic.Tripadi2
import Scripture.Judaic.SeferYetzirah
import Scripture.Christian.Computus
import Scripture.Judaic.Calendar
import Scripture.Islamic.Hijri
import Scripture.Vedic.Pingala
import Scripture.Judaic.Gematria
import Scripture.Islamic.Abjad
import Scripture.Christian.Isopsephy
import Scripture.Islamic.Tajwid
import Scripture.Chinese.Yijing
import Scripture.Oral.Ifa
import Scripture.Core.Provenance.Graph
import Scripture.Core.Provenance.Corroboration
import Scripture.Core.Provenance.Menger
import Scripture.Biblical.Apparatus
import Scripture.Biblical.Generated.ApparatusJohn
import Scripture.Islamic.Isnad
import Scripture.Islamic.Generated.IsnadCerts
import Scripture.Core.Logic.Horn
import Scripture.Core.Logic.Argumentation
import Scripture.Core.Logic.CF2
import Scripture.Core.Logic.Deontic
import Scripture.Islamic.Fiqh
import Scripture.Islamic.Faraid
import Scripture.Biblical.Levitical
import Scripture.Talmudic.Sugya
import Scripture.Talmudic.Kinyan
import Scripture.Talmudic.Middot
import Scripture.Vedic.Mimamsa
import Scripture.Vedic.BMDL
import Scripture.Vedic.GbMDL
import Scripture.Core.Logic.Modal
import Scripture.Core.Logic.FDE
import Scripture.Core.Logic.Syadvada
import Scripture.Core.Logic.Intensional
import Scripture.Core.Logic.Syllogistic
import Scripture.Buddhist.Hetucakra
import Scripture.Stoic.Indemonstrables
import Scripture.Buddhist.Catuskoti
import Scripture.Jain.Saptabhangi
import Scripture.Jain.Nayavada
import Scripture.Chinese.Daxue
import Scripture.Buddhist.Paticcasamuppada
import Scripture.Sikh.Mulmantar
import Scripture.NavyaNyaya.Padartha
import Scripture.NavyaNyaya.Vyapti
import Scripture.Chinese.Mohist
import Scripture.Biblical.Theology.Ontological
import Scripture.Biblical.Theology.GodelOriginal
import Scripture.Biblical.Theology.Anselm
import Scripture.Biblical.Theology.FirstWay
import Scripture.Biblical.Theology.Trinity
import Scripture.Biblical.Theology.Creation
import Scripture.Biblical.Theology.Eschatology
import Scripture.Biblical.Theology.Notes.EvilDerivable
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML1
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML1AndersonQuant
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML1inS4
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML1poss
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML2
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML2AndersonQuant
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML2inS4
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML2poss
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML2possInS4
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML3
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML3AndersonQuant
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML3inS4
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML3poss
import Scripture.Biblical.Theology.Notes.GoedelVariantHOML3possInS4
import Scripture.Biblical.Theology.Notes.HOMLinHOL
import Scripture.Biblical.Theology.Notes.HOMLinHOLonlyK
import Scripture.Biblical.Theology.Notes.HOMLinHOLonlyS4
import Scripture.Biblical.Theology.Notes.ModalFilter
import Scripture.Biblical.Theology.Notes.ScottVariantHOML
import Scripture.Biblical.Theology.Notes.ScottVariantHOMLAndersonQuant
import Scripture.Biblical.Theology.Notes.ScottVariantHOMLinK
import Scripture.Biblical.Theology.Notes.ScottVariantHOMLinS4
import Scripture.Biblical.Theology.Notes.ScottVariantHOMLposs
import Scripture.Biblical.Theology.Notes.ScottVariantHOMLpossInS4
import Scripture.Biblical.Theology.Notes.SurjectiveCantor
import Scripture.Biblical.Theology.Notes.TestsHOML
import Scripture.Biblical.Theology.Notes.TestsHOMLinS4
import Scripture.Biblical.Theology.Notes.ThereIsNoEvil1
import Scripture.Biblical.Theology.Notes.ThereIsNoEvil2

/-!
# Audit — gates executed on every build

Importing every content module and running the gates here makes Gates 0, 2
and 3 part of `lake build`: any violation fails the build.
-/

#scripture_dag_gate
#scripture_axiom_gate
