import Scripture.Audit.Gate
import Scripture.Core.Corpus.Tradition
import Scripture.Core.Corpus.Locus
import Scripture.Core.Corpus.PartialIso
import Scripture.Core.Corpus.SHA256
import Scripture.Core.Corpus.Blob
import Scripture.Core.Corpus.Generated.Sample
import Scripture.Core.Corpus.LookupMain
import Scripture.Biblical.Versification
import Scripture.Biblical.Morphology
import Scripture.Vedic.Panini
import Scripture.Vedic.Tripadi
import Scripture.Vedic.Tripadi2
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
import Scripture.Biblical.Levitical
import Scripture.Talmudic.Sugya
import Scripture.Talmudic.Kinyan
import Scripture.Vedic.Mimamsa
import Scripture.Vedic.BMDL
import Scripture.Core.Logic.Modal
import Scripture.Core.Logic.FDE
import Scripture.Core.Logic.Syadvada
import Scripture.Core.Logic.Intensional
import Scripture.Buddhist.Catuskoti
import Scripture.Jain.Saptabhangi
import Scripture.NavyaNyaya.Padartha
import Scripture.NavyaNyaya.Vyapti
import Scripture.Chinese.Mohist
import Scripture.Biblical.Theology.Ontological
import Scripture.Biblical.Theology.GodelOriginal
import Scripture.Biblical.Theology.Trinity
import Scripture.Biblical.Theology.Creation
import Scripture.Biblical.Theology.Eschatology

/-!
# Audit — gates executed on every build

Importing every content module and running the gates here makes Gates 0, 2
and 3 part of `lake build`: any violation fails the build.
-/

#scripture_dag_gate
#scripture_axiom_gate
