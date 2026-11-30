module

public import Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin.Defs
public import Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin.WireFixture
public import Silmaril.Formats.Dasl.CallGraph.Thms
import Silmaril.Elf.Corpus.SqliteOneByteVarint.Thms
import Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin.Join

public section

namespace Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So (F raw)
open Silmaril.Formats.Dasl.CallGraph

/-- The adapter separately binds the downstream region to an executable span of the pinned ELF. -/
theorem region_codeAt (window : Window) : CodeAt F (region window).base (region window).bytes :=
  file_codeAt window

theorem theoremGraph_wf : theoremGraph.WF :=
  Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin.theoremGraph_wf

@[expose] def checkedGraph : CheckedGraph := ⟨theoremGraph, theoremGraph_wf⟩

/-- Parse the pinned wire to the exact DASL tree of the checked call graph. -/
theorem export_parses : Formats.Dasl.Wire.parse? exportWire = some (toDasl checkedGraph) :=
  Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin.export_parses

/-- Exact equality with the theorem graph, including provenance and all rows. -/
theorem export_decodes : wireDecode? exportWire = some checkedGraph :=
  Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin.export_decodes

/-- Every event of an admitted prefix lies in the window scope and is covered by the decoded graph. -/
theorem decoded_admitted_coverage {g : CheckedGraph} (decoded : wireDecode? exportWire = some g)
    {calls : List CallEvent} {call : CallEvent}
    (admitted : model.admits raw calls) (member : call ∈ calls) :
    model.inScope raw call = true ∧ g.val.Covers (model.project call) := by
  cases Option.some.inj (decoded.symm.trans export_decodes)
  exact Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin.admitted_coverage admitted member

/-- The checked graph decoded from the pinned wire refines the existing Open9 model,
given the whole-file digest identity. -/
theorem decoded_refines {g : CheckedGraph} (decoded : wireDecode? exportWire = some g)
    (pin : ArtifactDigestMatches) : Refines g.val model raw := by
  cases Option.some.inj (decoded.symm.trans export_decodes)
  exact Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin.theoremGraph_refines pin

end Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin
