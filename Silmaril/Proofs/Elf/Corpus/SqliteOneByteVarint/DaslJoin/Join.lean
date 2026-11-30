module

public import Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin.Defs
public import Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin.WireFixture
import Silmaril.Elf.Corpus.SqliteOneByteVarint.CallGraph.Thms
import Silmaril.Formats.Dasl.CallGraph.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin

open Silmaril.Elf.Corpus.SqliteOneByteVarint
open Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin
open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So (raw)
open Silmaril.Formats.Cbor Silmaril.Formats.Dasl Silmaril.Formats.Dasl.CallGraph

theorem theoremGraph_wf : theoremGraph.WF := by
  refine ⟨by decide, .cons_cons ?_ (.singleton _), .singleton _, by decide⟩
  change "va:0000000000010a40" < "va:00000000000117b0"
  rw [String.lt_iff_toList_lt]
  decide

set_option maxRecDepth 4096 in
theorem export_parses : Wire.parse? exportWire = some (toDasl ⟨theoremGraph, theoremGraph_wf⟩) := by
  let tree : Shallow Wire.Cid := toDasl ⟨theoremGraph, theoremGraph_wf⟩
  have noLinks : Drisl.links (Wire.toOrdered tree) = [] := rfl
  have valid : ∀ link ∈ Drisl.links (Wire.toOrdered tree), Wire.ValidLink link := by simp [noLinks]
  have bounded : (Wire.canonicalModel tree).Encodable :=
    @of_decide_eq_true _ (Wire.Bounds.value (Wire.canonicalModel tree)) rfl
  have exactBytes : (Wire.canonicalModel tree).encode.toByteArray = exportWire := rfl
  have parsed := (Wire.canonical_roundtrip tree valid bounded rfl).2
  rw [exactBytes] at parsed
  exact parsed

theorem export_decodes : wireDecode? exportWire = some ⟨theoremGraph, theoremGraph_wf⟩ := by
  rw [wireDecode?, export_parses]
  exact dasl_roundtrip _

theorem admitted_coverage {calls : List CallEvent} {call : CallEvent}
    (admitted : model.admits raw calls) (member : call ∈ calls) :
    model.inScope raw call = true ∧ theoremGraph.Covers (model.project call) := by
  obtain ⟨_, _, _, _, _, placement, image, entry, trace⟩ := admitted
  have same := List.mem_singleton.mp ((callTrace_prefix placement image entry trace).subset member)
  subst call
  exact ⟨rfl, ⟨_, .head _, rfl, rfl, .head _⟩⟩

theorem theoremGraph_refines (pin : ArtifactDigestMatches) : Refines theoremGraph model raw := by
  refine ⟨theoremGraph_wf, ?_, fun admits member _ => (admitted_coverage admits member).2⟩
  change theoremGraph.provenance = ⟨artifactDigest raw, modelId, scopeId⟩
  rw [show artifactDigest raw = artifactSha256 from pin]
  rfl

end Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.DaslJoin
