module

public import Silmaril.Formats.Feather.V2.Dictionary.Framing.Defs
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Framing.Metadata
import Silmaril.Proofs.Formats.Feather.V2.Dictionary.Framing.Coverage

/-! The [IPC file rules](https://github.com/apache/arrow/blob/9e5d6978e9acf372cc989aaaf94e863fe8582c90/docs/source/format/Columnar.rst#L1516-L1569)
require matching version, schema and custom metadata. This profile accepts
one little-endian Utf8 dictionary field, empty features and custom metadata.
It normalizes omitted names to empty, missing booleans to false and a missing
ID to zero. Both omitted and explicit signed Int32 index types are admitted.

Arrow recommends listing blocks in stream order and applies file deltas in
footer order. The native coverage check sorts only dictionary descriptors,
merges with records in footer order and requires contiguous aligned windows
ending at a modern EOS. Agreement of individual messages with these windows,
update roles, dictionary budgets, record headers and payloads remain separate. -/

public section

namespace Silmaril.Formats.Feather.V2.Dictionary.Framing

open Arrow (FileBlock EnvelopeWire)
open Arrow.Dictionary (DeltaFileFooter)
open Arrow.Dictionary.File.Internal (openFooter checkSchema checkEos)
open Arrow.Dictionary.File.Delta (physicalLayout)
open Arrow.Dictionary.File.Delta.Internal (checkLayout)
open Arrow.FileReader (FooterSpan BlocksFit)
open Temporal.Metadata (VectorAt)

variable {s input : KBytes} {t : V1.FBTable} {ipc : Arrow.Limits}
  {first count cap start size cursor : Nat} {f expected : Arrow.Dictionary.Field}
  {lim : Arrow.Dictionary.File.Limits} {span : FooterSpan input}
  {limits : Arrow.Dictionary.File.Delta.Limits} {foot : DeltaFileFooter}

/-- The bounded bodyless V5 message decodes the witnessed field. -/
theorem leading_eq (w : Leading ipc input size f) :
    Arrow.Dictionary.readSchema ipc (input.slice 16 size) = .ok f :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.leading_eq w

/-- A zero dictionary count refuses on the based route, even without records. -/
theorem no_base (w : CountAt ipc s t first 0) :
    Arrow.Dictionary.readDeltaFileFooter ipc cap s = .error (.unsupported .dictionary) :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.no_base w

/-- The first count guard needs no schema or descriptor words. -/
theorem delta_limit (w : CountAt ipc s t first (count + 1)) (short : cap < count) :
    Arrow.Dictionary.readDeltaFileFooter ipc cap s = .error (.limit .batches) :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.delta_limit w short

/-- A negative signed base extent or offset fails before any later descriptors. -/
theorem negative_base (w : FooterHead ipc s f count) (bound : count ≤ cap)
    (bad : NegativeBlock s w.first) :
    Arrow.Dictionary.readDeltaFileFooter ipc cap s = .error (.malformed .flatbuffer) :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.negative_base w bound bad

/-- The record cap follows all dictionary descriptors and precedes the record words. -/
theorem record_limit {base : FileBlock} {ds : List FileBlock}
    (w : FooterHead ipc s f ds.length) (bound : ds.length ≤ cap)
    (bs : BlocksAt s w.first (base :: ds)) (vec : VectorAt s w.root 3 24 8 first count)
    (short : ipc.batches < count) :
    Arrow.Dictionary.readDeltaFileFooter ipc cap s = .error (.limit .batches) :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.record_limit w bound bs vec short

/-- The embedded field and both vectors in their original order. -/
theorem footer_eq (w : FooterAt ipc s foot) (d : foot.deltas.length ≤ cap)
    (r : foot.records.length ≤ ipc.batches) :
    Arrow.Dictionary.readDeltaFileFooter ipc cap s = .ok foot :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.footer_eq w d r

/-- Both magic words, trailer, padding and native carrier guards determine the exact span. -/
theorem open_eq (w : Trailer lim input span) :
    openFooter lim input = .ok ⟨span, w.wire⟩ :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.open_eq w

/-- The file size guard precedes byte-tree and footer validation. -/
theorem wire_limit (short : lim.wireBytes < input.len) :
    openFooter lim input = .error .wireLimit :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.wire_limit short

/-- Room for EOS precedes normalized comparison of name, nullability, signed ID and ordered bit. -/
theorem schema_result (wf : input.wf = true) (w : Leading lim.ipc input size f) :
    checkSchema lim input start expected =
      if 16 + size + 8 > start then .error (.schema (.malformed .truncated))
      else if f ≠ expected then .error (.schema (.malformed .schemaOrder))
      else .ok (16 + size) :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.schema_result wf w

/-- Contiguous aligned physical coverage suffices for the native layout check. -/
theorem layout_eq (w : BlocksFit start cursor ((physicalLayout foot).map Prod.snd)) :
    checkLayout start cursor foot = .ok ⟨w⟩ :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.layout_eq w

/-- A witnessed first break gives the native error without checking any payload. -/
theorem layout_error {e : Arrow.Dictionary.File.Delta.OpenError} (bad : BreakAt start cursor (physicalLayout foot) e) :
    checkLayout start cursor foot = .error e :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.layout_error bad

/-- All descriptors occur with their original multiplicities in disjoint physical order. -/
theorem physical_order (w : BlocksFit start cursor ((physicalLayout foot).map Prod.snd)) :
    let blocks := (physicalLayout foot).map Prod.snd
    blocks.Perm (foot.base :: (foot.deltas ++ foot.records)) ∧
      blocks.Pairwise (fun a b => a.endOffset ≤ b.offset) :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.physical_order w

/-- The terminal check reads the actual continuation and zero size words. -/
theorem eos_iff (wf : input.wf = true) :
    checkEos lim input start = .ok () ↔ EnvelopeWire lim.ipc input.toList (start - 8) .eos :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.eos_iff wf

/-- A zero continuation word at the reserved cursor is a framing error. -/
theorem bad_marker (aligned : (start - 8) % 8 = 0) (room : start - 8 + 8 ≤ input.len)
    (zero : input.read (start - 8) 4 = 0) :
    checkEos lim input start = .error (.eos (start - 8) (.malformed .continuation)) :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.bad_marker aligned room zero

/-- Recover the exact dictionary vector used by Updates.preflight_eq and Payload.chain. -/
theorem vector (w : Trailer lim input span)
    (v : FooterAt lim.ipc (input.slice span.start span.length) foot) :
    ∃ u : Updates.FooterVector lim.ipc input (foot.base :: foot.deltas),
      u.span = span ∧ u.root = v.head.root ∧ u.first = v.head.first :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.vector w v

/-- The five native structural stages succeed on the same original carrier. -/
theorem structural (w : FileAt limits input foot) :
    openFooter limits.file input = .ok ⟨w.span, w.trailer.wire⟩ ∧
    Arrow.Dictionary.readDeltaFileFooter limits.file.ipc limits.deltas
      (input.slice w.span.start w.span.length) = .ok foot ∧
    checkSchema limits.file input w.span.start foot.field = .ok (16 + w.size) ∧
    checkLayout w.span.start (16 + w.size) foot = .ok ⟨w.fits⟩ ∧
    checkEos limits.file input w.span.start = .ok () :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.structural w

/-- Exact declared metadata and body windows for either vector, ending before EOS. -/
theorem windows (w : FileAt limits input foot) {b : FileBlock}
    (mem : b ∈ foot.base :: (foot.deltas ++ foot.records)) :
    let body := b.offset + b.metadataLength
    16 + w.size ≤ b.offset ∧ b.offset % 8 = 0 ∧
      8 ≤ b.metadataLength ∧ b.metadataLength % 8 = 0 ∧ b.bodyLength % 8 = 0 ∧
      b.endOffset + 8 ≤ w.span.start ∧
      (input.slice b.offset b.metadataLength).toList = (input.toList.drop b.offset).take b.metadataLength ∧
      (input.slice body b.bodyLength).toList = (input.toList.drop body).take b.bodyLength :=
  Proofs.Formats.Feather.V2.Dictionary.Framing.windows w mem

end Silmaril.Formats.Feather.V2.Dictionary.Framing
