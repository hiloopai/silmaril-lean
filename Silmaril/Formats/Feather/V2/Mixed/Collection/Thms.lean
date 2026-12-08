module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Defs
import Silmaril.Proofs.Formats.Feather.V2.MixedCollection

/-! # Feather V2 mixed files over a record-codec collection: laws

* `lz4Record_iff`: the LZ4_FRAME point's record witness is exactly the
  generic record witness of `lz4Entry`.
* `ofEntry_named`, `zstdRecord_named`, `standard_named`: the record codecs
  built here name their own codec in the record's `compression` slot.
* `blockWireWith_slot`, `blockWireWith_unsupported`,
  `wholeWireWith_unsupported`: over named record codecs, a block's slot is the
  one its record names, and a record naming an id with no record codec has no
  witness.
* `wholeWire_iff`, `relWith_iff`, `rel_iff`: `Mixed.WholeWire`,
  `Mixed.RelWith allowed` and `Mixed.Rel` are the collection relations over
  the default collection (restricted to the allowed compressed codecs for
  `RelWith`). `Mixed.Defs` is unchanged. -/

public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

theorem lz4Record_iff {limits : Limits} {input : KBytes} {schemaSize : Nat}
    {fields : List Field} {block : FileBlock} {rows : List Row} :
    Nonempty (Lz4.RecordWire limits.lz4 input fields block rows) ↔
      (lz4Record limits).Wire input schemaSize fields block rows :=
  Proofs.Formats.Feather.V2.MixedCollection.lz4Record_iff

theorem ofEntry_named (entry : BodyCompression.CodecEntry) (body : BodyCompression.BodyLimits)
    (observation : ObservationLimits) :
    (RecordCodec.ofEntry entry body observation).Named observation.ipc :=
  Proofs.Formats.Feather.V2.MixedCollection.ofEntry_named entry body observation

theorem zstdRecord_named (limits : Zstd.Limits) :
    (zstdRecord limits).Named limits.observation.ipc :=
  Proofs.Formats.Feather.V2.MixedCollection.zstdRecord_named limits

theorem standard_named (limits : Limits) :
    ∀ record ∈ standardRecordCodecs limits, record.Named limits.observation.ipc :=
  Proofs.Formats.Feather.V2.MixedCollection.standard_named limits

theorem blockWireWith_slot {collection : List RecordCodec} {observation : ObservationLimits}
    (named : ∀ record ∈ collection, record.Named observation.ipc) {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {block : FileBlock} {rows : List Row}
    {slot : Option Nat}
    (wire : BlockWireWith collection observation input schemaSize fields block rows slot) :
    ∃ metadataSize, readEnvelope observation.ipc input block.offset =
        .ok (.metadata metadataSize) ∧
      BodyCompression.readBodyCodec observation.ipc
        (input.slice (block.offset + 8) metadataSize) = .ok slot :=
  Proofs.Formats.Feather.V2.MixedCollection.blockWireWith_slot named wire

theorem blockWireWith_unsupported {collection : List RecordCodec}
    {observation : ObservationLimits}
    (named : ∀ record ∈ collection, record.Named observation.ipc) {input : KBytes}
    {schemaSize : Nat} {fields : List Field} {block : FileBlock} {rows : List Row}
    {metadataSize codec : Nat}
    (envelope : readEnvelope observation.ipc input block.offset = .ok (.metadata metadataSize))
    (names : BodyCompression.readBodyCodec observation.ipc
      (input.slice (block.offset + 8) metadataSize) = .ok (some codec))
    (missing : lookupRecord collection codec = none) {slot : Option Nat} :
    ¬ BlockWireWith collection observation input schemaSize fields block rows slot :=
  Proofs.Formats.Feather.V2.MixedCollection.blockWireWith_unsupported named envelope names
    missing

theorem footer_eq {collection collection' : List RecordCodec} {observation : ObservationLimits}
    {input : KBytes} {table table' : AbstractTable} {slots slots' : List (Option Nat)}
    (w : WholeWireWith collection observation input table slots)
    (w' : WholeWireWith collection' observation input table' slots') :
    w.footer = w'.footer :=
  Proofs.Formats.Feather.V2.MixedCollection.footer_eq w w'

theorem wholeWireWith_unsupported {collection : List RecordCodec}
    {observation : ObservationLimits}
    (named : ∀ record ∈ collection, record.Named observation.ipc) {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (w : WholeWireWith collection observation input table slots) {block : FileBlock}
    (member : block ∈ w.footer.blocks) {metadataSize codec : Nat}
    (envelope : readEnvelope observation.ipc input block.offset = .ok (.metadata metadataSize))
    (names : BodyCompression.readBodyCodec observation.ipc
      (input.slice (block.offset + 8) metadataSize) = .ok (some codec))
    (missing : lookupRecord collection codec = none) : False :=
  Proofs.Formats.Feather.V2.MixedCollection.wholeWireWith_unsupported named w member envelope
    names missing

theorem RecordsWireWith.head {collection : List RecordCodec} {observation : ObservationLimits}
    {input : KBytes} {schemaSize : Nat} {fields : List Field} {blocks : List FileBlock}
    {observations : List (List Row)} {slot : Option Nat} {slots : List (Option Nat)}
    (wire : RecordsWireWith collection observation input schemaSize fields blocks observations
      (slot :: slots)) :
    ∃ block rows, block ∈ blocks ∧
      BlockWireWith collection observation input schemaSize fields block rows slot :=
  Proofs.Formats.Feather.V2.MixedCollection.records_head wire

theorem standard_eq (limits : Limits) :
    allowedRecordCodecs (fun _ => true) limits = standardRecordCodecs limits := rfl

theorem wholeWire_iff {limits : Limits} {input : KBytes} {table : AbstractTable}
    {codecs : List BodyCodec} :
    Nonempty (WholeWire limits input table codecs) ↔
      Nonempty (WholeWireWith (standardRecordCodecs limits) limits.observation input table
        (codecs.map BodyCodec.slot)) :=
  Proofs.Formats.Feather.V2.MixedCollection.wholeWire_iff

theorem relWith_iff {allowed : BodyCodec → Bool} {limits : Limits} {input : KBytes}
    {table : AbstractTable} :
    RelWith allowed limits input table ↔
      RelCollection (allowed .uncompressed) (allowedRecordCodecs allowed limits)
        limits.observation input table :=
  Proofs.Formats.Feather.V2.MixedCollection.relWith_iff

theorem rel_iff {limits : Limits} {input : KBytes} {table : AbstractTable} :
    Rel limits input table ↔
      RelCollection true (standardRecordCodecs limits) limits.observation input table :=
  Proofs.Formats.Feather.V2.MixedCollection.rel_iff

end Silmaril.Formats.Feather.V2.Mixed
