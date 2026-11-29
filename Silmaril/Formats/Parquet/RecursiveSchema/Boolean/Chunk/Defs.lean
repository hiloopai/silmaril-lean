module

public import Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Schema.Defs
public import Silmaril.Formats.Parquet.RecursiveSchema.Repeated.PlainLeaf.Chunk.Defs

/-! The BOOLEAN specialization of the original uncompressed PLAIN carrier. -/

namespace Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk

@[expose] public section

open Repeated
open ListPath.Chunk (Sections State)

abbrev Limits := PlainLeaf.Chunk.Limits
abbrev Limits.payload (limits : Limits) : Repeated.Chunk.Limits := PlainLeaf.Chunk.Limits.payload limits
abbrev Error := PlainLeaf.Chunk.Error
abbrev CarrierFor := PlainLeaf.Chunk.CarrierFor .boolean
abbrev Carrier := @PlainLeaf.Chunk.Carrier .boolean
abbrev addressFor := PlainLeaf.Chunk.addressFor
abbrev address := @PlainLeaf.Chunk.address .boolean
abbrev bindFor := PlainLeaf.Chunk.bindFor .boolean
abbrev bind := @PlainLeaf.Chunk.bind .boolean
abbrev Decoded := PlainLeaf.Chunk.Decoded Bool
abbrev Decoded.absent (decoded : Decoded) : Nat := PlainLeaf.Chunk.Decoded.absent decoded
abbrev Decoded.close (decoded : Decoded) : Decoded := PlainLeaf.Chunk.Decoded.close decoded
abbrev mask := PlainLeaf.Chunk.mask
abbrev stored := PlainLeaf.Chunk.stored
abbrev decodeSlots := PlainLeaf.Chunk.decodeSlots Plain.decodeBoolean
abbrev decodeV1 := PlainLeaf.Chunk.decodeV1 Plain.decodeBoolean
abbrev decodeV2 := PlainLeaf.Chunk.decodeV2 Plain.decodeBoolean
abbrev decodePage := PlainLeaf.Chunk.decodePage Plain.decodeBoolean
abbrev SlotsWire := PlainLeaf.Chunk.SlotsWire Plain.decodeBoolean
abbrev SlotsWire.packed {plan : Plan} {suffix : Bytes} {start : State} {ceiling : Nat}
    {sections : Sections} {reps defs : List Nat} {decoded : Decoded}
    (wire : SlotsWire plan suffix start ceiling sections reps defs decoded) := wire.physical
abbrev V1Wire := PlainLeaf.Chunk.V1Wire Plain.decodeBoolean
abbrev V2Wire := PlainLeaf.Chunk.V2Wire Plain.decodeBoolean
abbrev DataWire := PlainLeaf.Chunk.DataWire Plain.decodeBoolean
abbrev ObservedPage := PlainLeaf.Chunk.ObservedPage Bool
abbrev ObservedPage.decoded (page : ObservedPage) : Decoded := PlainLeaf.Chunk.ObservedPage.decoded page
abbrev Observation := PlainLeaf.Chunk.Observation Bool
abbrev Observation.frames (observation : Observation) : List Page.Frame := PlainLeaf.Chunk.Observation.frames observation
variable {snapshot : Snapshot.Checked} {plan : Plan} {column group : Nat}

abbrev decodeFrames :=
  PlainLeaf.Chunk.decodeFrames (physicalType := .boolean) (snapshot := snapshot)
    (plan := plan) (column := column) (group := group) Plain.decodeBoolean

abbrev checkTotals :=
  @PlainLeaf.Chunk.checkTotals Bool .boolean snapshot plan column group

abbrev read :=
  PlainLeaf.Chunk.read (physicalType := .boolean) (snapshot := snapshot)
    (plan := plan) (column := column) (group := group) Plain.decodeBoolean

abbrev Chain :=
  PlainLeaf.Chunk.Chain (physicalType := .boolean) (snapshot := snapshot)
    (plan := plan) (column := column) (group := group) Plain.decodeBoolean

abbrev Wire :=
  PlainLeaf.Chunk.Wire (physicalType := .boolean) (snapshot := snapshot)
    (plan := plan) (column := column) (group := group) Plain.decodeBoolean

end

end Silmaril.Formats.Parquet.RecursiveSchema.Boolean.Chunk
