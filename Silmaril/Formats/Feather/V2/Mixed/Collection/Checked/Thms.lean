module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Checked.Defs
import Silmaril.Proofs.Formats.Feather.V2.MixedCollectionChecked

/-! # Checked reading over a record-codec collection: laws

* `readFileWith_sound`: with every checked record codec sound, a successful
  read is a `WholeWireWith` witness over the record codecs, with the reported
  slots.
* `lz4Checked_sound`, `zstdChecked_sound`, `standardChecked_sound`: the
  default checked codecs, which run `Lz4.readRecord` and `Zstd.readRecord`
  unchanged, are sound.
* `readFileWith_standard_iff`: on the default collection the dispatching
  reader and `Mixed.readFile` succeed together, with the same table and
  corresponding codecs. Each record is still read by its codec's existing
  reader, with that reader's own preflight and limits. -/

public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

theorem readSlot_ok {ipc : Arrow.Limits} {input : KBytes} {block : FileBlock}
    {slot : Option Nat} :
    readSlot ipc input block = .ok slot ↔ ∃ size,
      readEnvelope ipc input block.offset = .ok (.metadata size) ∧
        BodyCompression.readBodyCodec ipc (input.slice (block.offset + 8) size) = .ok slot :=
  Proofs.Formats.Feather.V2.MixedCollectionChecked.readSlot_ok

theorem readFileWith_sound {collection : List CheckedRecordCodec}
    (sound : ∀ checked ∈ collection, checked.Sound) {observation : ObservationLimits}
    {input : KBytes} {table : AbstractTable} {slots : List (Option Nat)}
    (read : readFileWith collection observation input = .ok (table, slots)) :
    Nonempty (WholeWireWith (collection.map (·.record)) observation input table slots) :=
  Proofs.Formats.Feather.V2.MixedCollectionChecked.readFileWith_sound sound read

theorem lz4Checked_sound (limits : Limits) : (lz4Checked limits).Sound :=
  Proofs.Formats.Feather.V2.MixedCollectionChecked.lz4Checked_sound limits

theorem zstdChecked_sound (limits : Limits) : (zstdChecked limits).Sound :=
  Proofs.Formats.Feather.V2.MixedCollectionChecked.zstdChecked_sound limits

theorem standardChecked_sound (limits : Limits) :
    ∀ checked ∈ standardChecked limits, checked.Sound :=
  Proofs.Formats.Feather.V2.MixedCollectionChecked.standardChecked_sound limits

theorem standardChecked_records (limits : Limits) :
    (standardChecked limits).map (·.record) = standardRecordCodecs limits := rfl

theorem readFileWith_standard_iff {limits : Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)} :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) ↔
      ∃ codecs, readFile limits input = .ok (table, codecs) ∧
        codecs.map BodyCodec.slot = slots :=
  Proofs.Formats.Feather.V2.MixedCollectionChecked.readFileWith_standard_iff

end Silmaril.Formats.Feather.V2.Mixed
