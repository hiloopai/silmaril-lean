module

public import Silmaril.Formats.Feather.V2.Mixed.Collection.Complete.Defs
import Silmaril.Proofs.Formats.Feather.V2.MixedCollectionComplete

/-! # Completeness of the collection reader

`readFileWith collection` reads every `WholeWireWith` witness over the
collection's record codecs, with exactly its table and slots. It needs:

* each entry complete on a codec-local admission predicate (`CompleteOn`);
* each entry `Named`, so that the slot the reader reads from the record is
  the witness's slot;
* every record of the file admitted by the entry its slot selects.

Soundness is not used. Success of `readFileWith` is not assumed. Runtime
acceptance is unchanged. The built-in LZ4_FRAME and ZSTD entries are complete
on `lz4Admitted` and `zstdAdmitted`. Uncompressed records need no admission. -/

public section

namespace Silmaril.Formats.Feather.V2.Mixed

open Silmaril Silmaril.Formats.Arrow Silmaril.Formats.Arrow.FileReader

theorem readFileWith_complete {collection : List CheckedRecordCodec}
    {admit : CheckedRecordCodec → RecordAdmission}
    (complete : ∀ checked ∈ collection, checked.CompleteOn (admit checked))
    {observation : ObservationLimits}
    (named : ∀ checked ∈ collection, checked.record.Named observation.ipc)
    {input : KBytes} {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (collection.map (·.record)) observation input table slots)
    (admitted : ∀ block ∈ wire.footer.blocks, ∀ rows codec checked,
      lookupChecked collection codec = some checked →
      checked.record.Wire input wire.schema.size wire.footer.fields block rows →
      admit checked input wire.schema.size wire.footer.fields block rows) :
    readFileWith collection observation input = .ok (table, slots) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.readFileWith_complete complete named wire
    admitted

theorem lz4Checked_complete (limits : Limits) : (lz4Checked limits).CompleteOn lz4Admitted :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.lz4Checked_complete limits

theorem zstdChecked_complete (limits : Limits) :
    (zstdChecked limits).CompleteOn (zstdAdmitted limits) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.zstdChecked_complete limits

theorem standardChecked_complete (limits : Limits) :
    ∀ checked ∈ standardChecked limits,
      checked.CompleteOn (standardAdmitted limits checked) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.standardChecked_complete limits

theorem standardChecked_named (limits : Limits) :
    ∀ checked ∈ standardChecked limits, checked.record.Named limits.observation.ipc :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.standardChecked_named limits

/-- The default collection: every witness over the default record codecs is
read with exactly its table and slots, when its LZ4_FRAME records pass the
body rope guard and its ZSTD records pass the ZSTD guards. -/
theorem readFileWith_standard_complete {limits : Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (standardRecordCodecs limits) limits.observation input table slots)
    (lz4 : ∀ block ∈ wire.footer.blocks, ∀ rows,
      (lz4Record limits).Wire input wire.schema.size wire.footer.fields block rows →
      lz4Admitted input wire.schema.size wire.footer.fields block rows)
    (zstd : ∀ block ∈ wire.footer.blocks, ∀ rows,
      zstdAdmitted limits input wire.schema.size wire.footer.fields block rows) :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.readFileWith_standard_complete wire lz4 zstd

/-- The ZSTD admission with the computed schema-name charge is the one with
the declarative bound. -/
theorem zstdAdmitted_iff (limits : Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) (block : FileBlock) (rows : List Row) :
    zstdAdmitted limits input schemaSize fields block rows ↔
      zstdFitted limits input schemaSize fields block rows :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.zstdAdmitted_iff limits input schemaSize
    fields block rows

theorem zstdChecked_complete_of_fits (limits : Limits) :
    (zstdChecked limits).CompleteOn (zstdFitted limits) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.zstdChecked_complete_of_fits limits

theorem readFileWith_standard_complete_of_fits {limits : Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (standardRecordCodecs limits) limits.observation input table slots)
    (lz4 : ∀ block ∈ wire.footer.blocks, ∀ rows,
      (lz4Record limits).Wire input wire.schema.size wire.footer.fields block rows →
      lz4Admitted input wire.schema.size wire.footer.fields block rows)
    (zstd : ∀ block ∈ wire.footer.blocks, ∀ rows,
      zstdFitted limits input wire.schema.size wire.footer.fields block rows) :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.readFileWith_standard_complete_of_fits wire
    lz4 zstd

theorem zstdAdmitted_iff_charged (limits : Limits) (input : KBytes) (schemaSize : Nat)
    (fields : List Field) (block : FileBlock) (rows : List Row) :
    zstdAdmitted limits input schemaSize fields block rows ↔
      zstdCharged limits input schemaSize fields block rows :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.zstdAdmitted_iff_charged limits input
    schemaSize fields block rows

theorem zstdChecked_complete_of_charge (limits : Limits) :
    (zstdChecked limits).CompleteOn (zstdCharged limits) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.zstdChecked_complete_of_charge limits

theorem readFileWith_standard_complete_of_charge {limits : Limits} {input : KBytes}
    {table : AbstractTable} {slots : List (Option Nat)}
    (wire : WholeWireWith (standardRecordCodecs limits) limits.observation input table slots)
    (lz4 : ∀ block ∈ wire.footer.blocks, ∀ rows,
      (lz4Record limits).Wire input wire.schema.size wire.footer.fields block rows →
      lz4Admitted input wire.schema.size wire.footer.fields block rows)
    (zstd : ∀ block ∈ wire.footer.blocks, ∀ rows,
      zstdCharged limits input wire.schema.size wire.footer.fields block rows) :
    readFileWith (standardChecked limits) limits.observation input = .ok (table, slots) :=
  Proofs.Formats.Feather.V2.MixedCollectionComplete.readFileWith_standard_complete_of_charge
    wire lz4 zstd

end Silmaril.Formats.Feather.V2.Mixed
