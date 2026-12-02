module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Defs

/-! Bounded typed V5 files with BUFFER/ZSTD and append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta

open Zstd.Internal (Allowance)
open Values.Delta (Update)

structure Limits where
  typed : Values.Delta.Limits := {}
  body : BodyCompression.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

abbrev OpenError := Compressed.Delta.OpenError Zstd.OpenError

namespace Internal

def codec (limits : Limits) : Zstd.Limits :=
  ⟨limits.typed.many, limits.body, limits.physicalBytes⟩

def profile (limits : Limits) : Compressed.Profile Allowance BodyCompression.ExpandedBuffer Zstd.BodyError :=
  { Zstd.Internal.profile (codec limits) with
    footer := fun ipc => readZstdMixedValueFileFooterWith limits.body.schemaNameBytes ipc limits.typed.deltas }

def reservation (limits : Limits) :
    Compressed.Reservation Allowance Zstd.BodyError Zstd.Internal.Remaining Zstd.OpenError :=
  Zstd.Internal.reservation (codec limits)

abbrev PlannedUpdate (limits : Limits) := Compressed.Delta.Internal.PlannedUpdate (profile limits).parse Allowance

end Internal

abbrev Index (limits : Limits) := Compressed.Delta.Index (Internal.profile limits) limits.typed

/-- Check both footer vectors and reserve codec work before loading the
dictionary updates. Selected records use the final per-ID dictionaries. -/
def readIndex (limits : Limits) (input : KBytes) : Except OpenError (Index limits input) :=
  Compressed.Delta.readIndex (Internal.profile limits) (Internal.reservation limits) limits.typed input

abbrev Index.footer {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.footer index

abbrev Index.readBatchAt {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.readBatchAt index

abbrev Index.observe {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.observe index

abbrev UpdateWire (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} (plan : Internal.PlannedUpdate limits kinds frameLimits input)
    (event : Update) :=
  Compressed.Delta.UpdateWire (Internal.profile limits) (Zstd.BodyWire (Internal.codec limits)) plan event

namespace OpenError

@[match_pattern] abbrev indexed := @Compressed.Delta.OpenError.indexed Zstd.OpenError
@[match_pattern] abbrev lifecycle := @Compressed.Delta.OpenError.lifecycle Zstd.OpenError

end OpenError

namespace Internal

abbrev reserveUpdates (limits : Limits) {frameLimits : File.Limits} {input : KBytes} :=
  Compressed.Delta.Internal.reserveUpdates (parse := (profile limits).parse) (frameLimits := frameLimits)
    (input := input) (reservation limits)

abbrev readUpdate (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} :=
  Compressed.Delta.Internal.readUpdate (frameLimits := frameLimits) (input := input) (kinds := kinds) (profile limits)

abbrev UpdatesDecoded (limits : Limits) {kinds : List (Int × Arrow.FieldType)} {frameLimits : File.Limits}
    {input : KBytes} :=
  Compressed.Delta.Internal.UpdatesDecoded (kinds := kinds) (frameLimits := frameLimits) (input := input) (profile limits)

abbrev loadUpdates (limits : Limits) {frameLimits : File.Limits} {input : KBytes}
    {kinds : List (Int × Arrow.FieldType)} :=
  Compressed.Delta.Internal.loadUpdates (frameLimits := frameLimits) (input := input) (kinds := kinds)
    (profile limits) Zstd.OpenError.body

@[match_pattern] abbrev PlannedUpdate.mk (limits : Limits) := @Compressed.Delta.Internal.PlannedUpdate.mk (profile limits).parse Allowance

abbrev PlannedUpdate.original {limits : Limits} {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} (plan : PlannedUpdate limits kinds frameLimits input) :=
  Compressed.Delta.Internal.PlannedUpdate.original plan

abbrev PlannedUpdate.kind {limits : Limits} {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} (plan : PlannedUpdate limits kinds frameLimits input) :=
  Compressed.Delta.Internal.PlannedUpdate.kind plan

abbrev PlannedUpdate.declared {limits : Limits} {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} (plan : PlannedUpdate limits kinds frameLimits input) :=
  Compressed.Delta.Internal.PlannedUpdate.declared plan

abbrev PlannedUpdate.allowance {limits : Limits} {kinds : List (Int × Arrow.FieldType)}
    {frameLimits : File.Limits} {input : KBytes} (plan : PlannedUpdate limits kinds frameLimits input) :=
  Compressed.Delta.Internal.PlannedUpdate.allowance plan

@[match_pattern] abbrev UpdatesDecoded.nil (limits : Limits) := @Compressed.Delta.Internal.UpdatesDecoded.nil _ _ _ (profile limits)
@[match_pattern] abbrev UpdatesDecoded.cons (limits : Limits) := @Compressed.Delta.Internal.UpdatesDecoded.cons _ _ _ (profile limits)

end Internal

@[match_pattern] abbrev Index.mk (limits : Limits) := @Compressed.Delta.Index.mk _ _ _ (Internal.profile limits) limits.typed

abbrev Index.opened {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.opened index

abbrev Index.updates {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.updates index

abbrev Index.updateOrder {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.updateOrder index

abbrev Index.events {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.events index

abbrev Index.decoded {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.decoded index

abbrev Index.dictionaries {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.dictionaries index

abbrev Index.final {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.final index

abbrev Index.recordIndex {limits : Limits} {input : KBytes} (index : Index limits input) :=
  Compressed.Delta.Index.recordIndex index

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Zstd.Delta
