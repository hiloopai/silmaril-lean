module

public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Compressed.Delta.Defs
public import Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Defs

/-! Bounded typed V5 files with BUFFER/LZ4_FRAME and append-only dictionary updates. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta

open Lz4.Internal (Allowance)
open Values.Delta (Update)

structure Limits where
  typed : Values.Delta.Limits := {}
  body : BodyCompression.Lz4Frame.Limits := {}
  physicalBytes : Nat := 64 * 1024 * 1024
  deriving Repr

abbrev OpenError := Compressed.Delta.OpenError Lz4.OpenError

namespace Internal

def codec (limits : Limits) : Lz4.Limits :=
  ⟨limits.typed.many, limits.body, limits.physicalBytes⟩

def profile (limits : Limits) : Compressed.Profile Allowance BodyCompression.Lz4Frame.Expanded Stream.Mixed.Values.Lz4.Error :=
  { Lz4.Internal.profile (codec limits) with
    footer := fun ipc => readLz4MixedValueFileFooterWith ipc limits.typed.deltas }

def reservation (limits : Limits) :
    Compressed.Reservation Allowance Stream.Mixed.Values.Lz4.Error Lz4.Internal.Budget Lz4.OpenError :=
  Lz4.Internal.reservation (codec limits)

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
  Compressed.Delta.UpdateWire (Internal.profile limits) (Lz4.BodyWire (Internal.codec limits)) plan event

end Silmaril.Formats.Arrow.Dictionary.File.Mixed.Values.Lz4.Delta
