module

public import Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer.Defs
import Silmaril.Formats.Arrow.Writer.Thms
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.Encoding
import Silmaril.Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.Readback

@[expose] public section

namespace Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer

theorem bitmap_slot (slots : List (Option Unit)) (index : Nat) (bound : index < slots.length) :
    Body.validAt (Part.validity slots).encode index = some slots[index].isSome :=
  Arrow.Writer.emitBitmap_valid slots index bound

theorem bit_at (values : List Bool) (index : Nat) (bound : index < values.length) :
    Body.validAt (Part.bits values).encode index = some values[index] :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.bit_at values index bound

theorem word_at (width : Nat) (words : List Nat) (index : Nat) (bound : index < words.length) :
    (Part.words width words).encode.readLE (width * index) width =
      some (words[index] % 256^width) :=
  Arrow.Writer.readLE_emitWords width words index bound

/-- Each canonical List offset is the sum of the preceding window lengths. -/
theorem offset_at (sizes : List Nat) {index : Nat} (bound : index ≤ sizes.length) :
    (listOffsets sizes)[index]? = some (sizes.take index).sum :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.offset_at sizes bound

/-- Every emitted Binary endpoint is an exact signed-32-bit prefix sum. -/
theorem binary_offset_at {sizes : List Nat} (within : sizes.sum < 2^31)
    {index : Nat} (bound : index ≤ sizes.length) :
    (Part.binaryOffsets sizes within).encode.readLE (4 * index) 4 =
      some (sizes.take index).sum ∧ (sizes.take index).sum < 2^31 :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.binary_offset_at within bound

theorem binary_octets (windows : List (List UInt8)) :
    (Part.octets windows).encode.toList = windows.flatten :=
  Arrow.Writer.emitBytes_bytes windows.flatten

/-- The two original Binary offset words identify exactly this window in the
canonical emitted data buffer, including a window of length zero. -/
theorem binary_window {windows : List (List UInt8)} (within : (windows.map List.length).sum < 2^31)
    {index : Nat} (bound : index < windows.length) :
    let offsets := (Part.binaryOffsets (windows.map List.length) within).encode
    let data := (Part.octets windows).encode
    let lo := ((windows.take index).map List.length).sum
    let hi := lo + windows[index].length
    offsets.readLE (4 * index) 4 = some lo ∧ offsets.readLE (4 * (index + 1)) 4 = some hi ∧
      hi < 2^31 ∧ (data.toList.drop lo).take (hi - lo) = windows[index] :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.binary_window within bound

theorem appendBinary_admitted {limits : Batch.Limits} {node : Nat} {plan next : Plan}
    {windows : List (List UInt8)} (accepted : appendBinary limits node plan windows = .ok next) :
    ∃ within : (windows.map List.length).sum < 2^31,
      next.parts = (plan.parts.push (.binaryOffsets (windows.map List.length) within)).push (.octets windows) ∧
      next.bodyBytes ≤ limits.schema.ipc.bodyBytes :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.binary_admitted accepted

/-- The shared packer realizes the exact planned byte windows and padded extent. -/
theorem encode_wire (rowCount : Nat) (planned : Plan) :
    EncodingWire rowCount planned (encode rowCount planned) :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.encode_wire rowCount planned

theorem serialize_frame {limits : Batch.Limits} {schema : Schema} {input : Rows.Observation}
    {bytes : KBytes} (written : serialize limits schema input = .ok bytes) :
    ∃ planned, plan limits schema input = .ok planned ∧
      let record := encode input.rowCount planned
      StreamWriter.emitFrame limits.schema.ipc record.message record.body = .ok bytes :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.serialize_frame written

theorem serializeWith_frame {K V : Type} {access : Access K V} {limits : Batch.Limits}
    {schema : Schema K} {input : Rows.Observation V} {bytes : KBytes}
    (written : serializeWith access limits schema input = .ok bytes) :
    ∃ planned, planWith access limits schema input = .ok planned ∧
      let record := encode input.rowCount planned
      StreamWriter.emitFrame limits.schema.ipc record.message record.body = .ok bytes :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.serialize_with_frame written

theorem serializeFor_frame {K : Type} [IpcKind K] {limits : Batch.Limits} {schema : Schema K}
    {input : Rows.Observation} {bytes : KBytes}
    (written : serializeFor limits schema input = .ok bytes) :
    ∃ planned, planFor limits schema input = .ok planned ∧
      let record := encode input.rowCount planned
      StreamWriter.emitFrame limits.schema.ipc record.message record.body = .ok bytes :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.serialize_frame written

theorem eq_of_isEqv {V : Type} {compare : V → V → Bool}
    (exact : ∀ {left right}, compare left right = true → left = right)
    {left right : List V} (same : left.isEqv right compare = true) : left = right :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.list_exact exact same

theorem agrees_exact {depth : Nat} {input output : Rows.Observation}
    (same : agrees depth input output = true) : input = output :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.agrees_exact same

/-- Success certifies a single whole native frame and the exact ordered
logical rows under the original schema, with the original byte witnesses. -/
theorem emit_wire {limits : Batch.Limits} {schema : Schema} {input : Rows.Observation}
    {bytes : KBytes} (written : emit limits schema input = .ok bytes) :
    EmissionWire limits schema input bytes :=
  Proofs.Formats.Arrow.RecursiveSchema.Batch.Writer.emit_wire written

end Silmaril.Formats.Arrow.RecursiveSchema.Batch.Writer
