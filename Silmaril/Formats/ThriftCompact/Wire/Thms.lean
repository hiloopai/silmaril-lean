module

public import Silmaril.Formats.ThriftCompact.Wire.Defs
import Silmaril.Proofs.Formats.ThriftCompact.Wire

/-! The structural reader accepts the declarative struct wire. -/

public section

namespace Silmaril.Formats.ThriftCompact.Wire

open Traversal

/-- A field header in either form reads back its ID and the value's field type. -/
theorem readFieldHeader_wire {mode : VarintMode} {previous id : Int}
    {header suffix : List UInt8} {value : Value}
    (wire : FieldHeaderWire mode previous header id value.tag) {source : Bytes} {offset : Nat}
    (at_ : source.toList.drop offset = header ++ suffix) :
    readFieldHeader mode previous source offset =
      .ok (.field id value.fieldType, offset + header.length) :=
  Proofs.Formats.ThriftCompact.Wire.readFieldHeader_wire wire at_

/-- Within the traversal limits, `readStruct` consumes exactly the declared
struct bytes and indexes one span per declared field, in wire order. Each span
holds its field's payload octets and ends inside the consumed bytes. -/
theorem readStruct_wire {mode : VarintMode} {reader : Reader} (hmode : reader.mode = mode)
    {bytes : List UInt8} {fields : List (Int × Value)} (wire : FieldsWire mode 0 bytes fields)
    (fits : Fits reader.limits fields) {offset : Nat} {suffix : List UInt8}
    (at_ : reader.source.toList.drop offset = bytes ++ suffix) :
    ∃ spans, readStruct reader offset = .ok (spans, offset + bytes.length) ∧
      SpansHold mode reader.source.toList (offset + bytes.length) fields spans :=
  Proofs.Formats.ThriftCompact.Wire.readStruct_wire hmode wire fits at_

/-- More available nesting depth never rejects a value. -/
theorem Value.Fits.mono {limits : Limits} {depth wider : Nat} {value : Value}
    (fits : Value.Fits limits depth value) (le : depth ≤ wider) : Value.Fits limits wider value :=
  Proofs.Formats.ThriftCompact.Wire.value_fits_mono fits le

/-! Short-form constructors for concrete wire proofs: a one-octet header with a
delta from the previous ID, and a one-octet varint where the value needs one. -/

/-- A one-octet varint. -/
theorem VarintWire.single {mode : VarintMode} {byte : UInt8} {value : Nat}
    (code : byte.toNat = value) (small : value < 128) : VarintWire mode [byte] value :=
  code ▸ .last byte (code ▸ small)

/-- A one-octet short-form field header. -/
theorem FieldHeaderWire.single {mode : VarintMode} {previous id : Int} {byte : UInt8}
    {delta tag : Nat} (code : byte.toNat = 16 * delta + tag) (positive : 0 < delta)
    (nibble : tag < 16) (next : id = previous + delta) (range : -32768 ≤ id ∧ id < 32768) :
    FieldHeaderWire mode previous [byte] id tag :=
  next ▸ .short code positive nibble (next ▸ range)

/-- A short-form `i32` field whose ZigZag code fits one octet. -/
theorem FieldsWire.i32 {mode : VarintMode} {previous id value : Int} {rest : List UInt8}
    {fields : List (Int × Value)} (byte octet : UInt8) (delta : Nat)
    (side : byte.toNat = 16 * delta + 5 ∧ 0 < delta ∧ id = previous + delta ∧
      (-32768 ≤ id ∧ id < 32768) ∧ octet.toNat = zigzag value ∧ zigzag value < 128 ∧
      -2147483648 ≤ value ∧ value < 2147483648)
    (restWire : FieldsWire mode id rest fields) :
    FieldsWire mode previous (byte :: octet :: rest) ((id, .int .i32 value) :: fields) :=
  .field (header := [byte]) (payload := [octet])
    (FieldHeaderWire.single side.1 side.2.1 (by simp [Value.tag]) side.2.2.1 side.2.2.2.1)
    (.int .i32 (VarintWire.single side.2.2.2.2.1 side.2.2.2.2.2.1)
      (by simp [Width.byteCount, Width.bits]) side.2.2.2.2.2.2)
    restWire

/-- A short-form inline boolean field. -/
theorem FieldsWire.bool {mode : VarintMode} {previous id : Int} {rest : List UInt8}
    {fields : List (Int × Value)} (byte : UInt8) (delta : Nat) (value : Bool)
    (side : byte.toNat = 16 * delta + (Value.bool value).tag ∧ 0 < delta ∧ id = previous + delta ∧
      (-32768 ≤ id ∧ id < 32768))
    (restWire : FieldsWire mode id rest fields) :
    FieldsWire mode previous (byte :: rest) ((id, .bool value) :: fields) :=
  .field (header := [byte]) (payload := [])
    (FieldHeaderWire.single side.1 side.2.1 (by cases value <;> decide) side.2.2.1 side.2.2.2)
    (.bool value) restWire

/-- A short-form nested struct field. -/
theorem FieldsWire.struct {mode : VarintMode} {previous id : Int} {payload rest : List UInt8}
    {inner fields : List (Int × Value)} (byte : UInt8) (delta : Nat)
    (side : byte.toNat = 16 * delta + 12 ∧ 0 < delta ∧ id = previous + delta ∧
      (-32768 ≤ id ∧ id < 32768))
    (innerWire : FieldsWire mode 0 payload inner) (restWire : FieldsWire mode id rest fields) :
    FieldsWire mode previous (byte :: (payload ++ rest)) ((id, .struct inner) :: fields) :=
  .field (header := [byte]) (FieldHeaderWire.single side.1 side.2.1 (by simp [Value.tag])
    side.2.2.1 side.2.2.2) (.struct innerWire) restWire

end Silmaril.Formats.ThriftCompact.Wire
