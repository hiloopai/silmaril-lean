module

public import Silmaril.Formats.ThriftCompact.Traversal.Defs

/-!
# Declarative Compact struct wire

A relational grammar for Compact Protocol struct bytes, stated over
`VarintWire` rather than over any reader. A `Value` tree records what a struct
holds; `FieldsWire mode previous bytes fields` says that `bytes` is exactly one
field sequence, terminated by STOP, that holds `fields` in wire order.

The grammar covers inline booleans, `i16`/`i32`/`i64`, binary and nested
structs. Doubles, UUIDs, `i8` and collections are valid Compact values that are
outside this grammar: the relation describes a subset of the bytes the
structural reader accepts, never a superset. `Fits` states the traversal limits
under which `Traversal.readStruct` accepts such bytes.
-/

@[expose] public section

namespace Silmaril.Formats.ThriftCompact.Wire

/-- The values of the declarative grammar. A struct lists its fields in wire order. -/
inductive Value where
  | bool (value : Bool)
  | int (width : Width) (value : Int)
  | binary (payload : List UInt8)
  | struct (fields : List (Int × Value))
  deriving Repr

/-- The field type the Compact header records for a value. -/
def Value.fieldType : Value → FieldType
  | .bool value => .bool value
  | .int .i16 _ => .payload .i16
  | .int .i32 _ => .payload .i32
  | .int .i64 _ => .payload .i64
  | .binary _ => .payload .binary
  | .struct _ => .payload .struct

/-- The type nibble of a field header. Booleans store their value here. -/
def Value.tag : Value → Nat
  | .bool true => 1
  | .bool false => 2
  | .int .i16 _ => 4
  | .int .i32 _ => 5
  | .int .i64 _ => 6
  | .binary _ => 8
  | .struct _ => 12

/-- All values of field `id`, in wire order. -/
def values (fields : List (Int × Value)) (id : Int) : List Value :=
  (fields.filter fun field => field.1 == id).map Prod.snd

/-- One field header with the given type nibble. The short form adds a delta of
1 to 15 to the previous ID. The long form has a zero delta nibble followed by
the ZigZag varint of the ID as an `i16`. -/
inductive FieldHeaderWire (mode : VarintMode) (previous : Int) :
    List UInt8 → Int → Nat → Prop where
  | short {byte : UInt8} {delta tag : Nat} (code : byte.toNat = 16 * delta + tag)
      (positive : 0 < delta) (nibble : tag < 16)
      (range : -32768 ≤ previous + delta ∧ previous + delta < 32768) :
      FieldHeaderWire mode previous [byte] (previous + delta) tag
  | long {byte : UInt8} {tag : Nat} {idBytes : List UInt8} {id : Int}
      (code : byte.toNat = tag) (nibble : tag < 16)
      (wire : VarintWire mode idBytes (zigzag id)) (short : idBytes.length ≤ 3)
      (range : -32768 ≤ id ∧ id < 32768) :
      FieldHeaderWire mode previous (byte :: idBytes) id tag

mutual
  /-- The payload octets of one field value. An inline boolean has none. -/
  inductive PayloadWire (mode : VarintMode) : List UInt8 → Value → Prop where
    | bool (value : Bool) : PayloadWire mode [] (.bool value)
    | int (width : Width) {bytes : List UInt8} {value : Int}
        (wire : VarintWire mode bytes (zigzag value)) (short : bytes.length ≤ width.byteCount)
        (range : -width.halfRange ≤ value ∧ value < width.halfRange) :
        PayloadWire mode bytes (.int width value)
    | binary {lengthBytes payload : List UInt8}
        (wire : VarintWire mode lengthBytes payload.length) (short : lengthBytes.length ≤ 5)
        (range : payload.length < 2 ^ 31) :
        PayloadWire mode (lengthBytes ++ payload) (.binary payload)
    | struct {bytes : List UInt8} {fields : List (Int × Value)}
        (wire : FieldsWire mode 0 bytes fields) : PayloadWire mode bytes (.struct fields)

  /-- A field sequence through its STOP octet. Each header's delta is relative to
  the previous field ID, starting from zero. -/
  inductive FieldsWire (mode : VarintMode) : Int → List UInt8 → List (Int × Value) → Prop where
    | stop (previous : Int) : FieldsWire mode previous [0] []
    | field {previous id : Int} {header payload rest : List UInt8} {value : Value}
        {fields : List (Int × Value)}
        (headerWire : FieldHeaderWire mode previous header id value.tag)
        (payloadWire : PayloadWire mode payload value)
        (restWire : FieldsWire mode id rest fields) :
        FieldsWire mode previous (header ++ payload ++ rest) ((id, value) :: fields)
end

mutual
  /-- A value fits the traversal limits when it is skipped with `depth` levels of
  nesting still available. -/
  def Value.Fits (limits : Traversal.Limits) : Nat → Value → Prop
    | _, .bool _ => True
    | _, .int _ _ => True
    | _, .binary payload => payload.length ≤ limits.maxBinaryBytes
    | 0, .struct _ => False
    | depth + 1, .struct fields =>
      fields.length ≤ limits.maxStructFields ∧ FieldsFit limits depth fields

  /-- Every field value fits with `depth` levels available. -/
  def FieldsFit (limits : Traversal.Limits) (depth : Nat) : List (Int × Value) → Prop
    | [] => True
    | (_, value) :: rest => Value.Fits limits depth value ∧ FieldsFit limits depth rest
end

/-- A struct read by `Traversal.readStruct` fits when its fields fit the reader's limits. -/
def Fits (limits : Traversal.Limits) (fields : List (Int × Value)) : Prop :=
  Value.Fits limits limits.maxDepth (.struct fields)

/-- An indexed field span holds the declared field: the same ID and header
type, with payload octets for the value starting at `start` and ending at
`stop`, no later than `bound`. -/
def SpanHolds (mode : VarintMode) (source : List UInt8) (bound : Nat)
    (field : Int × Value) (span : Traversal.Field) : Prop :=
  span.id = field.1 ∧ span.type = field.2.fieldType ∧
    ∃ payload, PayloadWire mode payload field.2 ∧ payload <+: source.drop span.start ∧
      span.stop = span.start + payload.length ∧ span.stop ≤ bound

/-- Pairwise `SpanHolds`: the indexed spans hold the declared fields in order. -/
def SpansHold (mode : VarintMode) (source : List UInt8) (bound : Nat) :
    List (Int × Value) → List Traversal.Field → Prop
  | [], [] => True
  | field :: fields, span :: spans =>
    SpanHolds mode source bound field span ∧ SpansHold mode source bound fields spans
  | _, _ => False

end Silmaril.Formats.ThriftCompact.Wire
