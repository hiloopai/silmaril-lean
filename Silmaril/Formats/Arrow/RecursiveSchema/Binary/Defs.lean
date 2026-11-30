module

public import Silmaril.Formats.Arrow.RecursiveSchema.Binary.Kind.Defs

/-! Read one modern little-endian V5 Schema frame with Binary, Boolean,
signed INT32/INT64, Struct and List declarations. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary

@[expose] public section

def header (bytes : KBytes) (position : Nat) : Except Arrow.Error (Wire.FieldHeader Kind) :=
  (Wire.taggedFieldHeader Kind.wire (some Kind.boolean) (some Kind.binary) bytes position).map
    Wire.TaggedFieldHeader.header

/-- This capability is for Schema frames. Record decoding separately
requires an IPC layout for the declaration kind. -/
instance : SchemaKind Kind where
  header := header
  arity
    | .wire kind => validArity kind
    | .boolean | .binary => (· == 0)
  arityError position kind actual :=
    match kind with
    | .wire kind => .arity position kind actual
    | .boolean => .booleanArity position actual
    | .binary => .binaryArity position actual

abbrev Schema := RecursiveSchema.Schema Kind

def readMessage (limits : Limits) (metadata : KBytes) : Except Error Schema :=
  readMessageFor Kind limits metadata

def readFrame (limits : Limits) (input : KBytes) : Except Error (Schema × Nat) :=
  readFrameFor Kind limits input

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary
