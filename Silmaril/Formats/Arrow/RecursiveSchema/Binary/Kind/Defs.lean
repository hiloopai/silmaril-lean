module

public import Silmaril.Formats.Arrow.RecursiveSchema.Defs

/-! The recursive Arrow declaration kind shared by opaque binary Events
and the Binary schema-only IPC reader. -/

namespace Silmaril.Formats.Arrow.RecursiveSchema.Binary

@[expose] public section

inductive Kind where
  | wire (kind : Wire.Kind)
  | boolean
  | binary
  deriving DecidableEq, BEq, Repr

instance : FieldKind Kind where
  ofWire := .wire
  isBoolean := (· = .boolean)

def Kind.tag : Kind → Nat
  | .wire kind => kind.tag
  | .boolean => 6
  | .binary => Arrow.Binary.typeTag

end

end Silmaril.Formats.Arrow.RecursiveSchema.Binary
