module

public import Silmaril.Formats.ThriftCompact.Wire.Defs

/-!
# Unsupported field types on the declarative struct wire

The declarative struct grammar `FieldsWire` omits the Compact types `i8`
(tag 3), `double` (7), `list` (9), `set` (10), `map` (11) and `uuid` (13).
`ReachesUnsupported mode previous bytes` says that the field sequence at the
start of `bytes` reaches a field header that declares one of these types. The
fields before it are in the grammar, and it may lie inside nested structs. The
predicate is stated over the grammar's own pieces, `FieldHeaderWire` and
`PayloadWire`, not over any reader.

Its negation is the admission condition of the traversal converse
(`Thms.readStruct_converse`). It excludes exactly the unsupported field types.
It neither restates the conclusion nor says anything about bytes after the
struct's STOP.
-/

@[expose] public section

namespace Silmaril.Formats.ThriftCompact.Wire

/-- Type nibbles of field types outside the grammar. -/
def UnsupportedTag (tag : Nat) : Prop :=
  tag = 3 ∨ tag = 7 ∨ tag = 9 ∨ tag = 10 ∨ tag = 11 ∨ tag = 13

/-- The field sequence reaches a field of an unsupported type, possibly
inside nested structs, after fields that are in the grammar. -/
inductive ReachesUnsupported (mode : VarintMode) : Int → List UInt8 → Prop where
  | here {previous id : Int} {header rest : List UInt8} {tag : Nat}
      (headerWire : FieldHeaderWire mode previous header id tag) (unsupported : UnsupportedTag tag) :
      ReachesUnsupported mode previous (header ++ rest)
  | after {previous id : Int} {header payload rest : List UInt8} {value : Value}
      (headerWire : FieldHeaderWire mode previous header id value.tag)
      (payloadWire : PayloadWire mode payload value)
      (later : ReachesUnsupported mode id rest) :
      ReachesUnsupported mode previous (header ++ payload ++ rest)
  | inside {previous id : Int} {header rest : List UInt8}
      (headerWire : FieldHeaderWire mode previous header id 12)
      (nested : ReachesUnsupported mode 0 rest) :
      ReachesUnsupported mode previous (header ++ rest)

end Silmaril.Formats.ThriftCompact.Wire
