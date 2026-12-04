module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.PossibleString.PackedSlice.Defs

/-! # Packed slice reads of a memory

`Memory.Agrees m s v` is the shared slice specification `PackedSlice.Agrees` at the memory's
point: `v` is little-endian, and byte `i` of `v` is the byte stored at `s.start + i`.
`readPacked?` executes it. It loops over `readByte?` and packs with `PackedNat.ofListLE?`, so
it uses no classical choice and never extracts a value from a set.

`readPacked? m s = some v` exactly when `v` agrees, and `none` exactly when the span has a
hole. A hole is absence of a byte; this module has no poison or undefined-value policy. The
indexed reads of `PossibleMemory` (`read`, `readFillSet`, `readFill`) still observe the defined
bytes next to a hole, so a packed read does not replace them.

Laws are in `Silmaril.Machine.Memory.Agrees.Thms`. -/

@[expose] public section

namespace Silmaril.Machine.Memory

/-- The packed little-endian value `v` is the memory's read of span `s`. -/
def Agrees (m : Memory) (s : Span.Absolute) (v : PackedNat (8 * s.length)) : Prop :=
  Silmaril.PossibleString.PackedSlice.Agrees m.point s v

/-- The `length` bytes from `address`, or `none` when any of them is absent. -/
def readBytes? (m : Memory) : Nat → Nat → Option (List UInt8)
  | _, 0 => some []
  | address, length + 1 =>
    (m.readByte? address).bind fun byte =>
      (readBytes? m (address + 1) length).map (byte :: ·)

/-- The packed little-endian read of a span, or `none` when the span has a hole. -/
def readPacked? (m : Memory) (s : Span.Absolute) : Option (PackedNat (8 * s.length)) :=
  (m.readBytes? s.start s.length).bind PackedNat.ofListLE?

end Silmaril.Machine.Memory
