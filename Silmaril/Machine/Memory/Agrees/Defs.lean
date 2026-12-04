module

public import Silmaril.Machine.Memory.Defs
public import Silmaril.Prelude.PossibleString.PackedSlice.Defs

@[expose] public section
namespace Silmaril.Machine.Memory

/-- The executable packed read, or `none` when a byte is absent. -/
def readBytes? (m : Memory) : Nat → Nat → Option (List UInt8)
  | _, 0 => some []
  | address, length + 1 =>
    (m.readByte? address).bind fun byte =>
      (readBytes? m (address + 1) length).map (byte :: ·)

/-- The packed little-endian read of a span, or `none` when the span has a hole. -/
def readPacked? (m : Memory) (s : Span.Absolute) : Option (PackedNat (8 * s.length)) :=
  (m.readBytes? s.start s.length).bind PackedNat.ofListLE?

end Silmaril.Machine.Memory
