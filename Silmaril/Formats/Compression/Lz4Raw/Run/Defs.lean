module

public import Silmaril.Formats.Compression.Lz4Raw.Defs

/-! Raw encoding of a known homogeneous run, shared by bounded frame writers. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lz4Raw.Run

/-- One literal, a distance-one match, and five final literals.
A run of at least 13 bytes satisfies both LZ4 tail rules. -/
def encode (byte : UInt8) (count : Nat) : List UInt8 :=
  let code := count - 10
  let extension := if code < 15 then [] else encodeExtension (code - 15)
  [UInt8.ofNat (0x10 + min 15 code), byte, 1, 0] ++ extension ++
    encodeLiteral (List.replicate 5 byte)

def encodedSize (count : Nat) : Nat :=
  10 + if count < 25 then 0 else 1 + (count - 25) / 255

end Silmaril.Formats.Compression.Lz4Raw.Run
