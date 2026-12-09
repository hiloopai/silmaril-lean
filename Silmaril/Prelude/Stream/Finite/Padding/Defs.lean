module

public import Silmaril.Prelude.Stream.Finite.Bytes.Thms
import Init.Omega

/-! # Canonical byte encoding at arbitrary bit lengths

An encoding stores the original EOF and exactly `(bitLength + 7) / 8` bytes.
The first bit of each byte is the MSB. When EOF falls inside the final byte,
the lower unused bits are zero. An empty stream uses zero bytes.
-/

@[expose] public section

namespace Silmaril.Streams

/-- A canonical byte list with enough bits for the declared length, padded with zero. -/
structure PaddedBytes where
  bitLength : Nat
  bytes : List UInt8
  length_eq : bytes.length = (bitLength + 7) / 8
  zeroPadding : HasZeroTail (ByteAligned.ofBytes bytes).val.bits bitLength

namespace PaddedBytes

/-- Restore the original EOF from the stored bit length. -/
def toFinite (p : PaddedBytes) : FiniteValid :=
  ⟨⟨(ByteAligned.ofBytes p.bytes).val.bits, p.bitLength⟩, p.zeroPadding⟩

end PaddedBytes

/-- Extend EOF to the next byte boundary, retaining the same total bit source. -/
def FiniteValid.padToBytes (s : FiniteValid) : ByteAligned :=
  ⟨{ bits := s.bits
     bitLength := 8 * ((s.bitLength + 7) / 8)
     zeroTail := fun i hi => s.zeroTail i (by omega) },
   ⟨(s.bitLength + 7) / 8, rfl⟩⟩

/-- Encode a valid stream using the minimum number of bytes and retaining its exact EOF. -/
def PaddedBytes.ofFinite (s : FiniteValid) : PaddedBytes :=
  { bitLength := s.bitLength
    bytes := s.padToBytes.toBytes
    length_eq := by simp [ByteAligned.byteLength, FiniteValid.padToBytes]
    zeroPadding := by rw [ByteAligned.ofBytes_toBytes]; exact s.zeroTail }

end Silmaril.Streams
