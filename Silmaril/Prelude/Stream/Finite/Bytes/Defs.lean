module

public import Silmaril.Prelude.Stream.Finite.Views.Defs
public import Init.Data.Nat.Dvd
import Silmaril.Prelude.Stream.Finite.Thms
import Init.Data.BitVec.Lemmas
import Init.Data.UInt.Lemmas
import Init.Omega

/-! # Byte-aligned finite streams

Byte index zero starts at bit zero. Bits within a byte are in MSB-first order.
EOF is stored in bits, and the aligned subtype requires a whole number of bytes.
The byte list keeps every byte before EOF, including zero bytes.
-/

@[expose] public section

namespace Silmaril.Streams

/-- Valid finite bit streams whose EOF is on a byte boundary. -/
abbrev ByteAligned := {s : FiniteValid // 8 ∣ s.bitLength}

namespace ByteAligned

/-- The number of whole bytes before EOF. -/
def byteLength (s : ByteAligned) : Nat := s.val.bitLength / 8

/-- Bytes in increasing stream offset. -/
def toBytes (s : ByteAligned) : List UInt8 :=
  List.ofFn (fun i : Fin s.byteLength => s.val.bits.toBytes.get i)

/-- A byte list as a valid aligned stream, with zero bytes after EOF. -/
def ofBytes (xs : List UInt8) : ByteAligned :=
  ⟨{ bits := (ByteStream.mk fun i => xs.getD i 0).toBits
     bitLength := 8 * xs.length
     zeroTail := by
       intro i hi
       have h : xs.length ≤ i / 8 := by omega
       simp [ByteStream.toBits, ByteStream.toBitVecs, BitVecStream.toBits,
         List.getD_eq_getElem?_getD, List.getElem?_eq_none h] },
   ⟨xs.length, rfl⟩⟩

end ByteAligned

/-- A coherent raw byte view whose declared length is a whole number of bytes. -/
abbrev ByteAlignedView :=
  {s : FiniteView StreamRepresentation.byte // 8 ∣ s.bitLength}

namespace ByteAlignedView

/-- Canonicalize the tail at the declared byte boundary. -/
def normalize (s : ByteAlignedView) : ByteAligned :=
  ⟨s.val.toRaw.normalize, by rw [FiniteRaw.normalize_bitLength]; exact s.property⟩

/-- Observe the byte prefix in stream order. -/
def toBytes (s : ByteAlignedView) : List UInt8 := s.normalize.toBytes

/-- The raw aligned view of a canonical byte list. -/
def ofBytes (xs : List UInt8) : ByteAlignedView :=
  ⟨FiniteView.ofRaw StreamRepresentation.byte (ByteAligned.ofBytes xs).val.toFiniteRaw,
    (ByteAligned.ofBytes xs).property⟩

/-- The same prefix relation as for bit observations, restricted to byte-aligned EOF. -/
def prefixSetoid : Setoid ByteAlignedView where
  r s t := (FiniteView.prefixSetoid StreamRepresentation.byte).r s.val t.val
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

end ByteAlignedView

end Silmaril.Streams
