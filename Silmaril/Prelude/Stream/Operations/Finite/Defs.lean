module

public import Silmaril.Prelude.Stream.Operations.Defs
public import Silmaril.Prelude.Stream.Finite.Bytes.Defs
import Init.Data.BitVec.Lemmas
import Init.Omega

/-! The finite APIs use the shared indexed operations. `FiniteValid` measures in bits.
`ByteAligned` measures in whole bytes and preserves byte alignment. New values have a
canonical zero tail and keep their exact length. -/

@[expose] public section

namespace Silmaril.Streams

/-- The raw prefix as an indexed view. Use `Indexed.getD` for a zero at or after EOF. -/
def FiniteRaw.toIndexed (s : FiniteRaw) : Indexed Bool := ⟨s.bitLength, s.bits.get⟩

def FiniteValid.toIndexed (s : FiniteValid) : Indexed Bool := s.toFiniteRaw.toIndexed

/-- Preserve the prefix of an indexed bit source and zero its tail. -/
def Indexed.toFiniteValid (s : Indexed Bool) : FiniteValid where
  bits := ⟨s.getD⟩
  bitLength := s.length
  zeroTail := fun _ h => by simp [Indexed.getD, Indexed.get?, Nat.not_lt_of_ge h]

/-- A byte-aligned valid stream observed in byte units. -/
def ByteAligned.toIndexed (s : ByteAligned) : Indexed UInt8 :=
  ⟨s.byteLength, s.val.bits.toBytes.get⟩

/-- Preserve the byte prefix of an indexed source and zero its tail. -/
def Indexed.toByteAligned (s : Indexed UInt8) : ByteAligned :=
  ⟨{ bits := (ByteStream.mk s.getD).toBits
     bitLength := 8 * s.length
     zeroTail := by
       intro i hi
       have h : ¬i / 8 < s.length := by omega
       simp [ByteStream.toBits, ByteStream.toBitVecs, BitVecStream.toBits,
         Indexed.getD, Indexed.get?, h, show (default : UInt8) = 0 from rfl] },
   ⟨s.length, rfl⟩⟩

/-- Observe whole bytes directly from the coherent byte representation. -/
def ByteAlignedView.toIndexed (s : ByteAlignedView) : Indexed UInt8 :=
  ⟨s.val.bitLength / 8, s.val.stream.get⟩

namespace FiniteValid

def cat (s t : FiniteValid) : FiniteValid := (s.toIndexed.cat t.toIndexed).toFiniteValid

def take (s : FiniteValid) (count : Nat) : FiniteValid := (s.toIndexed.take count).toFiniteValid

def drop (s : FiniteValid) (count : Nat) : FiniteValid := (s.toIndexed.drop count).toFiniteValid

def slice (s : FiniteValid) (start count : Nat) : FiniteValid :=
  (s.toIndexed.slice start count).toFiniteValid

def memcpy (dst : FiniteValid) (dstStart : Nat) (src : FiniteValid) (srcStart count : Nat) :
    FiniteValid :=
  (dst.toIndexed.memcpy dstStart src.toIndexed srcStart count).toFiniteValid

def memset (dst : FiniteValid) (start count : Nat) (value : Bool) : FiniteValid :=
  (dst.toIndexed.memset start count value).toFiniteValid

def memchr (s : FiniteValid) (start count : Nat) (value : Bool) : Option Nat :=
  s.toIndexed.memchr start count value

def memcmp (s : FiniteValid) (start : Nat) (t : FiniteValid) (otherStart count : Nat) : Ordering :=
  s.toIndexed.memcmp start t.toIndexed otherStart count

/-- Split into two bit prefixes at the tree boundary. -/
def split (s : FiniteValid) : FiniteValid × FiniteValid :=
  let parts := s.toIndexed.split
  (parts.1.toFiniteValid, parts.2.toFiniteValid)

end FiniteValid

namespace ByteAligned

def cat (s t : ByteAligned) : ByteAligned := (s.toIndexed.cat t.toIndexed).toByteAligned

def take (s : ByteAligned) (count : Nat) : ByteAligned := (s.toIndexed.take count).toByteAligned

def drop (s : ByteAligned) (count : Nat) : ByteAligned := (s.toIndexed.drop count).toByteAligned

def slice (s : ByteAligned) (start count : Nat) : ByteAligned :=
  (s.toIndexed.slice start count).toByteAligned

def memcpy (dst : ByteAligned) (dstStart : Nat) (src : ByteAligned) (srcStart count : Nat) :
    ByteAligned :=
  (dst.toIndexed.memcpy dstStart src.toIndexed srcStart count).toByteAligned

def memset (dst : ByteAligned) (start count : Nat) (value : UInt8) : ByteAligned :=
  (dst.toIndexed.memset start count value).toByteAligned

def memchr (s : ByteAligned) (start count : Nat) (value : UInt8) : Option Nat :=
  s.toIndexed.memchr start count value

def memcmp (s : ByteAligned) (start : Nat) (t : ByteAligned) (otherStart count : Nat) : Ordering :=
  s.toIndexed.memcmp start t.toIndexed otherStart count

/-- Split into two byte prefixes at the tree boundary. -/
def split (s : ByteAligned) : ByteAligned × ByteAligned :=
  let parts := s.toIndexed.split
  (parts.1.toByteAligned, parts.2.toByteAligned)

end ByteAligned

end Silmaril.Streams
