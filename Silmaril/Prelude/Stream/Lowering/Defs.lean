module

public import Silmaril.Prelude.Stream.Operations.Finite.Defs
public import Silmaril.Prelude.Bits.Defs
import Silmaril.Prelude.Stream.Thms
import Init.Data.BitVec.Lemmas
import Init.Omega

/-! # Lowering finite carriers to streams

Instances supply a total bit reader, exact EOF, and a false tail. Byte-native
carriers can supply a direct byte reader with a proof of agreement. All other
block and range observations come from the canonical bits. Stream construction
keeps indexed readers as functions and does not enumerate the prefix.
-/

@[expose] public section

namespace Silmaril.Streams

universe u

/-- Read a carrier as a finite stream. Bits within each word are MSB first. -/
class StreamLowering (α : Type u) where
  toBits : α → BitStream
  bitLength : α → Nat
  zeroTail : ∀ a, HasZeroTail (toBits a) (bitLength a)
  toBytes : α → ByteStream := fun a => (toBits a).toBytes
  toBytes_eq : ∀ a, toBytes a = (toBits a).toBytes := by intro a; rfl

namespace StreamLowering

variable {α : Type u}

/-- Build a lowering from a byte reader with zero EOF. Byte index zero contains the
first eight logical bits, starting at the MSB of that byte. -/
@[instance_reducible] def ofByteStream (bytes : α → ByteStream) (byteLength : α → Nat)
    (zero : ∀ a i, byteLength a ≤ i → (bytes a).get i = 0) : StreamLowering α where
  toBits a := (bytes a).toBits
  bitLength a := 8 * byteLength a
  zeroTail a i hi := by
    have h := zero a (i / 8) (by omega)
    change ((bytes a).get (i / 8)).toBitVec.getMsbD (i % 8) = false
    simp [h]
  toBytes := bytes
  toBytes_eq a := by exact (bytes a).toBytes_toBits.symm

variable [StreamLowering α]

/-- The exact EOF and a reader, without materializing the prefix. -/
def toFiniteRaw (a : α) : FiniteRaw := ⟨toBits a, bitLength a⟩

/-- The same finite view with its zero-tail proof. -/
def toFiniteValid (a : α) : FiniteValid := ⟨toFiniteRaw a, zeroTail a⟩

/-- The finite indexed bit view, with length measured in bits. -/
def toIndexed (a : α) : Indexed Bool := (toFiniteRaw a).toIndexed

/-- The finite view at any recoverable stream representation. -/
def toFiniteView {β : Type} (rep : StreamRepresentation β) (a : α) : FiniteView rep :=
  FiniteView.ofRaw rep (toFiniteRaw a)

/-- The same finite stream with byte-aligned EOF. -/
def toByteAligned (a : α) (h : 8 ∣ bitLength a) : ByteAligned := ⟨toFiniteValid a, h⟩

def toBitVecs (a : α) (width : Nat) : BitVecStream width := (toBits a).toBitVecs width

def toUInt16s (a : α) : UInt16Stream := StreamRepresentation.uint16.encode (toBits a)

def toUInt32s (a : α) : UInt32Stream := StreamRepresentation.uint32.encode (toBits a)

def toUInt64s (a : α) : UInt64Stream := StreamRepresentation.uint64.encode (toBits a)

def toNatBlocks (a : α) : NatBlockStream := (toBits a).toNatBlocks

def toBitVecBlocks (a : α) : BitVecBlockStream := (toBits a).toBitVecBlocks

def toBitRanges (a : α) : BitRangeStream := (toBits a).toBitRanges

def toAlignedRanges (a : α) : AlignedRangeStream := (toBits a).toAlignedRanges

def toByteRanges (a : α) : ByteRangeStream := (toBits a).toByteRanges

end StreamLowering

instance : StreamLowering (List Bool) where
  toBits xs := ⟨fun i => xs.getD i false⟩
  bitLength := List.length
  zeroTail xs := (FiniteValid.ofList xs).zeroTail

instance : StreamLowering (List UInt8) :=
  StreamLowering.ofByteStream (fun xs => ⟨fun i => xs.getD i 0⟩) List.length
    (fun _ _ hi => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi])

end Silmaril.Streams

namespace Silmaril

open Streams

/-- The raw cached-index byte reader. EOF uses the root's cached length, and each
in-bounds read follows `get?` even on malformed trees. Construction captures the tree.
A query checks the root length and, if in range, follows one path to a packed leaf.
A raw tree's byte-list denotation requires well-formedness. -/
def KBytes.toByteStream (t : KBytes) : ByteStream := ⟨fun i => (t.get? i).getD 0⟩

instance : StreamLowering {t : KBytes // t.wf = true} :=
  StreamLowering.ofByteStream (fun t => t.val.toByteStream) (fun t => t.val.len)
    (fun _ _ hi => by simp [KBytes.toByteStream, KBytes.get?, Nat.not_lt_of_ge hi])

/-- A single-bit guided read, using the cached length and a false EOF. -/
def KBits.toBitStream (t : KBits) : BitStream :=
  ⟨fun i => if i < t.len then Packed.pbit (t.read i 1) 0 else false⟩

instance : StreamLowering {t : KBits // t.wf = true} where
  toBits t := t.val.toBitStream
  bitLength t := t.val.len
  zeroTail _ _ hi := by simp [KBits.toBitStream, Nat.not_lt_of_ge hi]

instance {width : Nat} : StreamLowering (BitVec width) where
  toBits x := ⟨x.getMsbD⟩
  bitLength _ := width
  zeroTail x i hi := x.getMsbD_of_ge i hi

/-- A packed natural lowers as one MSB-first word of its declared width.
`PackedNat.getByte` instead addresses the low byte lane first. -/
instance {width : Nat} : StreamLowering (PackedNat width) where
  toBits x := ⟨x.toBitVec.getMsbD⟩
  bitLength _ := width
  zeroTail x i hi := x.toBitVec.getMsbD_of_ge i hi

instance : StreamLowering UInt8 :=
  StreamLowering.ofByteStream (fun x => ⟨fun i => if i = 0 then x else 0⟩) (fun _ => 1)
    (fun _ i hi => by simp [show i ≠ 0 by omega])

instance : StreamLowering UInt16 where
  toBits x := StreamLowering.toBits x.toBitVec
  bitLength _ := 16
  zeroTail x := StreamLowering.zeroTail x.toBitVec

instance : StreamLowering UInt32 where
  toBits x := StreamLowering.toBits x.toBitVec
  bitLength _ := 32
  zeroTail x := StreamLowering.zeroTail x.toBitVec

instance : StreamLowering UInt64 where
  toBits x := StreamLowering.toBits x.toBitVec
  bitLength _ := 64
  zeroTail x := StreamLowering.zeroTail x.toBitVec

end Silmaril
