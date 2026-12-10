module

public import Silmaril.Prelude.PackedNat.Defs

/-! # Lossless, low-lane-first views of a bit vector -/

@[expose] public section

namespace Silmaril.X86.Datatype

/-- A complete tiling. Partial top lanes and zero-width lanes are excluded. -/
structure Packed (bits width : Nat) : Prop where
  positive : 0 < width
  divides : width ∣ bits

namespace Packed

variable {bits width : Nat}

abbrev Index (_ : Packed bits width) := Fin (bits / width)

/-- Lane zero starts at bit zero, as in the AVX lane accessor. -/
def get (p : Packed bits width) (x : BitVec bits) (i : p.Index) : BitVec width :=
  ((PackedNat.ofBitVec x).getLane width i.val).toBitVec

def put (p : Packed bits width) (x : BitVec bits) (i : p.Index) (y : BitVec width) :
    BitVec bits :=
  ((PackedNat.ofBitVec x).setLane width i y.toNat).toBitVec

def pack (p : Packed bits width) (f : p.Index → BitVec width) : BitVec bits :=
  (List.finRange (bits / width)).foldr (fun i x => p.put x i (f i)) 0

end Packed

/-- Byte order of the whole image. Lane numbering is independent of this choice. -/
inductive ByteOrder where
  | little | big
  deriving DecidableEq, Repr

def ByteOrder.index {n : Nat} (order : ByteOrder) (i : Fin n) : Fin n :=
  match order with
  | .little => i
  | .big => i.rev

namespace Packed

variable {bits : Nat}

/-- The finite index specifies an exact length. No truncation or implicit padding. -/
def toBytes (p : Packed bits 8) (order : ByteOrder) (x : BitVec bits) : p.Index → UInt8 :=
  fun i => UInt8.ofBitVec (p.get x (order.index i))

def ofBytes (p : Packed bits 8) (order : ByteOrder) (xs : p.Index → UInt8) : BitVec bits :=
  p.pack (fun i => (xs (order.index i)).toBitVec)

end Packed
end Silmaril.X86.Datatype
