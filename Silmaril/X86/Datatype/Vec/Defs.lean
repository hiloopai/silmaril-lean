module

public import Silmaril.Numeric.Vec.Defs
public import Silmaril.X86.Datatype.Packed.Defs

/-! # Finite tuples over an existing complete tiling -/

@[expose] public section

namespace Silmaril.X86.Datatype.Packed

open Silmaril.Numeric

universe u
variable {α : Type u} {bits width : Nat} (p : Packed bits width)

/-- Read every storage slot, starting with the low bits. Use `id` for raw lanes. -/
def unpackVec (decode : BitVec width → α) (x : BitVec bits) : Vec α (bits / width) :=
  Vec.map decode (p.get x)

/-- Encode all slots. Each direction of losslessness needs the corresponding scalar inverse. -/
def packVec (encode : α → BitVec width) (v : Vec α (bits / width)) : BitVec bits :=
  p.pack (Vec.map encode v)

/-- Inactive lanes retain their original bits, even for lossy scalar encoders. -/
def writeVec (encode : α → BitVec width) (mask : Vec.Mask (bits / width))
    (old : BitVec bits) (v : Vec α (bits / width)) : BitVec bits :=
  p.pack (Vec.select mask (Vec.map encode v) (p.get old))

end Silmaril.X86.Datatype.Packed
