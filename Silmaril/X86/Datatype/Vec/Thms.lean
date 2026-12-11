module

public import Silmaril.X86.Datatype.Vec.Defs
public import Silmaril.X86.Datatype.Packed.Thms
public import Silmaril.Numeric.Vec.Thms

/-! # Lossless lane codecs and masked storage updates -/

public section

namespace Silmaril.X86.Datatype.Packed

open Silmaril.Numeric

universe u
variable {α : Type u} {bits width : Nat} (p : Packed bits width)
    (decode : BitVec width → α) (encode : α → BitVec width)
    (mask : Vec.Mask (bits / width)) (x : BitVec bits) (v : Vec α (bits / width)) (i : p.Index)

@[devectorize] theorem unpackVec_apply : p.unpackVec decode x i = decode (p.get x i) := rfl

theorem unpackVec_extract : p.unpackVec decode x i = decode (x.extractLsb' (i.val * width) width) :=
  congrArg decode (p.get_eq_extract x i)

@[devectorize] theorem get_packVec : p.get (p.packVec encode v) i = encode (v i) :=
  p.get_pack _ i

@[devectorize] theorem get_writeVec :
    p.get (p.writeVec encode mask x v) i = if mask i then encode (v i) else p.get x i :=
  p.get_pack _ i

theorem unpackVec_packVec (h : ∀ a, decode (encode a) = a) :
    p.unpackVec decode (p.packVec encode v) = v := by
  funext j
  simp only [devectorize, h]

theorem packVec_unpackVec (h : ∀ b, encode (decode b) = b) :
    p.packVec encode (p.unpackVec decode x) = x := by
  apply p.ext
  intro j
  simp only [devectorize, h]

/-- An inactive slice is bit-for-bit unchanged, including noncanonical encodings. -/
theorem writeVec_inactive (h : mask i = false) :
    (p.writeVec encode mask x v).extractLsb' (i.val * width) width =
      x.extractLsb' (i.val * width) width := by
  rw [← p.get_eq_extract, ← p.get_eq_extract, get_writeVec, h]
  rfl

theorem unpackVec_writeVec (h : ∀ a, decode (encode a) = a) :
    p.unpackVec decode (p.writeVec encode mask x v) =
      Vec.select mask v (p.unpackVec decode x) := by
  funext j
  simp only [devectorize]
  split <;> simp only [h]

theorem writeVec_unpackVec (h : ∀ b, encode (decode b) = b) :
    p.writeVec encode mask x (p.unpackVec decode x) = x := by
  apply p.ext
  intro j
  simp only [devectorize, h, ite_self]

end Silmaril.X86.Datatype.Packed
