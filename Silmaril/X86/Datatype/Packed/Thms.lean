module

public import Silmaril.X86.Datatype.Packed.Defs
import Silmaril.Proofs.X86.Datatype.Packed.Basic

public section

namespace Silmaril.X86.Datatype

@[simp] theorem ByteOrder.index_index {n : Nat} (o : ByteOrder) (i : Fin n) :
    o.index (o.index i) = i := by cases o <;> simp [ByteOrder.index]

namespace Packed

variable {bits width : Nat} (p : Packed bits width)

theorem width_eq (p : Packed bits width) : bits / width * width = bits :=
  Nat.div_mul_cancel p.divides

/-- Identifies the generic view with the slice used by AVX and packed SSE. -/
theorem get_eq_extract (x : BitVec bits) (i : p.Index) :
    p.get x i = x.extractLsb' (i.val * width) width :=
  Proofs.X86.Datatype.Packed.get_eq_extract p x i

@[simp] theorem get_put (x : BitVec bits) (i : p.Index) (y : BitVec width) :
    p.get (p.put x i y) i = y :=
  Proofs.X86.Datatype.Packed.get_put p x i y

theorem get_put_ne (x : BitVec bits) {i j : p.Index} (h : i ≠ j) (y : BitVec width) :
    p.get (p.put x i y) j = p.get x j :=
  Proofs.X86.Datatype.Packed.get_put_ne p x h y

theorem ext {x y : BitVec bits} (h : ∀ i, p.get x i = p.get y i) : x = y :=
  Proofs.X86.Datatype.Packed.ext p h

@[simp] theorem put_get (x : BitVec bits) (i : p.Index) : p.put x i (p.get x i) = x := by
  apply p.ext
  intro j
  by_cases h : i = j <;> simp [h, get_put_ne]

@[simp] theorem get_pack (f : p.Index → BitVec width) (i : p.Index) : p.get (p.pack f) i = f i :=
  Proofs.X86.Datatype.Packed.get_pack p f i

@[simp] theorem pack_get (x : BitVec bits) : p.pack (p.get x) = x :=
  p.ext (p.get_pack _)

variable (b : Packed bits 8) (o : ByteOrder)

theorem toBytes_eq_extract (x : BitVec bits) (i : b.Index) :
    (b.toBytes o x i).toBitVec = x.extractLsb' ((o.index i).val * 8) 8 :=
  b.get_eq_extract x (o.index i)

@[simp] theorem toBytes_ofBytes (xs : b.Index → UInt8) : b.toBytes o (b.ofBytes o xs) = xs := by
  funext i
  simp [toBytes, ofBytes]

@[simp] theorem ofBytes_toBytes (x : BitVec bits) : b.ofBytes o (b.toBytes o x) = x := by
  apply b.ext
  intro i
  simp [toBytes, ofBytes]

end Packed
end Silmaril.X86.Datatype
