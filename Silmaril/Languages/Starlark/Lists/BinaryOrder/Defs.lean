module

public import Init.Data.Ord.Array
public import Init.Data.Ord.UInt

@[expose] public section

namespace Silmaril.Languages.Starlark.Lists.BinaryOrder

/-- Compare original payloads without decoding them or materializing a list.
The first unequal unsigned byte decides; at exhaustion a proper prefix is smaller. -/
def compareBytes (left right : Array UInt8) : Ordering :=
  Array.compareLex compare left right

/-- Byte-list specification of the three-way order. No encoding, signed-byte
interpretation, or inspection of tails after the first unequal pair. -/
inductive Compares : List UInt8 → List UInt8 → Ordering → Prop where
  | empty : Compares [] [] .eq
  | shorter (y : UInt8) (ys : List UInt8) : Compares [] (y :: ys) .lt
  | longer (x : UInt8) (xs : List UInt8) : Compares (x :: xs) [] .gt
  | lower {x y : UInt8} {xs ys : List UInt8} : x.toNat < y.toNat →
      Compares (x :: xs) (y :: ys) .lt
  | higher {x y : UInt8} {xs ys : List UInt8} : y.toNat < x.toNat →
      Compares (x :: xs) (y :: ys) .gt
  | same (x : UInt8) {xs ys : List UInt8} {order : Ordering} : Compares xs ys order →
      Compares (x :: xs) (x :: ys) order

end Silmaril.Languages.Starlark.Lists.BinaryOrder
