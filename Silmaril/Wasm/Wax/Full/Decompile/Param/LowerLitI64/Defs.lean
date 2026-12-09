module

public import Silmaril.Wasm.Wax.Full.Elab.Typed.Defs

@[expose] public section

/-! # The typed shape of the decompiler's `i64` literal

`Convert.intLit .i64 b` is the `i32` literal shape (the decimal `n`, or `-n` for a negative
signed value) under the ascription `(… : i64)`. `typedI64Lit` is that shape after elaboration:
`.cast inner (.ascribed .i64)`, with every annotation, hint and the `-` operator's location left
as parameters.

* `typedI64Inner` is the ascribed operand: the `.int` node itself for `v ≥ 0`, or `-` applied
  to it for `v < 0`.
* `typedI64Leaf` is the `.int` node. The lowering reads the value type of this node only.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The `.int` node of the typed `i64` literal. -/
def typedI64Leaf (b : BitVec 64) (a ai : Annot) (h hi : Hints) : TypedInstr :=
  if b.toInt < 0 then .mk (.int (toString (-b.toInt).toNat)) ai hi
  else .mk (.int (toString b.toInt.toNat)) a h

/-- The ascribed operand: the leaf, or `op` (a `-`) applied to it. -/
def typedI64Inner (b : BitVec 64) (op : Located UnOp) (a ai : Annot) (h hi : Hints) :
    TypedInstr :=
  if b.toInt < 0 then .mk (.unOp op (typedI64Leaf b a ai h hi)) a h
  else typedI64Leaf b a ai h hi

/-- The typed `i64` literal: the inner node under `(… : i64)`, with annotation `ac` and hints
`hc`. -/
def typedI64Lit (b : BitVec 64) (op : Located UnOp) (a ai ac : Annot) (h hi hc : Hints) :
    TypedInstr :=
  .mk (.cast (typedI64Inner b op a ai h hi) (.ascribed .i64)) ac hc

end Silmaril.Wasm.Wax.Full.Decompile.Param
