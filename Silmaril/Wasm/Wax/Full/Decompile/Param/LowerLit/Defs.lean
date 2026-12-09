module

public import Silmaril.Wasm.Wax.Full.Elab.Typed.Defs

@[expose] public section

/-! # The typed shape of the decompiler's `i32` literal

`Convert.intLit .i32 b` is the literal `n` when the signed value `v` of `b` is non-negative,
and `-n` (a `-` node over the literal `n = -v`) when it is negative. `typedIntLit` is that
shape after elaboration, with every annotation, hint and the `-` operator's location left as
parameters: elaboration produces them, and they are not evaluated here.

`typedIntLeaf` is the `.int` node of `typedIntLit`: the node itself for `v ≥ 0`, the operand
of `-` for `v < 0`. The lowering reads the value type of this node only.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The `.int` node of the typed decompiler literal: annotation and hints `a`, `h` for a
non-negative value, `ai`, `hi` (those of the operand of `-`) for a negative one. -/
def typedIntLeaf (b : BitVec 32) (a ai : Annot) (h hi : Hints) : TypedInstr :=
  if b.toInt < 0 then .mk (.int (toString (-b.toInt).toNat)) ai hi
  else .mk (.int (toString b.toInt.toNat)) a h

/-- The typed decompiler literal: `typedIntLeaf` itself for a non-negative value, `op` (a `-`)
applied to it, with annotation `a` and hints `h`, for a negative one. -/
def typedIntLit (b : BitVec 32) (op : Located UnOp) (a ai : Annot) (h hi : Hints) :
    TypedInstr :=
  if b.toInt < 0 then .mk (.unOp op (typedIntLeaf b a ai h hi)) a h
  else typedIntLeaf b a ai h hi

end Silmaril.Wasm.Wax.Full.Decompile.Param
