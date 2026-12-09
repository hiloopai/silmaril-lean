module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs

@[expose] public section

/-! # Integer unary operators: production's expected Wax expressions

The integer unary operators are `clz`, `ctz`, `popcnt` and the sign extensions `extend8_s`,
`extend16_s` and `extend32_s`. Production `Convert.node` gives them two forms:
* `i64.extend32_s` (`extend .i32`) has no method, so it is written as the double cast
  `(a as i32) as i64_s`;
* every other operator is the method call `a.name()`.

`iunopWax` states both forms explicitly, without proofs. `node_iunop` (`IntUn.Thms`) proves that it
is production's node.

The **Wasm guard** is `IntUnOp.valid t`: a sign extension from `size` exists only when
`size.width < t.width`. `extend .i32` is therefore valid only at `i64`, and `extend .i64` never.
Production `numericType?` uses exactly this guard. An invalid operator does not validate
(`checkInstr_intUnOp_invalid`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The method name production writes for an integer unary operator. -/
def iunopName : Silmaril.Wasm.IntUnOp → String
  | .clz => "clz" | .ctz => "ctz" | .popcnt => "popcnt"
  | .extend .i8 => "extend8_s" | .extend .i16 => "extend16_s"
  | .extend .i32 => "extend32_s" | .extend .i64 => "extend64_s"

/-- The expected Wax expression of the integer unary operator `o` on `a`: the double cast
`(a as i32) as i64_s` for `extend .i32`, and the method call `a.name()` otherwise. -/
def iunopWax (o : Silmaril.Wasm.IntUnOp) (a : Instr Loc) : Instr Loc :=
  match o with
  | .extend .i32 =>
    Convert.mk (.cast (Convert.mk (.cast a (.valtype .i32))) (.signedtype .i64 .signed false))
  | o => Convert.method (iunopName o) a []

end Silmaril.Wasm.Wax.Full.Decompile.Param
