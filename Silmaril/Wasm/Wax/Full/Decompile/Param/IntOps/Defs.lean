module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs

@[expose] public section

/-! # The explicit shapes of decompiled integer comparisons, `eqz` and `select`

Each shape is stated without calling the production `Convert.node`:

* `icmpOp` maps an integer comparison to its Wax operator: `==`, `!=`, and `<`, `>`, `<=`,
  `>=` with an `s` or `u` signedness. `icmpWax o a b` is that infix operator on `a` and `b`, with
  an `i32` result;
* `eqzWax a` is `!a`, with an `i32` result;
* `selectWax c a b` is `c ? a : b`, for the untyped `select` whose operands are `a`, `b`, then
  the `i32` condition `c`.

`Reify.Thms` proves all three reified when their operands are (`reifies_icmp`, `reifies_eqz`,
`reifies_select`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The Wax signedness of a Wasm signedness. -/
def sgn : Silmaril.Wasm.Signedness → Signage
  | .signed => .signed
  | .unsigned => .unsigned

/-- The Wax operator of an integer comparison. -/
def icmpOp : Silmaril.Wasm.IntRelOp → BinOp
  | .eq => .eq
  | .ne => .ne
  | .lt s => .lt (some (sgn s))
  | .gt s => .gt (some (sgn s))
  | .le s => .le (some (sgn s))
  | .ge s => .ge (some (sgn s))

/-- The expected Wax expression of the integer comparison `o` on `a` and `b`. -/
def icmpWax (o : Silmaril.Wasm.IntRelOp) (a b : Instr Loc) : Instr Loc :=
  Convert.mk (.binOp (Convert.L (icmpOp o)) a b)

/-- The expected Wax expression of `eqz a`. -/
def eqzWax (a : Instr Loc) : Instr Loc := Convert.mk (.unOp (Convert.L .not) a)

/-- The expected Wax expression of `select` on `a`, `b` and the condition `c`. -/
def selectWax (c a b : Instr Loc) : Instr Loc := Convert.mk (.select c a b)

end Silmaril.Wasm.Wax.Full.Decompile.Param
