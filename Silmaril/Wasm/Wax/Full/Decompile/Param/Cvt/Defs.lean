module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Writes.Defs

@[expose] public section

/-! # Numeric conversions: production's expected Wax expression

A numeric conversion `.convert c` takes a value of type `c.source` to type `c.target`
(`ConvertOp.source`, `ConvertOp.target`). Production validation accepts every `ConvertOp`; there is
no width guard, so the type is the only way validation rejects one.

Production `Convert.node` writes a conversion through production's table `Convert.convert c`:
* a cast `a as T` when the table gives a cast type `T` (`.inl T`). That covers `wrap`, `extend`,
  `trunc`, `truncSat`, `convert`, `demote` and `promote`;
* a method call `a.m()` when it gives a method name `m` (`.inr m`). That covers the two
  reinterprets, `to_bits` and `from_bits`.

**`cvtWax` reuses production's table.** Its right-hand side calls `Convert.convert`. So the
theorems in `Cvt.Thms` show that production's node, fold, validation and cut agree with
`cvtWax`, but they do not independently check the contents of the `Convert.convert` table. The
wrap/extend instances there state concrete casts (`as i32`, `as i64_s`, `as i64_u`) and check
those table entries by evaluation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The expected Wax expression of the conversion `c` on `a`, through production's table
`Convert.convert c`: the cast `a as T`, or the method call `a.m()`. -/
def cvtWax (c : Silmaril.Wasm.ConvertOp) (a : Instr Loc) : Instr Loc :=
  match Convert.convert c with
  | .inl t => Convert.mk (.cast a t)
  | .inr m => Convert.method m a []

end Silmaril.Wasm.Wax.Full.Decompile.Param
