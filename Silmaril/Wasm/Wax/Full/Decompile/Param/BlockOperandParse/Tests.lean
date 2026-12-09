module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! Executable checks of the block-operand shapes production prints for `ETree`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.Tests

open Silmaril.Wasm.Wax.Full

/-- The kind production `expr` reports, and the token after it. -/
def exprKind (src : String) : Option (String × Option Token) :=
  match lex src.toUTF8 with
  | .ok ts => match (Parse.expr ts 30 0 false).run 0 with
    | .ok ((_, k), j) => some (match k with | .block => "block" | .plain => "plain" | _ => "other",
        ts[j]?.map (·.tok))
    | .error _ => none
  | .error _ => none

-- A block alone keeps `.block`; a block followed by an infix operator becomes `.plain`.
#guard exprKind "do i32 { x_0; };" == some ("block", some .semi)
#guard exprKind "do i32 { x_0; } + x_1;" == some ("plain", some .semi)
#guard exprKind "x_1 + do i32 { x_0; };" == some ("plain", some .semi)
#guard exprKind "if x_0 => i32 { x_1; } else { x_0; };" == some ("block", some .semi)

end Silmaril.Wasm.Wax.Full.Decompile.Param.BlockOperandParse.Tests
