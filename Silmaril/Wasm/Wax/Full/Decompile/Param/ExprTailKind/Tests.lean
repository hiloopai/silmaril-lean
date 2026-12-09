module

import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind.Thms
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! Executable check: block-headed operator chains report `.plain`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind.Tests

open Silmaril.Wasm.Wax.Full

def exprKind (src : String) : Option String :=
  match lex src.toUTF8 with
  | .ok ts => match (Parse.expr ts 30 0 false).run 0 with
    | .ok ((_, k), _) => some (match k with | .block => "block" | .plain => "plain" | _ => "other")
    | .error _ => none
  | .error _ => none

#guard exprKind "x_0 + do i32 { x_0; } * x_1;" == some "plain"
#guard exprKind "do i32 { x_0; } * x_1 + x_0;" == some "plain"
#guard exprKind "x_0 + do i32 { x_0; };" == some "plain"

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExprTailKind.Tests
