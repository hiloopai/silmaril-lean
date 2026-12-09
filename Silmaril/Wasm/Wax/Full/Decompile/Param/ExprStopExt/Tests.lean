module

import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Thms

/-! Executable regression: production `lex` then `expr ts _ 0 false` stops exactly at `=>`,
`{` and `else`, after an operator chain, at the index of that delimiter. These are the stops
that `exprTail_stopsExt` and `frun_exprTail_items_any_ext` state. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Tests

meta section

open Silmaril.Wasm.Wax.Full

/-- The token after the expression that production `expr` reads from position 0. -/
def stopTok (src : String) : Option Token :=
  match lex src.toUTF8 with
  | .error _ => none
  | .ok ts => match (Parse.expr ts 40 0 false).run 0 with
    | .ok (_, j) => ts[j]?.map (·.tok)
    | .error _ => none

#guard stopTok "x_0 + x_1 * x_0 => i32" == some .fatarrow
#guard stopTok "x_0 - x_1 { x_0; }" == some .lbrace
#guard stopTok "x_0 & (x_1 | x_0) else" == some .else_
#guard stopTok "x_0 << x_1;" == some .semi

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.ExprStopExt.Tests
