module

import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeModuleParse.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # The rendered operator-tree module against the production renderer and lexer
(executable evidence)

`#guard` runs in the interpreter, not the kernel. On sample trees and both integer types,
these check that `Render.render (treeAst t e)` is `treeText t e` and that `lex` of it has the
kinds `treeKinds t e`. The theorems for every `t` and `e` are in `LexInt.OpTreeModule.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

def samples : List OpTree :=
  [.param 0, .bin .add (.param 0) (.param 1), .bin .rotl (.param 1) (.param 0),
   .bin .mul (.bin .sub (.param 0) (.param 1)) (.bin (.shr .unsigned) (.param 1) (.param 0)),
   .bin (.div .signed) (.param 0) (.bin .rotr (.param 0) (.bin .or (.param 1) (.param 1)))]

def check (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match Render.render (treeAst t e) with
  | .ok s => s.toList == treeText t e && match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) == treeKinds t e
    | .error _ => false
  | .error _ => false

#guard samples.all fun e => check .i32 e && check .i64 e

end Silmaril.Wasm.Wax.Full.LexInt.OpTreeModule.Tests
