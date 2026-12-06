module

import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.NumModule.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # The `i64` constant module against the production renderer and lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. On sample bit patterns (0, small values, both
extremes and negatives), these check that production `Render.render` of the decompiled `i64` module
lexes to `constModKinds "i64" (leafKinds .i64 0 b)`. The theorems for every bit pattern are in
`LexInt.NumModule.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.NumModule.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

def check (b : BitVec 64) : Bool :=
  match Render.render (constModuleAst .i64 (Decompile.Convert.intLit .i64 b)) with
  | .ok s => match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) == constModKinds "i64" (leafKinds .i64 0 b)
    | .error _ => false
  | .error _ => false

#guard [0, 1, 42, 9223372036854775807, BitVec.intMin 64, -1, -42].all check

end Silmaril.Wasm.Wax.Full.LexInt.NumModule.Tests
