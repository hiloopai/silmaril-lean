module

import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Defs
import Silmaril.Wasm.Wax.Full.Lex.Defs
meta import Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Defs
meta import Silmaril.Wasm.Wax.Full.Lex.Defs

/-! # The constant-tree module against the production renderer and lexer (executable evidence)

`#guard` runs in the interpreter, not the kernel. On sample trees at both widths, including
constant receivers, negative operands and the `i64` ascription, these check that production
`Render.render (ctreeAst t c)` is `ctreeText t c`, and that `lex` of it has the kinds
`ctreeModKinds t c`. The theorems are in `LexInt.CTreeModule.Thms`. -/

namespace Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Tests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.LexInt Silmaril.Wasm.Wax.Full.Decompile.Param

def check (t : Silmaril.Wasm.IntType) (c : CTree t) : Bool :=
  match Render.render (ctreeAst t c) with
  | .ok s => s.toList == ctreeText t c && match lex s.toUTF8 with
    | .ok ts => ts.toList.map (·.tok) == ctreeModKinds t c
    | .error _ => false
  | .error _ => false

def s32 : List (CTree .i32) :=
  [.lit 5, .lit (BitVec.intMin 32), .bin .add (.param 0) (.lit (BitVec.intMin 32)),
   .bin .rotl (.lit 5) (.param 0), .bin .rotr (.lit (-5)) (.lit 7),
   .bin .mul (.bin .sub (.lit 0) (.param 1)) (.bin (.shr .signed) (.param 1) (.lit (-1)))]
def s64 : List (CTree .i64) :=
  [.lit 3, .bin .shl (.lit 3) (.param 1), .bin .rotr (.lit 5) (.param 1),
   .bin (.rem .unsigned) (.param 0) (.lit (BitVec.intMin 64))]

#guard s32.all (check .i32)
#guard s64.all (check .i64)

end Silmaril.Wasm.Wax.Full.LexInt.CTreeModule.Tests
