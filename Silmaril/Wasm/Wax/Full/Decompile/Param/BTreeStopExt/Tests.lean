module

import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.EBlock.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeStopExt.Thms

/-! Executable regression: production `lex` of `BTree.text` followed by ` => i32`, then
production `expr ts _ 1 false`. It reads exactly `BTree.kinds .i32 1` to `BTree.wax .i32`,
stopping at `=>`, for a plain chain, a block-headed condition and a rotation. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeStopExt.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def x0 : BTree := .local 0
def x1 : BTree := .local 1

/-- Lex `e.text` then ` => i32 { }`, and read one `expr` at level 1. -/
def readCond (e : BTree) : Bool :=
  let src := String.ofList (e.text .i32 1 1) ++ " => i32 { }"
  match lex src.toUTF8 with
  | .error _ => false
  | .ok ts => match (Parse.expr ts 400 1 false).run 0 with
    | .ok ((x, _), j) =>
      relocInstr Loc.dummy x == e.wax .i32 && j == (e.kinds .i32 1).length &&
        (ts[j]?.map (·.tok)) == some .fatarrow
    | .error _ => false

#guard readCond (.bin (.add) x0 (.bin (.mul) x1 x0))
#guard readCond (.bin (.sub) (.blk x0) x1)
#guard readCond (.bin (.rotl) x0 x1)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeStopExt.Tests
