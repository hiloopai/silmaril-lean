module

import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse.Thms

/-! Executable regression: the production render of `boundModuleAst .i32 [iWax c a b]`, lexed and
then parsed by production `parseString`, relocates back to that AST. The cases cover plain,
block-headed and rotation trees as condition and branches. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse.Tests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def x0 : BTree := .local 0
def x1 : BTree := .local 1

def roundTrips (c a b : BTree) : Bool :=
  let m := boundModuleAst .i32 [iWax c a b]
  match Render.render m with
  | .error _ => false
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == m
    | .error _ => false

#guard roundTrips x0 x1 (.bin .add x0 x1)
#guard roundTrips (.bin .sub (.blk x0) x1) (.blk (.bin .mul x0 x1)) x0
#guard roundTrips (.bin .rotl x0 x1) x1 (.bin .rotr (.blk x1) x0)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopParse.Tests
