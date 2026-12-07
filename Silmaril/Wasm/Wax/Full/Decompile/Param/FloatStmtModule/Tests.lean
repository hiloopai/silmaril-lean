module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL

/-- Production render, then production `parseString`, reads the module back up to locations. -/
def roundTrip (st : SType) (ss : List FStmt) : Bool :=
  let ast := bodyModuleAst st.full (ss.map FStmt.wax)
  match Render.render ast with
  | .error _ => false
  | .ok s => match parseString s with
    | .ok p => relocModule Loc.dummy p == ast
    | .error _ => false

def f64s : List (BitVec 64) :=
  [0x0, 0x8000000000000000, 0x1, 0x800FFFFFFFFFFFFF, 0x3FF8000000000000, 0x7FEFFFFFFFFFFFFF,
   0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF0000000000001]

def f32s : List (BitVec 32) :=
  [0x0, 0x80000000, 0x1, 0x807FFFFF, 0x3FC00000, 0x7F7FFFFF, 0x7F800000, 0xFF800000,
   0x7FC00000, 0xFF800001]

-- Every class, as `return` and bare statements, in one body, at both float result types.
def mixed : List FStmt :=
  f64s.map (FStmt.ret .f64) ++ f32s.map (FStmt.leaf .f32) ++ f32s.map (FStmt.ret .f32) ++
    f64s.map (FStmt.leaf .f64)

#guard roundTrip .f64 mixed
#guard roundTrip .f32 mixed
#guard f64s.all fun b => roundTrip .f64 [.ret .f64 b]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatStmtModule.Tests
