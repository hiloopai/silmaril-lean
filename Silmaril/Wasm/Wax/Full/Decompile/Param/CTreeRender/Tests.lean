module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRender.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: constant-receiver rotation text

These `#guard`s run in the interpreter. They are not proofs. On a finite sample, they check that
production `Render.expr` of `CTree.bin o (.lit b) c` agrees with the text that `render_rot_lit`
predicts from `recvText` and the argument's rendering. The sample covers `rotl` and `rotr`, the
constants `0, 1, -1, -5, intMin, intMax` at `i32` and `i64`, the arguments `x_1` and `-1`, and the
statement and postfix levels. It also pins three receiver texts exactly. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRenderTests

meta section

open Silmaril.Wasm.Wax.Full

def consts (t : Silmaril.Wasm.IntType) : List (BitVec t.width) :=
  [0, 1, BitVec.ofInt _ (-1), BitVec.ofInt _ (-5), BitVec.intMin _, BitVec.intMax _]

def predicted (t : Silmaril.Wasm.IntType) (p : Nat) (o : Silmaril.Wasm.IntBinOp)
    (b : BitVec t.width) (c : CTree t) : Option String :=
  match Render.expr 1 Render.pAssign c.wax with
  | .ok s => some (Render.paren (decide (Render.pPostfix < p))
      (String.ofList (recvText t b) ++ "." ++ rotName o ++ "(" ++ s ++ ")"))
  | .error _ => none

def agrees (t : Silmaril.Wasm.IntType) : Bool :=
  [Render.pStmt, Render.pPostfix, Render.pPostfix + 1].all fun p =>
    [Silmaril.Wasm.IntBinOp.rotl, .rotr].all fun o =>
      (consts t).all fun b =>
        ([CTree.param 1, .lit (BitVec.ofInt _ (-1))] : List (CTree t)).all fun c =>
          (Render.expr 1 p (CTree.bin o (.lit b) c).wax).toOption == predicted t p o b c

#guard agrees .i32
#guard agrees .i64
#guard String.ofList (recvText .i32 5) == "(5)"
#guard String.ofList (recvText .i32 (BitVec.ofInt 32 (-5))) == "(-5)"
#guard String.ofList (recvText .i64 5) == "(5 : i64)"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRenderTests
