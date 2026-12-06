module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeText.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: the constant-tree text model

These `#guard`s run in the interpreter. They are not proofs. On a finite sample, production
`Render.expr` of `c.wax` equals `CTree.text p c`. The sample is every tree of depth at most 1
whose leaves are the parameters and the constants `0, -1, intMin, intMax`, over `+`, `*`, `>>s`
and `.rotl`, at `i32` and `i64`, at the statement, postfix and above-postfix levels. One
depth-2 mixed tree is pinned exactly. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeTextTests

meta section

open Silmaril.Wasm.Wax.Full

def leaves (t : Silmaril.Wasm.IntType) : List (CTree t) :=
  [.param 0, .param 1, .lit 0, .lit (BitVec.ofInt _ (-1)), .lit (BitVec.intMin _),
   .lit (BitVec.intMax _)]

def ops : List Silmaril.Wasm.IntBinOp := [.add, .mul, .shr .signed, .rotl]

def sample (t : Silmaril.Wasm.IntType) : List (CTree t) :=
  leaves t ++ (ops.flatMap fun o => (leaves t).flatMap fun a => (leaves t).map fun b => .bin o a b)

def agrees (t : Silmaril.Wasm.IntType) : Bool :=
  [Render.pStmt, Render.pPostfix, Render.pPostfix + 1].all fun p =>
    (sample t).all fun c => (Render.expr 1 p c.wax).toOption == some (String.ofList (c.text p))

#guard (sample .i32).length == 6 + 4 * 36
#guard agrees .i32
#guard agrees .i64
#guard String.ofList ((CTree.bin .rotl (.bin .sub (.param 0) (.lit 5)) (.lit (BitVec.ofInt 32 (-3))) :
    CTree .i32).text Render.pStmt) == "(x_0 - 5).rotl(-3)"

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeTextTests
