module

import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatLeafParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Lex.Defs
public meta import Silmaril.Wasm.Wax.Full.Render.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatRecvParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatRecvParse.Tests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

def x0 : Instr Loc := Convert.mk (.get (Convert.ident "x_0"))

/-- Production render of `<receiver>.op(x_0)`, then production `lex`. Check that the receiver
lexes to `fleafKinds t pPostfix b` followed by `.`, and that production `operand` on the lexed
tokens (real locations) reads it back as `floatWax t b`. -/
def recvCheck (o : Silmaril.Wasm.FloatBinOp) (t : Silmaril.Wasm.FloatType) (b : BitVec t.width) :
    Bool :=
  match Render.expr 0 0 (fbinWax o (floatWax t b) x0) with
  | .error _ => false
  | .ok s => match lex (s ++ ";").toUTF8 with
    | .error _ => false
    | .ok ts =>
      let k := (fleafKinds t Render.pPostfix b).length
      (ts.toList.map (·.tok)).take (k + 1) == fleafKinds t Render.pPostfix b ++ [.dot] &&
      match (Parse.operand ts 8).run 0 with
      | .ok ((x, .plain), j) => j == k && relocInstr Loc.dummy x == floatWax t b
      | _ => false

def f64s : List (BitVec 64) :=
  [0x0, 0x8000000000000000, 0x1, 0x800FFFFFFFFFFFFF, 0x3FF8000000000000, 0x7FEFFFFFFFFFFFFF,
   0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF0000000000001]

def f32s : List (BitVec 32) :=
  [0x0, 0x80000000, 0x1, 0x3FC00000, 0x7F800000, 0xFF800000, 0x7FC00000, 0xFF800001]

#guard [Silmaril.Wasm.FloatBinOp.min, .max, .copysign].all fun o =>
  f64s.all (recvCheck o .f64) && f32s.all (recvCheck o .f32)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatRecvParse.Tests
