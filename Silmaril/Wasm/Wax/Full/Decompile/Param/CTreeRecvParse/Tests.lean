module

import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
public meta import Silmaril.Wasm.Wax.Full.LexInt.CTree.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.LexInt

/-- Production `operand` on `recvKinds t b` followed by `.rotl(x_0)`, at synthetic token locations
(the theorem holds at arbitrary locations). -/
def recvCheck (t : Silmaril.Wasm.IntType) (b : BitVec t.width) : Bool :=
  let toks := recvKinds t b ++ [.dot, .ident "rotl", .lparen, .ident "x_0", .rparen, .semi]
  let ts : Array LToken := (toks.zipIdx.map fun (k, j) => (⟨k, ⟨3 * j, 3 * j + 2⟩⟩ : LToken)).toArray
  match (Parse.operand ts 8).run 0 with
  | .ok ((x, .plain), j) => j == (recvKinds t b).length && relocInstr Loc.dummy x == litWax t b
  | _ => false

#guard recvKinds .i32 (5#32) == [.lparen, .int "5", .rparen]
#guard recvCheck .i32 (5#32)
#guard recvCheck .i32 (0#32)
#guard recvCheck .i32 (-7#32)
#guard recvCheck .i32 (BitVec.intMin 32)
#guard recvCheck .i64 (5#64)
#guard recvCheck .i64 (-9#64)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeRecvParse.Tests
