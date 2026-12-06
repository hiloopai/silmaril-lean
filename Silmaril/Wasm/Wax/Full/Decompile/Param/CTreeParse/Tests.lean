module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Parse.Defs
public meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

#guard i32LitKinds (0#32) == [.int "0"]
#guard i32LitKinds (5#32) == [.int "5"]
#guard i32LitKinds (BitVec.intMax 32) == [.int "2147483647"]

def parserCheck : Bool :=
  let ts : Array LToken := #[⟨.int "5", ⟨4, 5⟩⟩, ⟨.comma, ⟨5, 6⟩⟩]
  match (Parse.expr ts 2 0 false).run 0 with
  | .ok ((e, .plain), 1) => relocInstr Loc.dummy e == litWax .i32 (5#32)
  | _ => false

#guard parserCheck

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Tests
