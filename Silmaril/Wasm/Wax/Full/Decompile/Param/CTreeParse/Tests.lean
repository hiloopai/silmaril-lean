module

import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public meta import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Tests

meta section

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile.Param

#guard i32LitKinds (0#32) == [.int "0"]
#guard i32LitKinds (5#32) == [.int "5"]
#guard i32LitKinds (BitVec.intMax 32) == [.int "2147483647"]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Tests
