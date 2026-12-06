module

import Silmaril.Wasm.Binary.Core.ModulesThms

namespace Silmaril.Wasm.Binary.Core.ModulesTests

open Silmaril.Wasm

example (b : BitVec 32) :
    Instr.dataIdxs (.intConst .i32 b) = [] :=
  Instr.dataIdxs_intConst .i32 b

end Silmaril.Wasm.Binary.Core.ModulesTests
