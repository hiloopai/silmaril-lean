module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWat.Thms

/-! # Executable regression tests: the block subprofile's lowered target, printed and read back

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* For a block, a block in an operand, nested blocks and a rotation, Wax's native rendering of
  `btLowered t e` reads back through `CoreWat.textCore` as `bMod t e`.
* The rendered body of `x_0 + do i32 { x_1 * x_0 }` is the text from #9457.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWatTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def readsBack (t : IntType) (e : BTree) : Bool :=
  ((Wat.renderModule .plain (btLowered t e)).toOption.bind CoreWat.textCore).map reprStr ==
    some (reprStr (bMod t e))

#guard readsBack .i32 (.blk (.bin .add (.local 0) (.local 1)))
#guard readsBack .i64 (.bin .sub (.local 0) (.blk (.bin .mul (.local 1) (.local 0))))
#guard readsBack .i32 (.blk (.blk (.bin .xor (.blk (.local 1)) (.local 0))))
#guard readsBack .i64 (.bin .rotl (.blk (.local 0)) (.local 1))

#guard (Wat.renderInstrs (btTcode .i32 (.bin .add (.local 0) (.blk (.bin .mul (.local 1)
    (.local 0))))) 1).toOption ==
  some ("  local.get $x_0\n  block (result i32)\n    local.get $x_1\n    local.get $x_0\n" ++
    "    i32.mul\n  end\n  i32.add\n")

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeWatTests
