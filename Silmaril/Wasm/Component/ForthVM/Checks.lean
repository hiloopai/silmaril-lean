module

import Silmaril.Wasm.Component.ForthVM.Run
meta import Silmaril.Wasm.Component.ForthVM.Run
meta import Silmaril.Wasm.Execution.ForthVM.Defs

/-! # Executing the component via the reference driver -/

namespace Silmaril.Wasm.ForthVMComponent.Checks

/-- Compare both computations with a hand-calculated signed answer. -/
private meta def yields (code input : BitVec 32) (n : Int) : Bool :=
  run code input == some n && (Execution.ForthVM.spec code input).toInt == n

#guard yields 0 0xffffffff 4294967295
#guard yields 0x41 21 42            -- dup +
#guard yields 0x6e 7 42             -- 6 *
#guard yields 0x539 2 4294967295    -- 1 swap -
#guard yields 0x49 0xffffffff 0     -- 1 + wraps
#guard yields 0xf0000002 99 7       -- drop, six skips, 7
#guard yields 0x41414141 3 48       -- all eight slots
#guard yields 0x47 2 (-1)           -- unknown before underflow
#guard yields 0x74 2 (-2)           -- underflow before unknown
#guard yields 0x711 2 (-3)          -- capacity before unknown
#guard yields 2 2 (-4)              -- empty final stack
#guard yields 1 2 (-4)              -- two final cells
#guard run 0x41 21 0 == none        -- driver exhaustion

end Silmaril.Wasm.ForthVMComponent.Checks
