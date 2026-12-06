module

public import Silmaril.Wasm.Binary.Core.Modules

@[expose] public section

namespace Silmaril.Wasm.Binary.Core

open Silmaril.Wasm

/-- Integer constants mention no data indices. -/
theorem Instr.dataIdxs_intConst (t : IntType) (b : BitVec t.width) :
    Instr.dataIdxs (.intConst t b) = [] := by
  unfold Instr.dataIdxs
  rfl

end Silmaril.Wasm.Binary.Core
