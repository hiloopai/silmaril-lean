module

import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Thms

/-! # Operand order across the first memory page boundary -/

namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Read

private def image : Image := Write.apply 4094 Image.zero [19, 3, 11]

example : emit 0 = [] := rfl

example : cells 4094 image 3 = [19, 3, 11] := by decide +kernel

example : Words.operands (cells 4094 image 3) = [.i32 11, .i32 3, .i32 19] := by
  rw [show cells 4094 image 3 = [19, 3, 11] by decide +kernel]
  rfl

example : (cells 4095 image 2)[2]? = none := by simp

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Read
