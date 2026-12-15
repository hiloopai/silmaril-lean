module

import Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit.Thms
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Reflection.Tests
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Invoke.Tests
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Allocation
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Source.Tests
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Dispatch.Tests
import Silmaril.Wasm.Execution.ForthEngine.Builtin.Read.Tests

/-! Empty dictionaries, impossible arities and multiple results. -/

namespace Silmaril.Wasm.Execution.ForthEngine.Builtin

example (b : Bounds) (reg : Bool) : body b [] reg = Step.answer .unavailable := rfl

example : checked ⟨7, 2, 0⟩ false 0 ⟨2 ^ 31, 3⟩ = Step.answer .underflow := rfl

example : reserve ⟨7, 2, 0⟩ false 0 ⟨1, 2 ^ 31⟩ = Step.answer .dataLimit := rfl

private def before : Image :=
  ((Image.zero.put (.hdr .sp) 3).put (.hdr .pc) 42).put (.slot .data 0) 19

private def afterCall : Image := Commit.image before ⟨2, 3⟩ [8, 7, 6]

example : afterCall (.hdr .sp) = 4 ∧ afterCall (.hdr .pc) = 43 ∧
    Read.cells 0 afterCall 4 = [8, 7, 6, 19] := by decide +kernel

end Silmaril.Wasm.Execution.ForthEngine.Builtin
