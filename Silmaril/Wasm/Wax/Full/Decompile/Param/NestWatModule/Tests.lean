module

import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModule.Thms

/-! # Executable regression tests: a nested body's module, read back

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* The representative's tokens satisfy `NoIndirect` and give no signature hint.
* `Source.expr?` reads them as the expected code in the parameters' context. This is one
  instance of `hx`, not the universally quantified premise.
* Wax's native rendering of the representative's module reads back through
  `CoreWat.textCore` as `treeMod .i32` of that code.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModuleTests

meta section

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Formats.SExpEncoding Silmaril.Wasm.Text.Core

/-- The code the representative reads as. -/
def repCode : List Silmaril.Wasm.Instr :=
  [.localGet ⟨0⟩,
   .block (.value (.num (.int .i32))) [.localGet ⟨1⟩, .localGet ⟨0⟩, .intBinOp .i32 .mul],
   .intBinOp .i32 .add]

#guard nestRepToks.all fun x =>
  x != .atom (.sym "call_indirect") && x != .atom (.sym "return_call_indirect")

#guard (Source.syntaxTypeHints {} nestRepToks).isEmpty

#guard (Source.expr? { locals := [some "x_0", some "x_1"] } nestRepToks).map (reprStr ·.val) ==
  some (reprStr repCode)

#guard ((Wat.renderModule .plain (oneFuncLowered .i32 nestRepBody)).toOption.bind
    CoreWat.textCore).map reprStr == some (reprStr (treeMod .i32 repCode))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.NestWatModuleTests
