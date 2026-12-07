module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms

/-! # Executable regression tests: the shared all-`i32` `if` model

These `#guard`s run in the interpreter. They are executable evidence, not proofs.
* Production `Convert.decompile` returns `iAst` on samples. The decompiled source renders as
  `if c => i32 { a } else { b }`.
* The profile's typing check `typesOk` holds on a sample with a rotation in the condition.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModelTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

#guard (Convert.decompile (iMod (.local 0) (.blk (.local 1)) (.local 0))).toOption.map reprStr ==
  some (reprStr (iAst (.local 0) (.blk (.local 1)) (.local 0)))

#guard ((Convert.decompile (iMod (.local 0) (.blk (.local 1)) (.local 0))).toOption.bind
    fun a => (Render.render a).toOption).map (fun s => (s.splitOn "if x_0 => i32").length) ==
  some 2

#guard typesOk (iFns (.bin .rotl (.local 0) (.local 1)) (.local 1) (.blk (.local 0)))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModelTests
