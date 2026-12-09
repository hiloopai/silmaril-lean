module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModule.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs

/-! # Executable regression tests: the folded KTree document

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesFoldedModule.parseSupported_ktreesFoldedDoc`. Production
`parseSupported?` reads the generated folded document as `ktreesMod fs` (compared by `repr`)
for:
* the mixed-width sample with named calls;
* the empty profile;
* a non-ASCII, quoted, escaped and control-character export name;
* a deeply nested call.

A folded call outside the function names is rejected. No string is parsed here. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModuleTests

meta section

open Silmaril.Wasm.Binaryen.Toolkit.Wat Silmaril.Wasm.Wax.Full.Decompile.Param

def readsBack (fs : List (String × KFn)) : Bool :=
  match parseSupported? (ktreesFoldedDoc fs) with
  | some m => reprStr m == reprStr (ktreesMod fs)
  | none => false

#guard readsBack ktreesSample
#guard readsBack []
#guard readsBack [("hé\"\\\n😀", ⟨.i64, .call 1 (.param 1) (.lit 5)⟩),
  ("g", ⟨.i64, .bin .sub (.param 0) (.call 0 (.lit 1) (.bin .rotr (.param 1) (.lit 2)))⟩)]

-- A folded call to `$f_1` with only `$f_0` in scope: the document is rejected.
#guard (parseSupported? (ktreesFoldedDoc [("f", ⟨.i32, .call 1 (.param 0) (.param 1)⟩)])).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedModuleTests
