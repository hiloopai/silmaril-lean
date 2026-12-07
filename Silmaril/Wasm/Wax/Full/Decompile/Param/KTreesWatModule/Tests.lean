module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModule.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the multi-function WAT read-back

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesWatModule.textCore_ktreesWatText`. Production `CoreWat.textCore`
reads Wax's `.plain` text for:
* the mixed-width sample with named calls;
* the empty profile;
* a profile with a non-ASCII, quoted, escaped and control-character export name.

Each reads as `ktreesMod fs` (compared by `repr`). Duplicate export names are read back as they
are, both exports kept, since the general theorem has no distinctness hypothesis. A document with
a call outside the function names is rejected. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModuleTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat

def readsBack (fs : List (String × KFn)) : Bool :=
  match CoreWat.textCore (ktreesWatText fs) with
  | some m => reprStr m == reprStr (ktreesMod fs)
  | none => false

#guard readsBack ktreesSample
#guard readsBack []
#guard readsBack [("hé\"\\\n😀", ⟨.i64, .call 1 (.param 1) (.lit 5)⟩),
  ("g", ⟨.i64, .bin .sub (.param 0) (.param 1)⟩)]

-- Duplicate export names: the source parser does not reject them, and both exports are kept.
#guard readsBack [("f", ⟨.i32, .param 0⟩), ("f", ⟨.i32, .call 0 (.param 1) (.param 0)⟩)]
#guard ((CoreWat.textCore (ktreesWatText [("f", ⟨.i32, .param 0⟩), ("f", ⟨.i32, .param 1⟩)])).map
  (·.exports.length)) == some 2

-- A call to `$f_1` with only `$f_0` in scope: the document is rejected.
#guard (parseSupported? (ktreesDoc [("f", ⟨.i32, .call 1 (.param 0) (.param 1)⟩)])).isNone

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModuleTests
