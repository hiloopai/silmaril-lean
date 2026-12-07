module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCanon.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatLayout.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: the default `.wax` WAT mode on KTrees

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statements are in `KTreesWatMode.Thms`. On the rendered sample, and on a profile with a
non-ASCII, quoted, escaped and control-character export name:
* production `compileWat {} .wax` returns exactly `ktreesWatText fs`;
* `.wax` equals `.plain`;
* the text reads back through `CoreWat.textCore` as `ktreesMod fs` (compared by `repr`).

The padded, non-canonical sample bytes go through `.wax` WAT back to the sample module as well.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModeTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

def waxText (fs : List (String × KFn)) : Option String :=
  (Render.render (ktreesAst fs)).toOption.bind fun s =>
    (Pipeline.compileWat {} .wax s.toUTF8).toOption

def plainText (fs : List (String × KFn)) : Option String :=
  (Render.render (ktreesAst fs)).toOption.bind fun s =>
    (Pipeline.compileWat {} .plain s.toUTF8).toOption

def unicodeFs : List (String × KFn) :=
  [("hé\"\\\n😀", ⟨.i64, .call 1 (.param 1) (.lit 5)⟩),
   ("g", ⟨.i64, .bin .sub (.param 0) (.param 1)⟩)]

#guard waxText ktreesSample == some (ktreesWatText ktreesSample)
#guard waxText ktreesSample == plainText ktreesSample
#guard waxText unicodeFs == some (ktreesWatText unicodeFs)
#guard waxText unicodeFs == plainText unicodeFs

#guard ((waxText ktreesSample).bind CoreWat.textCore).map reprStr ==
  some (reprStr (ktreesMod ktreesSample))
#guard ((waxText unicodeFs).bind CoreWat.textCore).map reprStr ==
  some (reprStr (ktreesMod unicodeFs))

-- Padded, non-canonical bytes through `.wax` WAT back to the sample module.
#guard ((Convert.decompileBytes ⟨ktreesSamplePaddedBytes.toArray⟩).toOption.bind fun a =>
    (Render.render a).toOption.bind fun s =>
      (Pipeline.compileWat {} .wax s.toUTF8).toOption.bind CoreWat.textCore).map reprStr ==
  some (reprStr (ktreesMod ktreesSample))

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatModeTests
