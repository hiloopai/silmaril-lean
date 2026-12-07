module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Wasm.Validation.Check.ValidateFinal
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesFoldedText.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesMixedText.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Validation.Check.ValidateFinal

/-! # Executable regression tests: validity of the KTree WAT read-back

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statements are in `KTreesWatValid.Thms`.
* The sample's `.plain`, folded and mixed texts read back through `CoreWat.textCore`, and
  production `validate?` accepts the result.
* The two counterexamples read back through `textCore`, but `validate?` rejects them: duplicate
  export names, and a call to a function of the other width. So read-back alone does not imply
  validity. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatValidTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Validation

def validText (txt : String) : Option Bool :=
  (CoreWat.textCore txt).map fun m => (validate? m).isSome

#guard validText (ktreesWatText ktreesSample) == some true
#guard validText (ktreesFoldedWatText ktreesSample) == some true
#guard validText (ktreesMixedWatText (fun f => KMix.fold f.2) ktreesSample) == some true
#guard validText (ktreesMixedWatText (fun f => KMix.flat f.2) ktreesSample) == some true

def dupExports : List (String × KFn) := [("f", ⟨.i32, .param 0⟩), ("f", ⟨.i32, .param 1⟩)]
def widthCall : List (String × KFn) :=
  [("f", ⟨.i32, .call 1 (.param 0) (.param 1)⟩), ("g", ⟨.i64, .param 1⟩)]

#guard validText (ktreesWatText dupExports) == some false
#guard validText (ktreesWatText widthCall) == some false
#guard validText (ktreesFoldedWatText widthCall) == some false

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatValidTests
