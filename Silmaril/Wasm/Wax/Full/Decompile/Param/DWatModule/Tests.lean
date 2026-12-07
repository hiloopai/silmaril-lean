module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatModule.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSource

/-! # Executable regression tests: the declared-local WAT image

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statements are in `DWatModule.Thms`.
* `parseSupported?` reads `dDoc f` as `dMod f` for samples with zero, two and six declared
  locals, and `CoreWat.textCore` reads the native printer's text the same way.
* The whole production chain on the decompiled AST agrees: render, `compileWat {} .plain`, then
  `CoreWat.textCore` give `dMod f`. This is executable evidence only; the `compileWat` composition
  is not proved here.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DWatModuleTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat

def f0 : DFn :=
  ⟨.i64, 0, [(⟨0, by decide⟩, .bin .mul (.param 0) (.param 1))], ⟨0, by decide⟩, by decide,
    by decide⟩

def f2 : DFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1)), (⟨3, by decide⟩, .param 0)],
    ⟨3, by decide⟩, by decide, by decide⟩

def f6 : DFn :=
  ⟨.i64, 6, [(⟨7, by decide⟩, .bin .sub (.param 1) (.param 0))], ⟨7, by decide⟩, by decide,
    by decide⟩

def parsesDoc (f : DFn) : Bool := (parseSupported? (dDoc f)).map reprStr == some (reprStr (dMod f))

def chain (f : DFn) : Bool :=
  match Render.render (xtreesAstL [("run", f.toX)]) with
  | .ok s => match Pipeline.compileWat {} .plain s.toUTF8 with
    | .ok text => (CoreWat.textCore text).map reprStr == some (reprStr (dMod f))
    | .error _ => false
  | .error _ => false

#guard parsesDoc f0
#guard parsesDoc f2
#guard parsesDoc f6
#guard chain f0
#guard chain f2
#guard chain f6

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.DWatModuleTests
