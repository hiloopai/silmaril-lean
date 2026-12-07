module

import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatRoundTrip.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.DWatLex.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Executable regression tests: the declared-local Wax → WAT image

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `DWatRoundTrip.compileWat_textCore_d`. For samples with zero, two and six
declared locals, production decompile, render, `compileWat {} .plain` and `CoreWat.textCore`
return `dMod f`, and `dMod f` reads back through canonical Core WAT.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.DWatRoundTripTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

def f0 : DFn :=
  ⟨.i64, 0, [(⟨0, by decide⟩, .bin .mul (.param 0) (.param 1))], ⟨0, by decide⟩, by decide,
    by decide⟩

def f2 : DFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1)), (⟨3, by decide⟩, .param 0)],
    ⟨3, by decide⟩, by decide, by decide⟩

def f6 : DFn :=
  ⟨.i64, 6, [(⟨7, by decide⟩, .bin .sub (.param 1) (.param 0))], ⟨7, by decide⟩, by decide,
    by decide⟩

def image (f : DFn) : Bool :=
  match Convert.decompile (dMod f) with
  | .ok ast => match Render.render ast with
    | .ok s => match Pipeline.compileWat {} .plain s.toUTF8 with
      | .ok text => (CoreWat.textCore text).map reprStr == some (reprStr (dMod f)) &&
          (Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (dMod f)).map reprStr ==
            some (reprStr (dMod f))
      | .error _ => false
    | .error _ => false
  | .error _ => false

#guard image f0
#guard image f2
#guard image f6

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.DWatRoundTripTests
