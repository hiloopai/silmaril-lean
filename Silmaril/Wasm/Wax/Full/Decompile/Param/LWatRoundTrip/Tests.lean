module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LWatRoundTrip.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnLower.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback

/-! # Executable regression tests: the `LFn` Wax → WAT image

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `LWatRoundTrip.compileWat_textCore_l`. Two samples have trees reading
declared locals as operands and as the value; one has six declared locals, whose items take two
lines. On each:
* `CoreWat.textCore` reads the native printer's text on `lLowered f` as `lMod f`;
* production decompile, render, `compileWat {} .plain` and `textCore` return `lMod f`, which
  reads back canonically.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LWatRoundTripTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

/-- `x_2 = x_0 + x_1; x_3 = x_2 * x_0; value x_3 - x_2`. -/
def f2 : LFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.local ⟨0, by decide⟩) (.local ⟨1, by decide⟩)),
    (⟨3, by decide⟩, .bin .mul (.local ⟨2, by decide⟩) (.local ⟨0, by decide⟩))],
    .bin .sub (.local ⟨3, by decide⟩) (.local ⟨2, by decide⟩), by decide⟩

/-- Six `i64` locals; `x_7 = x_6 - x_1`; value `x_7`. -/
def f6 : LFn :=
  ⟨.i64, 6, [(⟨7, by decide⟩, .bin .sub (.local ⟨6, by decide⟩) (.local ⟨1, by decide⟩))],
    .local ⟨7, by decide⟩, by decide⟩

def readsBack (f : LFn) : Bool :=
  match Wat.renderModule .plain (lLowered f) with
  | .ok s => (CoreWat.textCore s).map reprStr == some (reprStr (lMod f))
  | .error _ => false

def image (f : LFn) : Bool :=
  match Convert.decompile (lMod f) with
  | .ok ast => match Render.render ast with
    | .ok s => match Pipeline.compileWat {} .plain s.toUTF8 with
      | .ok text => (CoreWat.textCore text).map reprStr == some (reprStr (lMod f)) &&
          (Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.canonicalReadback? (lMod f)).map reprStr ==
            some (reprStr (lMod f))
      | .error _ => false
    | .error _ => false
  | .error _ => false

#guard readsBack f2
#guard readsBack f6
#guard image f2
#guard image f6

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.LWatRoundTripTests
