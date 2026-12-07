module

import Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWat.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodyWat
meta import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBodyWat
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs

/-! # Executable regression tests: the named-locals shell with any WAT body

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statements are in `BodyWat.Thms`. On the `DFn` instance `dBody f`, for zero, two and six
declared locals:
* the shell `bLowered` is `dLowered f`;
* `CoreWat.textCore` reads the native printer's text as `bCore`, which is `dMod f`.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWatTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.BodyWat (dBody)

def f0 : DFn :=
  ⟨.i64, 0, [(⟨0, by decide⟩, .bin .mul (.param 0) (.param 1))], ⟨0, by decide⟩, by decide,
    by decide⟩

def f2 : DFn :=
  ⟨.i32, 2, [(⟨2, by decide⟩, .bin .add (.param 0) (.param 1)), (⟨3, by decide⟩, .param 0)],
    ⟨3, by decide⟩, by decide, by decide⟩

def f6 : DFn :=
  ⟨.i64, 6, [(⟨7, by decide⟩, .bin .sub (.param 1) (.param 0))], ⟨7, by decide⟩, by decide,
    by decide⟩

def readsBack (b : WatBody) : Bool :=
  match Wat.renderModule .plain (bLowered b) with
  | .ok s => (CoreWat.textCore s).map reprStr == some (reprStr (bCore b))
  | .error _ => false

#guard readsBack (dBody f0)
#guard readsBack (dBody f2)
#guard readsBack (dBody f6)
#guard reprStr (bCore (dBody f2)) == reprStr (dMod f2)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.BodyWatTests
