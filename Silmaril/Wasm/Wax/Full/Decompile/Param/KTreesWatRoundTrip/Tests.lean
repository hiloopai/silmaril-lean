module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
import Silmaril.Wasm.Wax.Full.CoreWat.Defs
import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Silmaril.Wasm.Wax.Full.Render.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesEncode.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.KTrees.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
meta import Silmaril.Wasm.Wax.Full.CoreWat.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Wax.Full.Render.Defs

/-! # Executable regression tests: the multi-function WAT round trip

These `#guard`s run in the interpreter. They are executable evidence on samples, not proofs; the
general statement is `KTreesWatRoundTrip.roundTrip_ktrees`. Decompile, render, production
`compileWat` and `CoreWat.textCore` return the original module (compared by `repr`) for the
mixed-width sample with named calls and for a non-ASCII export name. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatRoundTripTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def roundTrips (fs : List (String × KFn)) : Bool :=
  match (Convert.decompile (ktreesMod fs)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .plain s.toUTF8).toOption.bind CoreWat.textCore with
  | some m => reprStr m == reprStr (ktreesMod fs)
  | none => false

#guard roundTrips ktreesSample
#guard roundTrips [("hé\"\\\n😀", ⟨.i64, .call 1 (.param 1) (.lit 5)⟩),
  ("g", ⟨.i64, .bin .sub (.param 0) (.param 1)⟩)]

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesWatRoundTripTests
