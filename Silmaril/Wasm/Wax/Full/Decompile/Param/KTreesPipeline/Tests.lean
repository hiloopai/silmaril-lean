module

import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms

/-! # Public pipeline statements with body elaboration as a premise -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

variable (fs : List (String × KFn)) (hnd : (fs.map Prod.fst).Nodup) (hE : KTreesElabsTo fs)

example : Task.lowerKTrees fs :=
  lowerKTrees_of_ktreesElabsTo_total fs hnd hE

example (hlen : fs.length ≤ 2 ^ 32) (hcalls : callsOk fs = true)
    (p : Module Loc) (hp : SameUpToLoc p (ktreesAst fs)) :
    RoundTrip.compileCore p = .ok (ktreesMod fs) :=
  compileCore_ktreesAst_of_total fs hlen hnd hcalls hE p hp

example (hlen : fs.length < 2 ^ 32) (hcalls : callsOk fs = true) :
    RoundTrip.pipeline (ktreesMod fs) = .ok (ktreesMod fs) :=
  pipeline_ktreesMod_of_elabsTo_total fs hlen hnd hcalls hE

end Silmaril.Wasm.Wax.Full.Decompile.Param
