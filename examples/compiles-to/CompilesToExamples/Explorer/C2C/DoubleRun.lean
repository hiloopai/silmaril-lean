module

-- The Core dynamics reads source locations through `String.splitOn`; these imports expose the
-- String bodies so that `cbv` can run the Core (as in the generated canonical-safety proofs).
import all Init.Data.String.Legacy
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
public import CompilesToExamples.Explorer.C2C.RunArgs

/-! The doubled result on the test tuple. -/

namespace CompilesToExamples.Explorer.C2C

open Silmaril.Project.CompilesTo
open Silmaril.Project.Shapes.CompilesTo
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics

attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.requestAux.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.hasCCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.controlHasCCall.eq_def
attribute [local cbv_eval] Silmaril.Cerberus.Core.Dynamics.activeCall.eq_def
attribute [local cbv_eval] List.mergeSort_pair List.mergeSort_nil List.mergeSort_singleton

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
public theorem double_run : endsInt 12 (forcedRun add3DoubleFn.file add3DoubleFn.labels 1000
    (add3DoubleFn.canonicalEntry args123)) = true := by
  cbv

end CompilesToExamples.Explorer.C2C
