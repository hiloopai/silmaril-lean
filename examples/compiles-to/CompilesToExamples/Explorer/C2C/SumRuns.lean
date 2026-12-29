module

-- The Core dynamics reads source locations through `String.splitOn`; these imports expose the
-- String bodies so that `cbv` can run the Core (as in the generated canonical-safety proofs).
import all Init.Data.String.Legacy
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
public import CompilesToExamples.Explorer.C2C.RunArgs

/-! The source and its reassociation both return six on the test tuple. -/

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
public theorem source_run : endsInt 6 (forcedRun CompilesToExamples.Straight.add3Fn.file CompilesToExamples.Straight.add3Fn.labels 400
    (CompilesToExamples.Straight.add3Fn.canonicalEntry args123)) = true := by
  cbv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
public theorem reassoc_run : endsInt 6 (forcedRun add3ReassocFn.file add3ReassocFn.labels 400
    (add3ReassocFn.canonicalEntry args123)) = true := by
  cbv

end CompilesToExamples.Explorer.C2C
