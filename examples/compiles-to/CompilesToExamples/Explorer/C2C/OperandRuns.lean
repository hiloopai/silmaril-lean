module

-- The Core dynamics reads source locations through `String.splitOn`; these imports expose the
-- String bodies so that `cbv` can run the Core (as in the generated canonical-safety proofs).
import all Init.Data.String.Legacy
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Bootstrap
public import CompilesToExamples.Explorer.C2C.RunArgs

/-! The wrong and missing operand runs on the test tuple. -/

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
public theorem operand_run : endsInt 4 (forcedRun add3OperandFn.file add3OperandFn.labels 400
    (add3OperandFn.canonicalEntry args123)) = true := by
  cbv

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
public theorem drop_run : endsInt 3 (forcedRun add3DropFn.file add3DropFn.labels 400
    (add3DropFn.canonicalEntry args123)) = true := by
  cbv

end CompilesToExamples.Explorer.C2C
