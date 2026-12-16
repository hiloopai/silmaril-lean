module

public import Silmaril.Machine.SQLiteFP.Defs
public import Silmaril.Machine.MachineIR.Plan.Scalar.Thms

public section
namespace Silmaril.Machine.SQLiteFP

export Silmaril.Machine.MachineIR.Plan.Scalar
  (eval_scalar eval_relative summarize?_sound certify? backend_sound step_eq foldlM_eval
   checkedStep_eq run_succ guarded_masked guarded_fault read_after_store Delta.rip Delta.fsBase
   Delta.apply_flags Delta.apply_mxcsr Delta.apply_memory Delta.readX Delta.read)

end Silmaril.Machine.SQLiteFP
