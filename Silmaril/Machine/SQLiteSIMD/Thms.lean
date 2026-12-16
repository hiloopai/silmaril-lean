module

public import Silmaril.Machine.SQLiteSIMD.Defs
public import Silmaril.Machine.MachineIR.Plan.Vector.Thms

public section
namespace Silmaril.Machine.SQLiteSIMD

export Silmaril.Machine.MachineIR.Plan.Vector
  (simd_sound sse2_sound packed_sound summarize_sound certify fromBytes_sound fromBytes_source
   backend_sound step_eq program_iff checkedStep_summary run_summary retirement_frame eval_clear
   eval_vector_read eval_vector_reg eval_vector_fault commit_xmm sse2_lane packed_lane lanewise
   add_lane shuffle32_lane insert_lane pcmpgtd_lane pshuflw_lane shufpd_lane)

end Silmaril.Machine.SQLiteSIMD
